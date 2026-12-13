import verification.RV32ParentSponge
import verification.RV32ParentIndex
import verification.RV32ParentCopy
import verification.RV32ParentBack

set_option autoImplicit false

namespace LeanKey.Machine.ParentBody

open LeanNative LeanNative.RV32Leaf LeanNative.RV32Memory LeanKey.Fast LevelRange

structure Code (fetch : Fetch) : Prop where
  index : ParentIndex.Code fetch
  copy : ∀ pos, ParentCopy.Code fetch pos
  call : ParentHash.Code fetch
  block : FirstBlock.Code fetch
  pop : SpongeReturn.Code fetch
  resume : ParentHash.BackCode fetch
  back : ParentBack.Code fetch

structure Live (level : Fin 11) (index : UInt32) (live : Frame.Regs) : Prop where
  stack : live 2 = LevelsEntry.top
  ptr : live 9 = Wipe.base
  indexReg : live 18 = index
  guard : live 19 = 0xffff01a1
  source : live 20 = Wipe.base + src level index + 17
  last : live 21 = src level index + 35
  width : live 22 = count level
  root : live 23 = base level
  target : live 24 = dst level index
  bias : live 25 = 0xffff0011
  flag : live 26 = 1
  limit : live 27 = 65500

def Above (before after : RV32Memory.Bytes) := ∀ addr, LevelsEntry.top ≤ addr → after addr = before addr

theorem Above.trans {first mid last} (left : Above first mid) (right : Above mid last) : Above first last :=
  fun addr high => (right addr high).trans (left addr high)

def input (level : Fin 11) (index : UInt32) (buf : Buf) := copy (put32 buf 736 index) (src level index) 740 36

theorem prepare {fetch : Fetch} (code : Code fetch) {level : Fin 11} (active : level.val < 10)
    {index : UInt32} (inside : index < count level) {buf : Buf} {mid : Machine}
    (pc : mid.cpu.pc = 0x60069686) (arena : mid.cpu.regs 8 = Wipe.base) (live : Live level index mid.cpu.regs)
    (rep : Frame.Represents mid.data buf) :
    ∃ caller, RV32Memory.run fetch Frame.sampleRam 700 mid = some caller ∧
      caller.cpu.pc = SpongeFrame.entry ∧ caller.cpu.regs 1 = 0x60069b8c ∧ Live level index caller.cpu.regs ∧
      caller.cpu.regs 10 = 1 ∧ caller.cpu.regs 11 = 700 ∧ caller.cpu.regs 12 = 76 ∧
      caller.cpu.regs 13 = dst level index ∧ caller.cpu.regs 14 = 18 ∧ caller.cpu.regs 15 = Wipe.base ∧
      Frame.Represents caller.data (input level index buf) ∧ Above mid.data caller.data := by
  obtain ⟨bound, guard⟩ := guards active inside
  have lower : 4000 ≤ src level index := Nat.le_trans (by decide) (bounds active inside).1
  have permits := Frame.stack_witness.2.2.1
  have run := ParentIndex.run code.index code.block.clear.runtime Frame.sampleRam permits mid.cpu.regs mid.data
    (src level index) arena live.ptr live.last live.limit bound
  rw [← pc] at run
  let regs := ParentIndex.registers mid.cpu.regs (src level index)
  obtain ⟨last, data, copyRun, kept, output, high⟩ := ParentCopy.run code.copy code.block.clear.runtime permits
    (src level index) lower bound regs _ live.ptr live.source _ (ParentIndex.represents rep (mid.cpu.regs 18))
  have context : Live level index last := by
    obtain ⟨stack, ptr, idx, test, source, endPtr, width, root, target, bias, flag, limit⟩ := live
    constructor <;> rw [kept _ (by decide) (by decide) (by decide) (by decide)]
    all_goals first | exact stack | exact ptr | exact idx | exact test | exact source | exact endPtr | exact width | exact root | exact target | exact bias | exact flag | exact limit
  have call := ParentHash.call code.call last (by rw [context.guard, context.target, context.bias]; exact guard)
  have prefixRun := (RV32Memory.run_append run 640).trans copyRun
  have ran := (RV32Memory.run_append prefixRun 10).trans (lift_run call Frame.sampleRam data)
  rw [live.indexReg] at output
  refine ⟨_, ran, rfl, rfl, ?_, rfl, rfl, rfl, context.target, rfl, context.ptr, output, ?_⟩
  · obtain ⟨stack, ptr, idx, test, source, endPtr, width, root, target, bias, flag, limit⟩ := context
    exact ⟨stack, ptr, idx, test, source, endPtr, width, root, target, bias, flag, limit⟩
  · intro addr above
    have lo := UInt32.le_trans (by decide : Wipe.limit ≤ LevelsEntry.top) above
    exact (high addr lo).trans (ParentIndex.above _ _ _ lo)

theorem run {fetch rom : Fetch} (code : Code fetch) (short : ParentHash.Short fetch rom)
    (protectedBytes : ∀ addr, rom addr ≠ none → Frame.sampleRam addr = false)
    {level : Fin 11} (active : level.val < 10) {index : UInt32} (inside : index < count level)
    {buf : Buf} {mid : Machine} (pc : mid.cpu.pc = 0x60069686) (arena : mid.cpu.regs 8 = Wipe.base)
    (live : Live level index mid.cpu.regs) (rep : Frame.Represents mid.data buf) :
    ∃ steps final, mappedRun fetch rom Frame.sampleRam steps mid = some final ∧
      final.cpu.pc = 0x60069676 ∧ final.cpu.regs 8 = Wipe.base ∧ Live level index final.cpu.regs ∧
      Frame.Represents final.data (hashAt (input level index buf) 700 76 (dst level index)) ∧ Above mid.data final.data := by
  obtain ⟨caller, setup, entry, link, context, dom, source, len, dest, size, ptr, represented, same⟩ :=
    prepare code active inside pc arena live rep
  obtain ⟨lo, left, right, hi⟩ := bounds active inside
  have low : 400 ≤ (dst level index).toNat := by omega
  have fits : (dst level index).toNat + 18 ≤ LeanKey.Fast.arena := Nat.le_trans hi (by decide)
  let region := Region.mk' (dst level index) 18 low fits
  have ready : ParentSponge.Entry region (input level index buf) caller :=
    ⟨entry, context.stack, dom, source, len, by simp only [region, Region.off_mk']; exact dest,
      by simp only [region, Region.len_mk']; exact size, ptr, Region.len_mk' .., represented⟩
  obtain ⟨cost, out, body, returned, basePtr, stack, abi, output, high⟩ :=
    ParentSponge.run code.block short code.pop protectedBytes ready
  have resume := ParentHash.back code.resume out.cpu.regs
  rw [link] at returned
  change out.cpu.pc = 0x60069b8c at returned
  rw [← returned] at resume
  have through := (mapped_append (lift_mapped setup rom) cost).trans body
  refine ⟨_, _, (mapped_append through 2).trans (lift_mapped (lift_run resume Frame.sampleRam out.data) rom),
    rfl, basePtr, ?_, ?_, same.trans high⟩
  · obtain ⟨_, _, ptr, idx, test, src, last, width, root, target, bias, flag, limit⟩ := abi
    exact ⟨stack.trans context.stack, ptr.trans context.ptr, idx.trans context.indexReg, test.trans context.guard,
      src.trans context.source, last.trans context.last, width.trans context.width, root.trans context.root,
      target.trans context.target, bias.trans context.bias, flag.trans context.flag, limit.trans context.limit⟩
  · have small : dst level index ≤ 65536 := by change (dst level index).toNat ≤ 65536; omega
    have room : 18 ≤ 65536 - dst level index := by
      rw [UInt32.le_iff_toNat_le, UInt32.toNat_sub_of_le _ _ small]
      change 18 ≤ 65536 - (dst level index).toNat; omega
    rw [hashAt, hashWork, dite_eq_left ⟨by decide, by decide, by decide, low, small, room⟩]
    exact output

end LeanKey.Machine.ParentBody

#print axioms LeanKey.Machine.ParentBody.Above.trans
#print axioms LeanKey.Machine.ParentBody.prepare
#print axioms LeanKey.Machine.ParentBody.run
