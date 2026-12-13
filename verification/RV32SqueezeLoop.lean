import verification.RV32SqueezeEntry
import verification.RV32SqueezeState
import verification.RV32SqueezeByte
import verification.RV32SqueezeTail

set_option autoImplicit false

namespace LeanKey.Machine.SqueezeLoop

open LeanNative LeanNative.RV32Leaf LeanNative.RV32Memory LeanKey.Fast SqueezeWindow SqueezeState
open SqueezeEntry (sp Stack)

structure Code (fetch : Fetch) : Prop where
  runtime : Loaded fetch Wipe.boxPC Wipe.boxBytes
  read : SqueezeRead.Code fetch
  last : SqueezeLast.Code fetch
  pack : SqueezePack.Code fetch
  tail : SqueezeTail.Code fetch

def Exit (top : UInt32) (buf : Buf) (final : Machine) :=
  final.cpu.pc = 0x60065954 ∧ final.cpu.regs 2 = top ∧ final.cpu.regs 20 = Wipe.base ∧
  Frame.Represents final.data buf

structure Boundary (top : UInt32) (dst : Region) (j : UInt32) (buf : Buf) (mid : Machine) : Prop where
  pc : mid.cpu.pc = 0x6006594c
  stack : mid.cpu.regs 2 = top
  count : mid.cpu.regs 9 = j + 1
  base : mid.cpu.regs 18 = Wipe.base
  pointer : mid.cpu.regs 20 = Wipe.base
  dest : mid.cpu.regs 25 = Wipe.base + (dst.off + j)
  words : Words top dst mid.data
  rep : Frame.Represents mid.data buf

def Next (top : UInt32) (dst : Region) (j : UInt32) (pos : Fin 136) (buf : Buf) (final : Machine) : Prop :=
  if rate : pos.val = 135 then Boundary top dst j buf final
  else if j + 1 < dst.len then Ready top dst (j + 1) ⟨pos.val + 1, by omega⟩ buf final
  else Exit top buf final

private theorem advance {packed : Frame.Regs} {data : RV32Memory.Bytes} {top j : UInt32}
    {pos : Fin 136} {dst : Region} {buf : Buf} (topEq : packed 2 = top) (ptrEq : packed 8 = Wipe.base)
    (countEq : packed 9 = j + 1) (idxEq : packed 24 = index pos)
    (destEq : packed 25 = Wipe.base + (dst.off + j)) (saved : Words top dst data)
    (written : Frame.Represents data buf) :
    Next top dst j pos buf ⟨⟨SqueezeTail.target pos j dst.len, SqueezeTail.registers pos dst.len packed⟩, data⟩ := by
  unfold Next SqueezeTail.target SqueezeTail.registers
  split
  · exact ⟨rfl, topEq, countEq, ptrEq, ptrEq, destEq, saved, written⟩
  next rate =>
    split
    next more =>
      refine ⟨rfl, topEq, congrArg (· + 1) countEq, ptrEq, ptrEq, ?_, ?_, more, saved, written⟩
      · change packed 24 + 1 = (pos.val + 1).toUInt32
        rw [idxEq, index, Nat.toUInt32_eq, Nat.toUInt32_eq, UInt32.ofNat_add]; rfl
      · change packed 25 + 1 = _; rw [destEq, UInt32.add_assoc, UInt32.add_assoc]
    · exact ⟨rfl, topEq, ptrEq, written⟩

theorem step {fetch : Fetch} (code : Code fetch) {allowed : Writable} (permits : Wipe.Permits allowed)
    {regs : Frame.Regs} (stack : Stack allowed regs) {dst : Region} {j : UInt32} {pos : Fin 136} {buf : Buf} {mid : Machine}
    (ready : Ready (sp regs) dst j pos buf mid) :
    ∃ steps final, RV32Memory.run fetch allowed steps mid = some final ∧
      Next (sp regs) dst j pos (wr dst buf j (index pos) ready.active (bounds pos).1) final := by
  let loaded := live mid.cpu.regs mid.data
  let data := SqueezeRead.saved mid.cpu.regs mid.data
  let packed := SqueezePack.registers loaded
  have ran := loads code.read code.last code.runtime permits (stack.words 2) (stack.words 3) ready
  obtain ⟨stored, words, _⟩ := spill ready
  have after : Frame.Represents data buf := by
    intro offset fits
    unfold data
    rw [stored, SqueezeEntry.unchanged stack _ _ (by decide) (by decide) (Frame.arena_bound _ fits),
      ready.rep offset fits]
  have inputs : SqueezeByte.Inputs loaded buf pos := lanes permits pos ready.base ready.idx ready.rep after
  have value : (packed 10).toUInt8 = sb buf (index pos) (bounds pos).1 :=
    (SqueezePack.output loaded).trans (SqueezeByte.selected loaded buf pos ready.idx inputs _)
  obtain ⟨top, base, count, one, idx, dest⟩ := SqueezeByte.preserved loaded
  have topEq : packed 2 = sp regs := top.trans ready.stack
  have ptrEq : packed 8 = Wipe.base := base.trans ready.base
  have countEq : packed 9 = j + 1 := count.trans ready.count
  have idxEq : packed 24 = index pos := idx.trans ready.idx
  have destEq : packed 25 = Wipe.base + (dst.off + j) := dest.trans ready.dest
  obtain ⟨_, lower, upper, _⟩ := destination ready.active
  have saved : Words (sp regs) dst (SqueezeTail.saved packed data) := by
    rw [SqueezeTail.saved, destEq]; exact keep words stack.apart upper _
  have written : Frame.Represents (SqueezeTail.saved packed data) (wr dst buf j (index pos) ready.active (bounds pos).1) := by
    rw [SqueezeTail.saved, destEq, value]; exact SqueezeWindow.write after pos ready.active
  have bound : dst.len ≤ 65536 := by
    have fits := dst.fits
    change dst.off.toNat + dst.len.toNat ≤ 65536 at fits
    change dst.len.toNat ≤ 65536
    omega
  have tail := SqueezeTail.run code.tail allowed packed data pos j dst.len ready.active bound idxEq countEq one
    (by rw [destEq]; exact permits _ lower upper) (by rw [topEq]; exact stack.words 1)
    (by rw [topEq]; exact saved.length)
  have middle := (RV32Memory.run_append ran (SqueezePack.steps (loaded 24))).trans
    (SqueezePack.run code.pack allowed loaded data)
  exact ⟨_, _, (RV32Memory.run_append middle (SqueezeTail.steps pos)).trans tail,
    advance topEq ptrEq countEq idxEq destEq saved written⟩

end LeanKey.Machine.SqueezeLoop

#print axioms LeanKey.Machine.SqueezeLoop.step
