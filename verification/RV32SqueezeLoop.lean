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

def update (buf : Buf) (pos : Fin 50) :=
  wr KeygenSponge.dst buf (index pos) (index pos) (bounds pos).1 (bounds pos).2.1

def Exit (top : UInt32) (buf : Buf) (final : Machine) :=
  final.cpu.pc = 0x60065954 ∧ final.cpu.regs 2 = top ∧ final.cpu.regs 20 = Wipe.base ∧
  Frame.Represents final.data buf

def Next (top : UInt32) (pos : Fin 50) (buf : Buf) (final : Machine) : Prop :=
  if more : pos.val + 1 < 50 then Ready top ⟨pos.val + 1, more⟩ buf final else Exit top buf final

private theorem advance {packed : Frame.Regs} {data : RV32Memory.Bytes} {top : UInt32}
    {pos : Fin 50} {buf : Buf} (topEq : packed 2 = top) (ptrEq : packed 8 = Wipe.base)
    (countEq : packed 9 = index pos + 1) (idxEq : packed 24 = index pos)
    (destEq : packed 25 = Wipe.base + (432 + index pos)) (saved : Words top data)
    (written : Frame.Represents data buf) :
    Next top pos buf ⟨⟨if pos.val = 49 then 0x60065954 else 0x6006583e, SqueezeTail.registers packed⟩, data⟩ := by
  unfold Next
  split
  next more =>
    rw [ite_eq_right (by omega : pos.val ≠ 49)]
    have successor : index ⟨pos.val + 1, more⟩ = index pos + 1 := by
      unfold index; rw [Nat.toUInt32_eq, UInt32.ofNat_add]; rfl
    refine ⟨rfl, topEq, ?_, ptrEq, ptrEq, ?_, ?_, saved, written⟩
    · change packed 9 + 1 = _; rw [countEq, successor]
    · change packed 24 + 1 = _; rw [idxEq, successor]
    · change packed 25 + 1 = _; rw [destEq, successor, UInt32.add_assoc, UInt32.add_assoc]
  next last =>
    rw [ite_eq_left (by omega : pos.val = 49)]
    exact ⟨rfl, topEq, ptrEq, written⟩

theorem step {fetch : Fetch} (code : Code fetch) {allowed : Writable} (permits : Wipe.Permits allowed)
    {regs : Frame.Regs} (stack : Stack allowed regs) {pos : Fin 50} {buf : Buf} {mid : Machine}
    (ready : Ready (sp regs) pos buf mid) :
    ∃ steps final, RV32Memory.run fetch allowed steps mid = some final ∧
      Next (sp regs) pos (update buf pos) final := by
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
  have value : (packed 10).toUInt8 = sb buf (index pos) (bounds pos).2.1 :=
    (SqueezePack.output loaded).trans (SqueezeByte.selected loaded buf pos ready.idx inputs _)
  obtain ⟨top, base, count, one, idx, dest⟩ := SqueezeByte.preserved loaded
  have topEq : packed 2 = sp regs := top.trans ready.stack
  have ptrEq : packed 8 = Wipe.base := base.trans ready.base
  have countEq : packed 9 = index pos + 1 := count.trans ready.count
  have idxEq : packed 24 = index pos := idx.trans ready.idx
  have destEq : packed 25 = Wipe.base + (432 + index pos) := dest.trans ready.dest
  have lower := (bounds pos).2.2.2.1
  have upper := (bounds pos).2.2.2.2.1
  have saved : Words (sp regs) (SqueezeTail.saved packed data) := by
    rw [SqueezeTail.saved, destEq]; exact keep words stack.apart upper _
  have written : Frame.Represents (SqueezeTail.saved packed data) (update buf pos) := by
    rw [SqueezeTail.saved, destEq, value]; exact SqueezeWindow.write after pos
  have tail := SqueezeTail.run code.tail allowed packed data pos idxEq countEq one
    (by rw [destEq]; exact permits _ lower upper) (by rw [topEq]; exact stack.words 1)
    (by rw [topEq]; exact saved.length)
  have middle := (RV32Memory.run_append ran (SqueezePack.steps (loaded 24))).trans
    (SqueezePack.run code.pack allowed loaded data)
  exact ⟨_, _, (RV32Memory.run_append middle 11).trans tail,
    advance topEq ptrEq countEq idxEq destEq saved written⟩

theorem refines {fetch : Fetch} (code : Code fetch) {allowed : Writable} (permits : Wipe.Permits allowed)
    {regs : Frame.Regs} (stack : Stack allowed regs) {pos : Fin 50} {buf : Buf} {mid : Machine}
    (ready : Ready (sp regs) pos buf mid) :
    ∃ steps final, RV32Memory.run fetch allowed steps mid = some final ∧
      Exit (sp regs) (squeezeF KeygenSponge.dst buf (index pos) (index pos) (bounds pos).2.1) final := by
  obtain ⟨cost, next, ran, done⟩ := step code permits stack ready
  have rate : ∀ i : Fin 50, index i + 1 ≠ 136 := by decide +kernel
  rw [squeezeF, dite_eq_left (bounds pos).1, dite_eq_right (rate pos)]
  unfold Next at done
  split at done
  next more =>
    have successor : index ⟨pos.val + 1, more⟩ = index pos + 1 := by
      unfold index; rw [Nat.toUInt32_eq, UInt32.ofNat_add]; rfl
    obtain ⟨steps, final, rest, exit⟩ := refines code permits stack done
    simp only [← successor]
    exact ⟨_, final, (RV32Memory.run_append ran steps).trans rest, exit⟩
  next last =>
    have endPos : ∀ i : Fin 50, ¬ i.val + 1 < 50 → index i + 1 = 50 := by decide +kernel
    simp only [endPos pos last]
    rw [squeezeF, dite_eq_right (by decide)]
    exact ⟨cost, next, ran, done⟩
termination_by 50 - pos.val
decreasing_by omega

def Linked (regs : Frame.Regs) (input : Buf) (final : Machine) :=
  Exit (sp regs) (squeezeF KeygenSponge.dst
    (permute (xorLanes KeygenSponge.src 31 true 0 (LaneDispatch.state input) 0)) 0 0 (by decide)) final ∧
  LaneResume.afterSqueeze (LaneResume.snapshot final.data) = keygenF input

theorem linked {fetch : Fetch} (code : Code fetch) {allowed : Writable} (permits : Wipe.Permits allowed)
    {regs : Frame.Regs} (stack : Stack allowed regs) {input : Buf} {mid : Machine}
    (entry : SqueezeEntry.Ready regs input mid) :
    ∃ steps final, RV32Memory.run fetch allowed steps mid = some final ∧ Linked regs input final := by
  obtain ⟨pc, top, rep, source, prior, _, registers, saved⟩ := entry
  have ready : Ready (sp regs) 0
      (permute (xorLanes KeygenSponge.src 31 true 0 (LaneDispatch.state input) 0)) mid := by
    refine ⟨pc, top, ?_, ?_, ?_, ?_, ?_, ?_, rep⟩
    · rw [registers]; rfl
    · rw [registers]; rfl
    · rw [registers]; rfl
    · rw [registers]; rfl
    · rw [registers]; rfl
    · rw [saved]; exact setup ..
  obtain ⟨cost, final, ran, done⟩ := refines code permits stack ready
  refine ⟨cost, final, ran, done, ?_⟩
  rw [LaneResume.recover rep] at source
  rw [LaneResume.recover done.2.2.2]
  exact source

end LeanKey.Machine.SqueezeLoop

#print axioms LeanKey.Machine.SqueezeLoop.step
#print axioms LeanKey.Machine.SqueezeLoop.refines
#print axioms LeanKey.Machine.SqueezeLoop.linked
