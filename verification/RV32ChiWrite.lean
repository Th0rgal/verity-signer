import verification.RV32ChiStart
import verification.RV32ChiHeadStores

set_option autoImplicit false

namespace LeanKey.Machine.ChiWrite

open LeanNative LeanNative.RV32Leaf LeanKey.Fast RoundsStack ChiHeadStores

def written (buf : Buf) := st buf 0 (ChiStart.value buf) (by decide)

def resume (current : Buf) :=
  let mixed := chiF current 1
  LaneResume.afterPermute (roundsF (st mixed 0 (ld mixed 0 (by decide) ^^^ rcF 0) (by decide)) 1)

theorem source (buf : Buf) : resume (written buf) = PiSweep.resume buf := by
  unfold PiSweep.resume
  rw [chiF, dite_eq_left (by decide)]
  rfl

theorem arena {allowed : RV32Memory.Writable} {regs : Frame.Regs} (stack : Stack allowed regs)
    (data : RV32Memory.Bytes) (lo hi addr : UInt32) (below : addr < Wipe.limit) :
    saved data (sp regs) lo hi addr = LoopStoreValue.written data 0 lo hi addr := by
  simp (disch := decide) only [saved, RV32Memory.put, unchanged stack.apart _ below]
  rfl

theorem loadPut {allowed : RV32Memory.Writable} {regs : Frame.Regs} (stack : Stack allowed regs)
    (data : RV32Memory.Bytes) (addr : UInt32) (value : UInt8) (slot : UInt32)
    (below : addr < Wipe.limit) (fits : slot.toNat ≤ 428) :
    RV32Word.load (RV32Memory.put data addr value) (sp regs + slot) =
      RV32Word.load data (sp regs + slot) := by
  have diff (off : UInt32) (small : off < 432) : sp regs + off ≠ addr :=
    Ne.symm (UInt32.ne_of_lt (UInt32.lt_of_lt_of_le below (stack.apart _ small)))
  apply RV32Word.load_congr
  all_goals try rw [UInt32.add_assoc]
  all_goals rw [RV32Memory.put, ite_eq_right (diff _ (by
    simp only [UInt32.lt_iff_toNat_lt, UInt32.toNat_add, UInt32.reduceToNat]; omega))]

theorem slots {allowed : RV32Memory.Writable} {regs : Frame.Regs} (stack : Stack allowed regs)
    {data : RV32Memory.Bytes} (prior : PiLoop.Slots (sp regs) data) (lo hi : UInt32) :
    PiLoop.Slots (sp regs) (saved data (sp regs) lo hi) := by
  unfold PiLoop.Slots at prior ⊢
  simpa (disch := decide) only [saved, loadPut stack, XorFrame.load_other] using prior

def Ready (top : UInt32) (buf : Buf) (final : RV32Memory.Machine) :=
  let live := final.cpu.regs
  final.cpu.pc = 0x60063bfc ∧ live 2 = top ∧ live 24 = Wipe.base ∧ live 19 = Wipe.base + 215 ∧
    live 9 = 1 ∧ live 12 = 3 ∧ live 13 = 2 ∧ live 23 = 28 ∧ PiLoop.Slots top final.data ∧
    Frame.Represents final.data (written buf) ∧
    ∃ prior, ChiStart.Ready top buf prior ∧
      final.data = saved prior.data top (prior.cpu.regs 8) (prior.cpu.regs 9)

theorem advance {fetch : Fetch} (code : Code fetch) (runtime : Loaded fetch Wipe.boxPC Wipe.boxBytes)
    {allowed : RV32Memory.Writable} (permits : Wipe.Permits allowed) {regs : Frame.Regs}
    (stack : Stack allowed regs) {buf : Buf} {mid : RV32Memory.Machine}
    (ready : ChiStart.Ready (sp regs) buf mid) :
    ∃ final, RV32Memory.run fetch allowed 90 mid = some final ∧ Ready (sp regs) buf final := by
  have witness := ready
  obtain ⟨pc, top, base, ptr, value, prior, rep⟩ := ready
  have ran := ChiHeadStores.run code runtime permits stack mid.cpu.regs mid.data top base
  rw [← pc, top] at ran
  have updated := LoopStoreValue.refines rep (show (0 : UInt32) < 50 by decide)
    (mid.cpu.regs 8) (mid.cpu.regs 9)
  rw [value] at updated
  refine ⟨_, ran, rfl, top, base, ptr, rfl, rfl, rfl, rfl, slots stack prior _ _, ?_, mid, witness, rfl⟩
  intro pos fits
  exact (arena stack _ _ _ _ (Frame.arena_bound pos fits)).trans (updated pos fits)

def Linked (regs : Frame.Regs) (input : Buf) (final : RV32Memory.Machine) :=
  Ready (sp regs) (trp (ThetaWrite.written (RoundsStart.absorbed input)) 1) final ∧
    resume (LaneResume.snapshot final.data) = keygenF input

theorem linked {fetch : Fetch} (head : ChiHead.Code fetch) (stores : Code fetch)
    (runtime : Loaded fetch Wipe.boxPC Wipe.boxBytes) {allowed : RV32Memory.Writable}
    (permits : Wipe.Permits allowed) {regs : Frame.Regs} (stack : Stack allowed regs)
    {input : Buf} {mid : RV32Memory.Machine} (ready : PiSweep.Ready regs input mid) :
    ∃ final, RV32Memory.run fetch allowed 362 mid = some final ∧ Linked regs input final := by
  obtain ⟨exit, keygen⟩ := ready
  obtain ⟨calculated, first, computed, _⟩ := ChiStart.advance head runtime permits stack exit
  obtain ⟨final, last, done⟩ := advance stores runtime permits stack computed
  refine ⟨final, (RV32Memory.run_append first 90).trans last, done, ?_⟩
  rw [LaneResume.recover exit.2.2.2] at keygen
  obtain ⟨_, _, _, _, _, _, _, _, _, rep, _⟩ := done
  rw [LaneResume.recover rep, source]
  exact keygen

end LeanKey.Machine.ChiWrite

#print axioms LeanKey.Machine.ChiWrite.source
#print axioms LeanKey.Machine.ChiWrite.arena
#print axioms LeanKey.Machine.ChiWrite.loadPut
#print axioms LeanKey.Machine.ChiWrite.slots
#print axioms LeanKey.Machine.ChiWrite.advance
#print axioms LeanKey.Machine.ChiWrite.linked
