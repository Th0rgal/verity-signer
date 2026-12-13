import LeanNative.Semantics.RV32Spill
import verification.RV32XorFrame
import verification.RV32RoundsCall

set_option autoImplicit false

namespace LeanKey.Machine.RoundsFrame

open LeanNative LeanNative.RV32Leaf LeanNative.RV32Spill

def saves : List Slot := [⟨1, 428⟩, ⟨8, 424⟩, ⟨9, 420⟩, ⟨18, 416⟩, ⟨19, 412⟩,
  ⟨20, 408⟩, ⟨21, 404⟩, ⟨22, 400⟩, ⟨23, 396⟩, ⟨24, 392⟩, ⟨25, 388⟩, ⟨26, 384⟩, ⟨27, 380⟩]

def Code (fetch : Fetch) := fetchInst fetch RoundsCall.target = some (.addi 2 0xfffffe50) ∧
  check fetch 0x60062450 saves = true ∧ fetchInst fetch 0x60062484 = some (.li 12 23) ∧
  fetchInst fetch 0x60062486 = some (.branch false 12 11 8)

instance (fetch : Fetch) : Decidable (Code fetch) := by unfold Code; infer_instance

def pushed (regs : Frame.Regs) : Frame.Regs := fun reg =>
  if reg = 2 then regs 2 + 0xfffffe50 else regs reg

theorem access {allowed : RV32Memory.Writable} {regs : Frame.Regs}
    (prior : XorFrame.Accessible allowed regs) : Permits allowed (pushed regs 2) saves := by
  simp [Permits, saves, pushed, UInt32.add_assoc]
  simpa only [XorFrame.Accessible, XorFrame.sp, UInt32.add_assoc, UInt32.reduceAdd] using prior

theorem same (regs : Frame.Regs) (data : RV32Memory.Bytes) :
    saves.foldl (save (pushed regs)) data = XorFrame.saved regs data := by
  simp [saves, save, pushed, XorFrame.saved, XorFrame.sp, UInt32.add_assoc]

theorem run {fetch : Fetch} (code : Code fetch) {allowed : RV32Memory.Writable}
    (regs : Frame.Regs) (data : RV32Memory.Bytes) (prior : XorFrame.Accessible allowed regs)
    (zero : regs 11 = 0) :
    RV32Memory.run fetch allowed 16 ⟨⟨RoundsCall.target, regs⟩, data⟩ =
      some ⟨⟨0x6006248e, fun reg => if reg = 12 then 23 else pushed regs reg⟩, XorFrame.saved regs data⟩ := by
  obtain ⟨push, spills, bound, branch⟩ := code
  have ran := validate (regs := pushed regs) spills (access prior) data
  rw [same] at ran
  have pushedEq : execute ⟨RoundsCall.target, regs⟩ (.addi 2 0xfffffe50) =
      ⟨0x60062450, pushed regs⟩ := by
    simp [execute, State.read, State.write, RoundsCall.target]
    funext reg
    by_cases dest : reg = 2 <;> simp [pushed, dest]
  rw [RV32Memory.reg_next _ push]
  simp only [pushedEq]
  change RV32Memory.run fetch allowed (saves.length + 2) ⟨⟨0x60062450, pushed regs⟩, data⟩ = _
  rw [RV32Memory.run_append ran 2, RV32Memory.reg_next _ (by exact bound),
    RV32Memory.reg_next _ (by exact branch)]
  simp [RV32Memory.run, execute, State.read, State.write, pushed, zero, saves]
  funext reg
  by_cases dest : reg = 12 <;> simp [dest]

end LeanKey.Machine.RoundsFrame

#print axioms LeanKey.Machine.RoundsFrame.access
#print axioms LeanKey.Machine.RoundsFrame.same
#print axioms LeanKey.Machine.RoundsFrame.run
#print axioms LeanNative.RV32Spill.validate
