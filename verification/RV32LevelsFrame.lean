import verification.RV32SpongeFrame
import verification.RV32XorFrame
import verification.RV32LeavesFrame

set_option autoImplicit false
namespace LeanKey.Machine.LevelsFrame
open LeanNative LeanNative.RV32Leaf LeanNative.RV32Memory

abbrev sp := SpongeFrame.sp
abbrev pushed := SpongeFrame.pushed
abbrev saved := SpongeFrame.saved
abbrev Intact := SpongeFrame.Intact
abbrev Spill := LeavesFrame.Spill

def HeaderCode (f : Fetch) : Prop :=
  fetchInst f 0x600695ca = some (.addi 2 0xffffffb0) ∧
  Spill f 0x600695cc 1 76 ∧
  Spill f 0x600695ce 8 72 ∧
  Spill f 0x600695d0 9 68 ∧
  Spill f 0x600695d2 18 64 ∧
  Spill f 0x600695d4 19 60 ∧
  Spill f 0x600695d6 20 56 ∧
  Spill f 0x600695d8 21 52 ∧
  Spill f 0x600695da 22 48 ∧
  Spill f 0x600695dc 23 44 ∧
  Spill f 0x600695de 24 40 ∧
  Spill f 0x600695e0 25 36 ∧
  Spill f 0x600695e2 26 32 ∧
  Spill f 0x600695e4 27 28

set_option synthInstance.maxSize 4096 in
instance (f) : Decidable (HeaderCode f) := by unfold HeaderCode Spill LeavesFrame.Spill; infer_instance

def SetupCode (f : Fetch) : Prop :=
  fetchInst f 0x600695e6 = some (.compact .add 23 0 13) ∧
  Spill f 0x600695e8 12 16 ∧ Spill f 0x600695ea 11 12 ∧
  fetchInst f 0x600695ec = some (.compact .add 8 0 10) ∧ Spill f 0x600695ee 15 8 ∧
  fetchInst f 0x600695f0 = some (.branch false 16 15 0x5a0)

instance (f) : Decidable (SetupCode f) := by unfold SetupCode Spill LeavesFrame.Spill; infer_instance

def Code (f : Fetch) := HeaderCode f ∧ SetupCode f
instance (f) : Decidable (Code f) := by unfold Code; infer_instance

def Access (allowed : Writable) (regs : Frame.Regs) : Prop :=
  SpongeFrame.Accessible allowed regs ∧ wordAllowed allowed (sp regs + 16) = true ∧
  wordAllowed allowed (sp regs + 12) = true ∧ wordAllowed allowed (sp regs + 8) = true

set_option maxHeartbeats 1500000 in
theorem enter {f} (code : HeaderCode f) (allowed : Writable) (regs : Frame.Regs)
    (data : RV32Memory.Bytes) (access : SpongeFrame.Accessible allowed regs) :
    RV32Memory.run f allowed 14 ⟨⟨0x600695ca,regs⟩,data⟩ =
      some ⟨⟨0x600695e6,pushed regs⟩,saved regs data⟩ := by
  obtain ⟨push,s1,s8,s9,s18,s19,s20,s21,s22,s23,s24,s25,s26,s27⟩ := code
  obtain ⟨a1,a8,a9,a18,a19,a20,a21,a22,a23,a24,a25,a26,a27⟩ := access
  rw [reg_next _ push]
  have pushedCPU : execute ⟨0x600695ca,regs⟩ (.addi 2 0xffffffb0) =
      ⟨0x600695cc,pushed regs⟩ := by
    simp [execute,State.write,State.read]
    funext r
    by_cases h : r=2 <;> simp [pushed,SpongeFrame.pushed,SpongeFrame.sp,h]
  rw [pushedCPU]
  rw [stack_next _ s1.1 s1.2.1 s1.2.2 (by exact a1)]
  rw [stack_next _ s8.1 s8.2.1 s8.2.2 (by exact a8)]
  rw [stack_next _ s9.1 s9.2.1 s9.2.2 (by exact a9)]
  rw [stack_next _ s18.1 s18.2.1 s18.2.2 (by exact a18)]
  rw [stack_next _ s19.1 s19.2.1 s19.2.2 (by exact a19)]
  rw [stack_next _ s20.1 s20.2.1 s20.2.2 (by exact a20)]
  rw [stack_next _ s21.1 s21.2.1 s21.2.2 (by exact a21)]
  rw [stack_next _ s22.1 s22.2.1 s22.2.2 (by exact a22)]
  rw [stack_next _ s23.1 s23.2.1 s23.2.2 (by exact a23)]
  rw [stack_next _ s24.1 s24.2.1 s24.2.2 (by exact a24)]
  rw [stack_next _ s25.1 s25.2.1 s25.2.2 (by exact a25)]
  rw [stack_next _ s26.1 s26.2.1 s26.2.2 (by exact a26)]
  rw [stack_next _ s27.1 s27.2.1 s27.2.2 (by exact a27)]
  rfl

def registers (regs : Frame.Regs) (r : Reg) :=
  if r = 8 then regs 10 else if r = 23 then regs 13 else pushed regs r

def frame (regs : Frame.Regs) (data : RV32Memory.Bytes) :=
  let d := RV32Word.store (saved regs data) (sp regs + 16) (regs 12)
  let d := RV32Word.store d (sp regs + 12) (regs 11)
  RV32Word.store d (sp regs + 8) (regs 15)

theorem intact (regs : Frame.Regs) (data : RV32Memory.Bytes) : Intact regs (frame regs data) := by
  simpa (disch := decide +kernel) only [Intact,SpongeFrame.Intact,frame,XorFrame.load_other] using
    SpongeFrame.saved_intact regs data

theorem arguments (regs : Frame.Regs) (data : RV32Memory.Bytes) :
    let word := fun off => RV32Word.load (frame regs data) (sp regs + off)
    word 16 = regs 12 ∧ word 12 = regs 11 ∧ word 8 = regs 15 := by
  simp (disch := decide +kernel) only [frame,XorFrame.load_other,RV32Word.load_store,and_self]

theorem run {f} (code : Code f) (allowed : Writable) (regs : Frame.Regs)
    (data : RV32Memory.Bytes) (access : Access allowed regs) :
    RV32Memory.run f allowed 20 ⟨⟨0x600695ca,regs⟩,data⟩ =
      some ⟨⟨if regs 16 < regs 15 then 0x600695f4 else 0x60069b90,registers regs⟩,frame regs data⟩ := by
  obtain ⟨header,mv23,s12,s11,mv8,s15,gate⟩ := code
  obtain ⟨abi,a16,a12,a8⟩ := access
  rw [show 20 = 14 + 6 by decide, run_append (enter header allowed regs data abi) 6,
    reg_next _ mv23,stack_next _ s12.1 s12.2.1 s12.2.2 (by exact a16),
    stack_next _ s11.1 s11.2.1 s11.2.2 (by exact a12),reg_next _ mv8,
    stack_next _ s15.1 s15.2.1 s15.2.2 (by exact a8),reg_next _ gate]
  simp [RV32Memory.run,execute,Op.eval,stackExec,StackOp.address,State.read,State.write,SpongeFrame.pushed,frame]
  constructor
  · by_cases h : regs 16 < regs 15
    · simp [h,UInt32.not_le.mpr h]
    · simp [h,UInt32.not_lt.mp h]
  · funext r
    by_cases h : r = 8 <;> by_cases k : r = 23 <;> simp [registers,SpongeFrame.pushed,h,k]

end LeanKey.Machine.LevelsFrame
#print axioms LeanKey.Machine.LevelsFrame.enter
#print axioms LeanKey.Machine.LevelsFrame.intact
#print axioms LeanKey.Machine.LevelsFrame.arguments
#print axioms LeanKey.Machine.LevelsFrame.run
