import LeanNative.Semantics.RV32Memory

set_option autoImplicit false

namespace LeanKey.Machine.LeavesFrame

open LeanNative LeanNative.RV32Leaf LeanNative.RV32Memory

def Spill (fetch : Fetch) (pc : UInt32) (src : Reg) (off : UInt32) : Prop :=
  fetchInst fetch pc = none ∧ storeAt fetch pc = none ∧ stackAt fetch pc = some ⟨true, src, off⟩

def Code (fetch : Fetch) : Prop :=
  fetchInst fetch 0x60069e22 = some (.branch false 15 14 0xa16) ∧
  fetchInst fetch 0x60069e26 = some (.addi 2 0xffffffc0) ∧
  Spill fetch 0x60069e28 1 60 ∧
  Spill fetch 0x60069e2a 8 56 ∧
  Spill fetch 0x60069e2c 9 52 ∧
  Spill fetch 0x60069e2e 18 48 ∧
  Spill fetch 0x60069e30 19 44 ∧
  Spill fetch 0x60069e32 20 40 ∧
  Spill fetch 0x60069e34 21 36 ∧
  Spill fetch 0x60069e36 22 32 ∧
  Spill fetch 0x60069e38 23 28 ∧
  Spill fetch 0x60069e3a 24 24 ∧
  Spill fetch 0x60069e3c 25 20 ∧
  Spill fetch 0x60069e3e 26 16 ∧
  Spill fetch 0x60069e40 27 12 ∧
  fetchInst fetch 0x6006a838 = some (.jr 1)

set_option synthInstance.maxSize 4096 in
instance (fetch : Fetch) : Decidable (Code fetch) := by unfold Code Spill; infer_instance

def sp (regs : Reg → UInt32) := regs 2 - 64

def pushed (regs : Reg → UInt32) (r : Reg) := if r = 2 then sp regs else regs r

def Access (allowed : Writable) (top : UInt32) : Prop :=
  ∀ i : Fin 13, wordAllowed allowed (top + UInt32.ofNat (12 + 4 * i.val)) = true

def saved (regs : Reg → UInt32) (data : Bytes) : Bytes :=
  let data := RV32Word.store data (sp regs + 60) (regs 1)
  let data := RV32Word.store data (sp regs + 56) (regs 8)
  let data := RV32Word.store data (sp regs + 52) (regs 9)
  let data := RV32Word.store data (sp regs + 48) (regs 18)
  let data := RV32Word.store data (sp regs + 44) (regs 19)
  let data := RV32Word.store data (sp regs + 40) (regs 20)
  let data := RV32Word.store data (sp regs + 36) (regs 21)
  let data := RV32Word.store data (sp regs + 32) (regs 22)
  let data := RV32Word.store data (sp regs + 28) (regs 23)
  let data := RV32Word.store data (sp regs + 24) (regs 24)
  let data := RV32Word.store data (sp regs + 20) (regs 25)
  let data := RV32Word.store data (sp regs + 16) (regs 26)
  RV32Word.store data (sp regs + 12) (regs 27)

def Intact (regs : Reg → UInt32) (data : Bytes) : Prop :=
  let word := fun off => RV32Word.load data (sp regs + off)
  word 60 = regs 1 ∧ word 56 = regs 8 ∧ word 52 = regs 9 ∧ word 48 = regs 18 ∧
  word 44 = regs 19 ∧ word 40 = regs 20 ∧ word 36 = regs 21 ∧ word 32 = regs 22 ∧
  word 28 = regs 23 ∧ word 24 = regs 24 ∧ word 20 = regs 25 ∧ word 16 = regs 26 ∧
  word 12 = regs 27

private def byteOffset (off : UInt32) (i : Fin 4) :=
  if i = 0 then off else off + UInt32.ofNat i.val

private theorem load_other (data : Bytes) (base offset slot value : UInt32)
    (apart : ∀ i j : Fin 4, byteOffset slot i ≠ byteOffset offset j) :
    RV32Word.load (RV32Word.store data (base + offset) value) (base + slot) =
      RV32Word.load data (base + slot) := by
  apply RV32Word.load_congr <;> apply RV32Word.store_other
  all_goals simp only [UInt32.add_assoc, ne_eq, UInt32.add_right_inj]
  all_goals first
    | exact apart 0 0 | exact apart 0 1 | exact apart 0 2 | exact apart 0 3
    | exact apart 1 0 | exact apart 1 1 | exact apart 1 2 | exact apart 1 3
    | exact apart 2 0 | exact apart 2 1 | exact apart 2 2 | exact apart 2 3
    | exact apart 3 0 | exact apart 3 1 | exact apart 3 2 | exact apart 3 3

theorem saved_intact (regs : Reg → UInt32) (data : Bytes) : Intact regs (saved regs data) := by
  unfold Intact saved
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals simp (disch := decide +kernel) only [RV32Word.load_store, load_other]

set_option maxHeartbeats 1500000 in
theorem run {fetch : Fetch} (code : Code fetch) (allowed : Writable) (regs : Reg → UInt32)
    (data : Bytes) (active : regs 15 < regs 14) (access : Access allowed (sp regs)) :
    RV32Memory.run fetch allowed 15 ⟨⟨0x60069e22, regs⟩, data⟩ =
      some ⟨⟨0x60069e42, pushed regs⟩, saved regs data⟩ := by
  obtain ⟨branch, push, s1, s8, s9, s18, s19, s20, s21, s22, s23, s24, s25, s26, s27, _⟩ := code
  rw [reg_next _ branch]
  simp [execute, State.read, active]
  rw [reg_next _ push]
  have frame : regs 2 + 0xffffffc0 = sp regs := by rw [sp, UInt32.sub_eq_add_neg]; rfl
  simp [execute, State.read, State.write, frame]
  have eqRegs : (fun r : Reg => if r ≠ 0 ∧ r = 2 then sp regs else regs r) = pushed regs := by
    funext r
    by_cases h : r = 2 <;> simp [pushed, h]
  rw [eqRegs]
  rw [stack_next _ s1.1 s1.2.1 s1.2.2 (by exact access 12)]
  rw [stack_next _ s8.1 s8.2.1 s8.2.2 (by exact access 11)]
  rw [stack_next _ s9.1 s9.2.1 s9.2.2 (by exact access 10)]
  rw [stack_next _ s18.1 s18.2.1 s18.2.2 (by exact access 9)]
  rw [stack_next _ s19.1 s19.2.1 s19.2.2 (by exact access 8)]
  rw [stack_next _ s20.1 s20.2.1 s20.2.2 (by exact access 7)]
  rw [stack_next _ s21.1 s21.2.1 s21.2.2 (by exact access 6)]
  rw [stack_next _ s22.1 s22.2.1 s22.2.2 (by exact access 5)]
  rw [stack_next _ s23.1 s23.2.1 s23.2.2 (by exact access 4)]
  rw [stack_next _ s24.1 s24.2.1 s24.2.2 (by exact access 3)]
  rw [stack_next _ s25.1 s25.2.1 s25.2.2 (by exact access 2)]
  rw [stack_next _ s26.1 s26.2.1 s26.2.2 (by exact access 1)]
  rw [stack_next _ s27.1 s27.2.1 s27.2.2 (by exact access 0)]
  rfl

theorem exit {fetch : Fetch} (code : Code fetch) (allowed : Writable) (regs : Reg → UInt32)
    (data : Bytes) (done : regs 14 ≤ regs 15) :
    RV32Memory.run fetch allowed 2 ⟨⟨0x60069e22, regs⟩, data⟩ =
      some ⟨⟨regs 1 &&& 0xfffffffe, regs⟩, data⟩ := by
  obtain ⟨branch, _, _, _, _, _, _, _, _, _, _, _, _, _, _, ret⟩ := code
  rw [reg_next _ branch]
  simp [execute, State.read, UInt32.not_lt.mpr done]
  rw [reg_next _ ret]
  rfl

end LeanKey.Machine.LeavesFrame

#print axioms LeanKey.Machine.LeavesFrame.Code
#print axioms LeanKey.Machine.LeavesFrame.run
#print axioms LeanKey.Machine.LeavesFrame.exit
#print axioms LeanKey.Machine.LeavesFrame.saved_intact
