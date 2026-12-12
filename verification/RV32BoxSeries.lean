import verification.RV32KeygenCall

set_option autoImplicit false

namespace LeanKey.Machine.BoxSeries

open LeanNative.RV32Leaf

def start (index : Nat) : UInt32 := 0x60064e16 + UInt32.ofNat (index * 12)

abbrev Code (fetch : Fetch) (index : Nat) :=
  BoxCall.Code fetch (start index) 0xffffd000 (Wipe.boxPC - (start index + 4 + 0xffffd000))

theorem series {fetch : Fetch} (blocks : ∀ index : Fin 199, Code fetch index.val)
    (runtime : Loaded fetch Wipe.boxPC Wipe.boxBytes) (index left : Nat)
    (total : index + left = 199) (regs : Frame.Regs) :
    ∃ last, run fetch (8 * left) ⟨start index, regs⟩ = some ⟨start 199, last⟩ ∧ Preserved regs last := by
  induction left generalizing index regs with
  | zero =>
    rw [Nat.add_zero] at total
    subst index
    exact ⟨regs, rfl, fun _ _ => rfl⟩
  | succ left ih =>
    have step := BoxCall.call runtime (blocks ⟨index, by omega⟩) regs
    have inc : start index + 12 = start (index + 1) := by
      rw [start, start, Nat.succ_mul, UInt32.ofNat_add, UInt32.add_assoc]; rfl
    change run fetch 8 ⟨start index, regs⟩ = some ⟨start index + 12, _⟩ at step
    rw [inc] at step
    obtain ⟨last, tail, kept⟩ := ih (index + 1) (by omega) (Wipe.called regs (start (index + 1)))
    have stable : Preserved regs (Wipe.called regs (start (index + 1))) := by provePreserved
    rw [Nat.mul_succ, Nat.add_comm]
    exact ⟨last, (run_append step _).trans tail, stable.trans kept⟩

def entry : UInt32 := 0x6006576a
def image : List UInt8 := [0x13, 0x06, 0x80, 0x0c, 0x4e, 0x85, 0x81, 0x45,
  0x97, 0xf0, 0x00, 0x00, 0xe7, 0x80, 0x80, 0xac]

theorem call {fetch : Fetch} (loaded : Loaded fetch entry image) (regs : Frame.Regs)
    (base : regs 19 = Wipe.base) :
    ∃ last, run fetch 5 ⟨entry, regs⟩ = some ⟨0x6007423a, last⟩ ∧ last 1 = 0x6006577a ∧
      last 10 = Wipe.base ∧ last 11 = 0 ∧ last 12 = 200 ∧ Preserved regs last := by
  simp only [Loaded, image, entry, UInt32.reduceAdd] at loaded
  unfold entry
  arenaCallInsn (.immediate 12 0 200) using loaded
  arenaCallInsn (.compact .add 10 0 19) using loaded
  arenaCallInsn (.li 11 0) using loaded
  arenaCallInsn (.auipc 1 0xf000) using loaded
  arenaCallInsn (.jalr 1 1 0xfffffac8) using loaded
  simp [run, execute, Op.eval, State.read, State.write, base]
  provePreserved

end LeanKey.Machine.BoxSeries

#print axioms LeanKey.Machine.BoxSeries.series
#print axioms LeanKey.Machine.BoxSeries.call
