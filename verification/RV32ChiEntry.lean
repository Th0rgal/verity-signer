import verification.RV32ChiWrite

set_option autoImplicit false

namespace LeanKey.Machine.ChiEntry

open LeanNative LeanKey.Fast RhoPointers

def off (index : Lane) := 8 * (25 + lane index)
def ptr (index : Lane) := Wipe.base + off index + 7
def neighbor (index : Lane) (delta : UInt32) :=
  25 + 5 * (lane index / 5) + (lane index + delta) % 5

def Entry (top : UInt32) (index : Lane) (buf : Buf) (state : RV32Memory.Machine) :=
  let live := state.cpu.regs
  state.cpu.pc = 0x60063bfc ∧ live 2 = top ∧ live 24 = Wipe.base ∧ live 19 = ptr index ∧
    live 9 = lane index ∧ live 12 = live 9 + 2 ∧ live 13 = live 9 + 1 ∧
    live 23 = live 9 + 27 ∧ RoundState.Pointers top state.data ∧ Frame.Represents state.data buf

theorem initial {top : UInt32} {buf : Buf} {state : RV32Memory.Machine}
    (ready : ChiWrite.Ready top buf state) : Entry top 0 (ChiWrite.written buf) state := by
  obtain ⟨pc, sp, base, addr, current, second, first, count, slots, rep, _⟩ := ready
  refine ⟨pc, sp, base, addr, current, ?_, ?_, ?_, slots, rep⟩
  all_goals rw [current]
  exact second
  exact first
  exact count

theorem bounds : ∀ index : Lane, 25 + lane index < 50 ∧ neighbor index 1 < 50 ∧
    neighbor index 2 < 50 := by decide +kernel

def value (buf : Buf) (index : Lane) :=
  ld buf (25 + lane index) (bounds index).1 ^^^
    (~~~ ld buf (neighbor index 1) (bounds index).2.1 &&& ld buf (neighbor index 2) (bounds index).2.2)

def Kept (top : UInt32) (before after : RV32Memory.Bytes) :=
  ∀ offset : UInt32, offset.toNat ≤ 348 ∨ (372 ≤ offset.toNat ∧ offset.toNat ≤ 428) →
    RV32Word.load after (top + offset) = RV32Word.load before (top + offset)

theorem keepStore (top : UInt32) (data : RV32Memory.Bytes) (slot value : UInt32)
    (low : 352 ≤ slot.toNat) (high : slot.toNat ≤ 368) :
    Kept top data (RV32Word.store data (top + slot) value) := by
  intro offset bound
  apply XorFrame.load_other
  rcases bound with small | ⟨large, fits⟩
  · intro left right
    exact Ne.symm (ByteLayout.apart (pos := slot) (other := offset)
      (by change slot.toNat ≤ 428; omega) (by omega) right left)
  · exact ByteLayout.apart fits (by omega)

theorem Kept.trans {top : UInt32} {before mid after : RV32Memory.Bytes}
    (first : Kept top before mid) (second : Kept top mid after) : Kept top before after :=
  fun offset bound => (second offset bound).trans (first offset bound)

end LeanKey.Machine.ChiEntry

#print axioms LeanKey.Machine.ChiEntry.initial
#print axioms LeanKey.Machine.ChiEntry.bounds
#print axioms LeanKey.Machine.ChiEntry.keepStore
#print axioms LeanKey.Machine.ChiEntry.Kept.trans
