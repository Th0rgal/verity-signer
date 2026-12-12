import LeanKey.Fast.Demo
import LeanKey.Protocol
import Spec.Fast.Work

namespace Spec.Fast

open LeanKey LeanKey.Fast LeanKey.Protocol

def demoMessage : Bytes := (List.range 36).map fun index => UInt8.ofNat (160 + index)

theorem matchesDemo_iff (s : Buf) (index : UInt32) :
    matchesDemo s index = true ↔ ∀ pos, index.toNat ≤ pos → pos < 36 →
      at_ s (500 + pos) = UInt8.ofNat (160 + pos) := by
  rw [matchesDemo]
  split
  · rename_i more
    have small : index.toNat < 36 := UInt32.lt_iff_toNat_lt.mp more
    have offset : (500 + index).toNat = 500 + index.toNat := by rw [UInt32.toNat_add]; simp; omega
    have inc : (index + 1).toNat = index.toNat + 1 := by rw [UInt32.toNat_add]; simp; omega
    have value : (160 + index).toUInt8 = UInt8.ofNat (160 + index.toNat) := by
      apply UInt8.toNat_inj.mp
      rw [UInt32.toNat_toUInt8, UInt32.toNat_add]; simp
    rw [load_at _ _ (by rw [offset]; unfold arena; omega), offset, value]
    split
    · rename_i same
      rw [matchesDemo_iff, inc]
      constructor
      · intro later pos low high
        by_cases here : pos = index.toNat
        · exact here.symm ▸ same
        · exact later pos (by omega) high
      · exact fun all pos low high => all pos (by omega) high
    · rename_i different
      exact ⟨fun impossible => by contradiction, fun all => (different (all _ (Nat.le_refl _) small)).elim⟩
  · rename_i done
    rw [UInt32.lt_iff_toNat_lt] at done
    exact ⟨fun _ pos low high => by simp at done; omega, fun _ => rfl⟩
termination_by (36 : UInt32).toNat - index.toNat
decreasing_by apply put_dec; assumption

theorem demo_exact (s : Buf) : matchesDemo s 0 = true ↔ bytesAt s 500 36 = demoMessage := by
  simp [matchesDemo_iff, bytesAt, demoMessage, List.map_inj_left]

theorem demo_ticket (s : Buf) (length pressed charged : UInt32) :
    (demoTicket s length pressed charged).toNat =
      if length.toNat = 36 ∧ pressed.toNat = 1 ∧ charged.toNat < 340000 ∧
          bytesAt s 500 36 = demoMessage then charged.toNat + 1 else 0 := by
  simp only [demoTicket, demo_exact, UInt32.lt_iff_toNat_lt, ← UInt32.toNat_inj,
    UInt32.reduceToNat]
  split
  · rename_i ok
    simp only [ok.1, ok.2.1, ok.2.2, true_and]
    split <;> simp [UInt32.toNat_add] <;> omega
  · rename_i bad
    split
    · rename_i hit
      exact (bad ⟨hit.1, hit.2.1, hit.2.2.1⟩).elim
    · rfl

theorem demo_call (s : Buf) (length pressed charged : UInt32)
    (ticket : demoTicket s length pressed charged ≠ 0) :
    length = 36 ∧ pressed = 1 ∧ bytesAt s 500 36 = demoMessage ∧
    run ⟨charged.toNat, .idle⟩ [.host (bytesAt s 500 36), .confirm demoMessage, .execute] =
      (⟨charged.toNat + 1, .idle⟩, [⟨(demoTicket s length pressed charged).toNat, demoMessage⟩]) := by
  have nonzero : (demoTicket s length pressed charged).toNat ≠ 0 :=
    fun eq => ticket (UInt32.toNat_inj.mp eq)
  rw [demo_ticket] at nonzero ⊢
  split at nonzero
  · rename_i valid
    rw [ite_eq_left valid]
    obtain ⟨size, button, budget, message⟩ := valid
    refine ⟨UInt32.toNat_inj.mp size, UInt32.toNat_inj.mp button, message, ?_⟩
    have len : demoMessage.length = 36 := by simp [demoMessage]
    simp [message, run, advance, parseRequest, MSG_LEN, len, Profile.limit, budget]
  · contradiction

end Spec.Fast
