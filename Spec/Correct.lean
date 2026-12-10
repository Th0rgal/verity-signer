/-
  Spec.Correct: functional correctness of the ported signer. Every signature that `sign` returns
  under a key of `keygen` verifies under its public key.
-/

import Spec.Correct.Fors
import Spec.Correct.Layers

namespace LeanKey.Spec.Correct

open LeanKey LeanKey.Spec

/-- What the randomizer returns: an encoded randomizer, its digest, and an admitted leaf. -/
theorem randomizer_digest {sk : SecretKey} {m : Bytes} :
    ∀ (attempts r : Nat) {R : Bytes} {index : Nat} {indices : List Nat},
      randomizer sk m attempts r = some (R, index, indices) →
      digest R sk.P sk.root m = (index, indices)
  | 0, _, _, _, _, h => by simp [randomizer] at h
  | attempts + 1, r, R, index, indices, h => by
      unfold randomizer at h
      rcases hD : digest (be N r) sk.P sk.root m with ⟨i, is⟩
      rw [hD] at h
      by_cases hc : (position i 2).2 < 2 ^ sk.b
      · simp only [hc, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h
        rcases h with ⟨rfl, rfl, rfl⟩
        exact hD
      · simp only [hc, ↓reduceIte] at h
        exact randomizer_digest attempts ((r + 1) % 2 ^ (8 * N)) h

/-- Correctness for any well-formed key whose root is the fold of its surrogates. -/
theorem verify_sign_of {sk : SecretKey} (hw : KeyWellFormed sk) (hr : RootOf sk)
    (hb : sk.b ≤ 18) (hP : sk.P.length = N) (hroot : sk.root.length = N) (m sig : Bytes)
    (h : sign sk m = some sig) : verify (sk.P ++ sk.root) m sig = true := by
  have hsig := sign_length hw hb h
  unfold sign at h
  by_cases hm : m.length ≠ MSG_LEN
  · simp [hm] at h
  · simp only [hm, ↓reduceIte] at h
    generalize toNat ((keccak256 (sk.prf ++ sk.P ++ FRAME ++ m)).take N) = r at h
    cases hran : randomizer sk m ATTEMPTS r with
    | none => simp [hran] at h
    | some p =>
      rcases p with ⟨R, index, indices⟩
      obtain ⟨hR, hkept, hK, hA⟩ := randomizer_ok _ _ hran
      have hD := randomizer_digest _ _ hran
      rw [hran] at h
      dsimp only at h
      rcases hp : position index 0 with ⟨tree, leaf⟩
      rw [hp] at h
      dsimp only at h
      have hfc := fors_correct sk.P sk.S tree leaf indices hA
      rcases hF : forsSign sk.P sk.S tree leaf indices with ⟨M, fors⟩
      rw [hF] at h hfc
      dsimp only at h hfc
      cases h0 : signLayer sk index 0 M with
      | none => simp [h0] at h
      | some p0 =>
        rcases p0 with ⟨sig0, M0⟩
        rw [h0] at h
        dsimp only at h
        cases h1 : signLayer sk index 1 M0 with
        | none => simp [h1] at h
        | some p1 =>
          rcases p1 with ⟨sig1, M1⟩
          rw [h1] at h
          dsimp only at h
          cases h2 : signLayer sk index 2 M1 with
          | none => simp [h2] at h
          | some p2 =>
            rcases p2 with ⟨sig2, M2⟩
            rw [h2] at h
            dsimp only at h
            simp only [Option.some.injEq] at h
            subst h
            have hfors : fors.length = K * (A + 1) * N := by
              have hf := forsSign_sig_length sk.P sk.S tree leaf indices hA
              rw [hF, hK] at hf
              dsimp only at hf
              rw [Nat.mul_assoc, Nat.add_comm A 1]
              exact hf
            have hs0 : sig0.length = 4 + V * N + 5 * N :=
              signLayer_lower_length (by decide : 0 < 2) h0
            have hs1 : sig1.length = 4 + V * N + 5 * N :=
              signLayer_lower_length (by decide : 1 < 2) h1
            have hindex : index < 2 ^ 28 := by
              have := digest_index_lt R sk.P sk.root m
              rw [hD] at this
              exact this
            have v0 := layer_lower (by decide : 0 < 2) h0
            have v1 := layer_lower (by decide : 1 < 2) h1
            have v2 := layer_top hw hr hindex hkept h2
            have hpk : (sk.P ++ sk.root).length = 2 * N := by
              rw [List.length_append, hP, hroot]
              omega
            have hm' : m.length = MSG_LEN := Decidable.of_not_not hm
            unfold verify
            rw [ite_eq_right_iff.mpr]
            · simp only [List.take_left' hP, List.drop_left' hP, List.append_assoc,
                List.take_left' hR, List.drop_left' hR, hD]
              rw [hp]
              dsimp only
              rw [List.take_left' hfors, ← List.append_assoc R fors,
                List.drop_left' (by rw [List.length_append, hR, hfors]), List.take_left' hs0,
                hfc, v0, List.drop_left' hs0]
              dsimp only
              rw [List.take_left' hs1, v1, List.drop_left' hs1]
              dsimp only
              rw [v2]
              exact decide_eq_true rfl
            · intro hc
              rcases hc with hc | hc | hc
              · exact absurd hpk hc
              · exact absurd hm' hc
              · exact absurd hsig hc

/-- Functional correctness: a signature made with a key of `keygen` verifies under its public
key. -/
theorem verify_sign (S : Bytes) (b : Nat) (hb : b ≤ 18) (m sig : Bytes)
    (h : sign (keygen S b).2 m = some sig) : verify (keygen S b).1 m sig = true := by
  have hP : (keygen S b).2.P.length = N := by
    simp [keygen, List.length_take, shake256_length, N]
  exact verify_sign_of (keygen_wellFormed S b) (keygen_rootOf S b) hb hP (keygen_root_length S b)
    m sig h

end LeanKey.Spec.Correct
