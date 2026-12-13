import verification.RV32WotsGuard

set_option autoImplicit false

namespace LeanKey.Machine.WotsGuardStep

open LeanNative LeanNative.RV32Leaf LeanNative.RV32Memory WotsGuard

def saved (idx : Fin 12) (live : Reg → UInt32) (data : Bytes) : Bytes :=
  RV32Word.store (put data (live 18 + (741 + idx.val.toUInt32)) (live (byteReg idx.val)).toUInt8)
    (live 2 + spill idx.val) 0

private theorem sites : ∀ idx : Fin 12, let n := idx.val
    let src := byteReg n
    let dst := byteReg (n + 1)
    ((src = 9 ∧ dst = 8) ∨ (src = 8 ∧ dst = 9) ∨ (src = 9 ∧ dst = 20) ∨ (src = 20 ∧ dst = 8)) ∧
    tail n - 20 + 28 = tail n + 8 ∧ tail n - 20 + 42 = pc (n + 1) ∧
    (8 + ((if n.toUInt32 - 6 = 0 then 2 else 3) + 3)) + 8 = (if n = 6 then 21 else 22 : Nat) := by
  decide +kernel

theorem run {fetch : Fetch} {idx : Fin 12} (code : WotsGuard.Code fetch idx)
    (runtime : Loaded fetch Wipe.boxPC Wipe.boxBytes) (allowed : Writable)
    (live : Reg → UInt32) (data : Bytes)
    (guard : (live 22 + (idx.val.toUInt32 - 6)) >>> 16 = 0)
    (read : allowed (live 26 + (idx.val.toUInt32 - 6)) = true)
    (write : allowed (live 18 + (741 + idx.val.toUInt32)) = true)
    (stack : wordAllowed allowed (live 2 + spill idx.val) = true) :
    ∃ last, RV32Memory.run fetch allowed (if idx.val = 6 then 21 else 22)
        ⟨⟨pc idx.val, live⟩, data⟩ = some ⟨⟨pc (idx.val + 1), last⟩, saved idx live data⟩ ∧
      last (byteReg (idx.val + 1)) = ((saved idx live data) (live 26 + (idx.val.toUInt32 - 6))).toUInt32 ∧
      last 2 = live 2 ∧ last 18 = live 18 ∧ last 19 = live 19 ∧ last 22 = live 22 ∧
      last 24 = live 24 ∧ last 25 = live 25 ∧ last 26 = live 26 := by
  obtain ⟨pair, start, finish, fuel⟩ := sites idx
  have ran := WotsGuard.run code.1 runtime allowed live data pair guard write stack
  let dst := byteReg (idx.val + 1)
  let mid := result live (pc idx.val + 12) dst
  have choices : dst = 8 ∨ dst = 9 ∨ dst = 20 := by
    rcases pair with h | h | h | h <;> simp [dst, h.2]
  have nz : dst ≠ 0 := by rcases choices with h | h | h <;> rw [h] <;> decide
  have ptr : mid 26 = live 26 := by rcases choices with h | h | h <;> simp [mid, h, result, Wipe.called]
  have suffix := WotsGuard.read code.2 runtime allowed mid (saved idx live data) nz rfl (by rw [ptr]; exact read)
  rw [start, finish, ptr] at suffix
  refine ⟨_, fuel ▸ (RV32Memory.run_append ran 8).trans suffix, ?_, ?_⟩
  · simp [loaded]
  · have eq : byteReg (idx.val + 1) = dst := rfl
    rcases choices with h | h | h <;>
      simp [loaded, mid, result, Wipe.called, eq.trans h, h]

end LeanKey.Machine.WotsGuardStep

#print axioms LeanKey.Machine.WotsGuardStep.run
