import verification.RV32ExtendPairsBlock

set_option autoImplicit false

namespace LeanKey.Machine.ExtendPairs

open LeanNative LeanNative.RV32Leaf LeanNative.RV32Memory LeanKey.Fast

def steps (i : Fin 8) := 648 + (if i.val = 0 then 1 else 0)

def stop (i : Fin 8) := pc i true 18

private theorem loop {fetch i right} (code : ∀ j, Code fetch i right j)
    (runtime : Loaded fetch Wipe.boxPC Wipe.boxBytes) {allowed : Writable} (permits : Wipe.Permits allowed)
    (left n : Nat) (count : n + left = 18) (live : Frame.Regs) (data : RV32Memory.Bytes)
    (buf : Buf) (rep : Frame.Represents data buf) (base : live 8 = Wipe.base)
    (anchor : Anchored i right n live) :
    ∃ last result, RV32Memory.run fetch allowed (18 * left + (if special i right n then 1 else 0))
      ⟨⟨pc i right n, live⟩, data⟩ = some ⟨⟨pc i right 18, last⟩, result⟩ ∧
      Kept live last ∧ last 18 = (if right then Wipe.base + 2047 else live 18) ∧
      Frame.Represents result (copyLoop buf (source i right) (dest right) 18 n.toUInt32) ∧
      ∀ addr, Wipe.limit ≤ addr → result addr = data addr := by
  induction left generalizing n live data buf with
  | zero =>
    have eq : n = 18 := by omega
    subst n
    rw [copyLoop, dite_eq_right (by decide)]
    refine ⟨live, data, ?_, fun _ _ _ _ _ _ => rfl, ?_, rep, fun _ _ => rfl⟩
    · simp [special, RV32Memory.run]
    · cases right
      · rfl
      · exact anchor rfl (by simp [special])
  | succ left ih =>
    let j : Fin 18 := ⟨n, by omega⟩
    obtain ⟨mid, mem, one, stable, ptr, represented, above⟩ :=
      step (code j) runtime permits live data buf rep base anchor
    have next : special i right (n + 1) = false := by simp [special]
    obtain ⟨last, result, tail, kept, p18, full, high⟩ := ih (n + 1) (by omega) mid mem _ represented
      ((stable 8 (by decide) (by decide) (by decide) (by decide) (by decide)).trans base)
      (by intro yes _; rw [yes] at ptr; exact ptr)
    rw [next] at tail
    refine ⟨last, result, ?_, fun r h1 h9 h10 h11 h18 =>
      (kept r h1 h9 h10 h11 h18).trans (stable r h1 h9 h10 h11 h18), ?_, ?_,
      fun a h => (high a h).trans (above a h)⟩
    · rw [show 18 * (left + 1) + (if special i right n then 1 else 0) =
          (18 + (if special i right n then 1 else 0)) + (18 * left + 0) by omega]
      exact (RV32Memory.run_append one _).trans tail
    · rw [p18, ptr]; cases right <;> rfl
    · have more : n.toUInt32 < 18 := (by decide : ∀ j : Fin 18, j.val.toUInt32 < 18) j
      rw [copyLoop, dite_eq_left more]
      rw [show (n + 1).toUInt32 = n.toUInt32 + 1 from UInt32.ofNat_add n 1] at full
      exact full

theorem run {fetch : Fetch} (i : Fin 8) (code : ∀ right j, Code fetch i right j)
    (runtime : Loaded fetch Wipe.boxPC Wipe.boxBytes) {allowed : Writable} (permits : Wipe.Permits allowed)
    (live : Frame.Regs) (data : RV32Memory.Bytes) (buf : Buf) (rep : Frame.Represents data buf)
    (base : live 8 = Wipe.base) (anchor : i.val ≠ 0 → live 18 = Wipe.base + 2047) :
    ∃ last result, RV32Memory.run fetch allowed (steps i) ⟨⟨start i, live⟩, data⟩ =
      some ⟨⟨stop i, last⟩, result⟩ ∧ Kept live last ∧ last 8 = Wipe.base ∧
      last 18 = Wipe.base + 2047 ∧ last 2 = live 2 ∧
      Frame.Represents result (copy (copy buf 610 740 18) (3900 + 18 * i.val.toUInt32) 758 18) ∧
      ∀ addr, Wipe.limit ≤ addr → result addr = data addr := by
  obtain ⟨mid, mem, first, stable, ptr, partialCopy, above⟩ := loop (code false) runtime permits 18 0 rfl
    live data buf rep base (by intro h; contradiction)
  have fits := (by decide +kernel : ∀ (i : Fin 8) (r : Bool), (source i r ≤ 65536 && dest r ≤ 65536 &&
    (18 : UInt32) ≤ 65536 - source i r && (18 : UInt32) ≤ 65536 - dest r) = true) i
  have copied : Frame.Represents mem (copy buf (source i false) (dest false) 18) := by
    rw [copy, ite_eq_left (fits false)]; exact partialCopy
  obtain ⟨last, result, second, kept, p18, full, high⟩ := loop (code true) runtime permits 18 0 rfl
    mid mem _ copied ((stable 8 (by decide) (by decide) (by decide) (by decide) (by decide)).trans base)
    (by intro _ h; exact ptr.trans (anchor (by simpa [special] using h)))
  have edge := (by decide +kernel : ∀ i : Fin 8, pc i false 0 = start i ∧ pc i false 18 = pc i true 0 ∧
    steps i = (18 * 18 + (if special i false 0 then 1 else 0)) +
      (18 * 18 + (if special i true 0 then 1 else 0))) i
  rw [edge.1, edge.2.1] at first
  have both : Kept live last := fun r h1 h9 h10 h11 h18 =>
    (kept r h1 h9 h10 h11 h18).trans (stable r h1 h9 h10 h11 h18)
  refine ⟨last, result, ?_, both, (both 8 (by decide) (by decide) (by decide) (by decide) (by decide)).trans base,
    p18, both 2 (by decide) (by decide) (by decide) (by decide) (by decide), ?_,
    fun a h => (high a h).trans (above a h)⟩
  · rw [edge.2.2]; exact (RV32Memory.run_append first _).trans second
  · change Frame.Represents result (copy (copy buf (source i false) (dest false) 18) (source i true) (dest true) 18)
    rw [copy, ite_eq_left (fits true)]; exact full

end LeanKey.Machine.ExtendPairs

#print axioms LeanKey.Machine.ExtendPairs.run
