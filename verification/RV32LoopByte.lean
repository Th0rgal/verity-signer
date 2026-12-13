import verification.RV32CopyBlock

set_option autoImplicit false

namespace LeanKey.Machine.LoopByte

open LeanNative LeanNative.RV32Leaf LeanNative.RV32Memory

structure Site where
  pc : UInt32
  dst : Reg
  disp : UInt32
  slot : Option UInt32
  call : Bool

def site : Fin 8 → Site
  | 0 => ⟨0x6006495c, 20, -7, none, true⟩
  | 1 => ⟨0x6006496c, 27, -6, none, true⟩
  | 2 => ⟨0x6006497c, 26, -5, none, true⟩
  | 3 => ⟨0x6006498c, 10, -4, some 96, true⟩
  | 4 => ⟨0x6006499e, 10, -3, some 92, true⟩
  | 5 => ⟨0x600649b0, 10, -2, some 88, true⟩
  | 6 => ⟨0x600649c2, 10, -1, some 84, true⟩
  | 7 => ⟨0x600649d4, 10, 0, some 80, false⟩

def afterSpill (i : Fin 8) := (site i).pc + 4 + (if (site i).slot.isSome then 2 else 0)

def next (i : Fin 8) := if (site i).call then afterSpill i + 12 else afterSpill i

def cost (i : Fin 8) : Nat :=
  1 + ((if (site i).slot.isSome then 1 else 0) + (if (site i).call then 8 else 0))

def Spill (fetch : Fetch) (pc : UInt32) : Option UInt32 → Prop
  | none => True
  | some slot => fetchInst fetch pc = none ∧ storeAt fetch pc = none ∧
      stackAt fetch pc = some ⟨true, 10, slot⟩

instance (fetch : Fetch) (pc : UInt32) (slot : Option UInt32) : Decidable (Spill fetch pc slot) :=
  match slot with
  | none => inferInstanceAs (Decidable True)
  | some _ => by unfold Spill; infer_instance

def Code (fetch : Fetch) (i : Fin 8) : Prop :=
  let s := site i
  fetchInst fetch s.pc = none ∧ storeAt fetch s.pc = none ∧ stackAt fetch s.pc = none ∧
  loadAt fetch s.pc = some ⟨19, s.dst, s.disp⟩ ∧
  Spill fetch (s.pc + 4) s.slot ∧
  (if s.call then CopyBlock.Call fetch (afterSpill i) else True)

instance (fetch : Fetch) (i : Fin 8) : Decidable (Code fetch i) := by
  unfold Code
  dsimp only
  infer_instance

def Layout (fetch : Fetch) := ∀ i, Code fetch i

instance (fetch : Fetch) : Decidable (Layout fetch) := by unfold Layout; infer_instance

def loaded (i : Fin 8) (regs : Reg → UInt32) (data : Bytes) (r : Reg) : UInt32 :=
  if r ≠ 0 ∧ r = (site i).dst then (data (regs 19 + (site i).disp)).toUInt32 else regs r

def registers (i : Fin 8) (regs : Reg → UInt32) (data : Bytes) :=
  if (site i).call then Wipe.called (loaded i regs data) (next i) else loaded i regs data

def saved (i : Fin 8) (regs : Reg → UInt32) (data : Bytes) :=
  match (site i).slot with
  | some slot => RV32Word.store data (regs 2 + slot) (loaded i regs data 10)
  | none => data

theorem run {fetch : Fetch} (layout : Layout fetch) (runtime : Loaded fetch Wipe.boxPC Wipe.boxBytes)
    (i : Fin 8) (regs : Reg → UInt32) (data : Bytes) (allowed : Writable)
    (readable : allowed (regs 19 + (site i).disp) = true)
    (spillOK : ∀ slot ∈ (site i).slot, wordAllowed allowed (regs 2 + slot) = true) :
    RV32Memory.run fetch allowed (cost i) ⟨⟨(site i).pc, regs⟩, data⟩ =
      some ⟨⟨next i, registers i regs data⟩, saved i regs data⟩ := by
  obtain ⟨nr, ns, nt, ld, spill, call⟩ := layout i
  let tail := if (site i).call then 8 else 0
  let mid : Machine := ⟨⟨afterSpill i, loaded i regs data⟩, saved i regs data⟩
  have finish : RV32Memory.run fetch allowed tail mid =
      some ⟨⟨next i, registers i regs data⟩, saved i regs data⟩ := by
    cases hc : (site i).call with
    | false => simp [tail, mid, next, registers, hc, RV32Memory.run]
    | true =>
      simp only [hc, ↓reduceIte] at call
      unfold CopyBlock.Call at call
      dsimp only at call
      simpa only [tail, mid, registers, next, hc, ↓reduceIte] using
        (lift_run (BoxCall.call runtime call (loaded i regs data)) allowed (saved i regs data))
  unfold cost
  rw [Nat.add_comm 1, load_next ⟨19, (site i).dst, (site i).disp⟩ nr ns nt ld (by exact readable)]
  change RV32Memory.run fetch allowed ((if (site i).slot.isSome then 1 else 0) + tail)
    ⟨⟨(site i).pc + 4, loaded i regs data⟩, data⟩ = _
  cases hs : (site i).slot with
  | none => simpa [mid, afterSpill, saved, hs] using finish
  | some slot =>
    rw [hs] at spill
    obtain ⟨snr, sns, st⟩ := spill
    have kept : ∀ j : Fin 8, (site j).dst ≠ 2 := by decide
    have sp : loaded i regs data 2 = regs 2 := by simp [loaded, Ne.symm (kept i)]
    change RV32Memory.run fetch allowed (1 + tail) _ = _
    rw [Nat.add_comm 1]
    refine (stack_next (state := ⟨⟨(site i).pc + 4, loaded i regs data⟩, data⟩)
      (allowed := allowed) (fuel := tail) ⟨true, 10, slot⟩ snr sns st (by
      change wordAllowed allowed (loaded i regs data 2 + slot) = true
      rw [sp]; exact spillOK slot (by simp [hs]))).trans ?_
    simpa [mid, afterSpill, saved, hs, stackExec, StackOp.address, State.read, sp] using finish

end LeanKey.Machine.LoopByte

#print axioms LeanKey.Machine.LoopByte.run
