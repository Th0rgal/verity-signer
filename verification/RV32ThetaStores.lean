import verification.RV32CopyBlock

set_option autoImplicit false

namespace LeanKey.Machine.ThetaStores

open LeanNative LeanNative.RV32Leaf LeanNative.RV32Memory

def Pair (fetch : Fetch) (pc offset : UInt32) (src : Reg) : Prop :=
  CopyBlock.Call fetch pc ∧ fetchInst fetch (pc + 12) = none ∧
  storeAt fetch (pc + 12) = some ⟨24, src, offset⟩

instance (fetch : Fetch) (pc offset : UInt32) (src : Reg) : Decidable (Pair fetch pc offset src) := by
  unfold Pair
  infer_instance

def Code (fetch : Fetch) : Prop :=
  Pair fetch 0x60062dd8 200 9 ∧
  Pair fetch 0x60062de8 201 20 ∧
  Pair fetch 0x60062df8 202 22 ∧
  Pair fetch 0x60062e08 203 23 ∧
  Pair fetch 0x60062e18 204 8 ∧
  Pair fetch 0x60062e28 205 19 ∧
  Pair fetch 0x60062e38 206 21 ∧
  CopyBlock.Call fetch 0x60062e48 ∧ fetchInst fetch 0x60062e54 = some (.li 21 0) ∧
  fetchInst fetch 0x60062e56 = none ∧ storeAt fetch 0x60062e56 = some ⟨24, 18, 207⟩

instance (fetch : Fetch) : Decidable (Code fetch) := by unfold Code; infer_instance

def registers (regs : Reg → UInt32) (r : Reg) : UInt32 :=
  if r = 21 then 0 else Wipe.called regs 0x60062e54 r

def saved (regs : Reg → UInt32) (data : Bytes) : Bytes :=
  let data := put data (Wipe.base + 200) (regs 9).toUInt8
  let data := put data (Wipe.base + 201) (regs 20).toUInt8
  let data := put data (Wipe.base + 202) (regs 22).toUInt8
  let data := put data (Wipe.base + 203) (regs 23).toUInt8
  let data := put data (Wipe.base + 204) (regs 8).toUInt8
  let data := put data (Wipe.base + 205) (regs 19).toUInt8
  let data := put data (Wipe.base + 206) (regs 21).toUInt8
  put data (Wipe.base + 207) (regs 18).toUInt8

private theorem pair {fetch : Fetch} {pc offset : UInt32} {src : Reg}
    (code : Pair fetch pc offset src) (runtime : Loaded fetch Wipe.boxPC Wipe.boxBytes)
    (allowed : Writable) (regs : Reg → UInt32) (data : Bytes) (base : regs 24 = Wipe.base)
    (access : allowed (Wipe.base + offset) = true) (source : src ≠ 0 ∧ src ≠ 1 ∧ src ≠ 10 ∧ src ≠ 11) :
    RV32Memory.run fetch allowed 9 ⟨⟨pc, regs⟩, data⟩ = some
      ⟨⟨pc + 16, Wipe.called regs (pc + 12)⟩, put data (Wipe.base + offset) (regs src).toUInt8⟩ := by
  obtain ⟨call, nr, store⟩ := code
  obtain ⟨nz, link, a0, a1⟩ := source
  unfold CopyBlock.Call at call
  dsimp only at call
  refine (run_append (lift_run (BoxCall.call runtime call regs) allowed data) 1).trans ?_
  refine (store_next (state := ⟨⟨pc + 12, Wipe.called regs (pc + 12)⟩, data⟩)
    (fuel := 0) (allowed := allowed) ⟨24, src, offset⟩ nr store (by
      change allowed (regs 24 + offset) = true
      rwa [base])).trans ?_
  simp [RV32Memory.run, write, Store.address, State.read, Wipe.called, base, nz, link, a0, a1,
    UInt32.add_assoc]

private theorem called_twice (regs : Reg → UInt32) (a b : UInt32) :
    Wipe.called (Wipe.called regs a) b = Wipe.called regs b := by
  funext r
  by_cases a0 : r = 10 <;> by_cases a1 : r = 11 <;> by_cases link : r = 1 <;>
    simp [Wipe.called, a0, a1, link]

theorem run {fetch : Fetch} (code : Code fetch) (runtime : Loaded fetch Wipe.boxPC Wipe.boxBytes)
    (allowed : Writable) (permits : Wipe.Permits allowed) (regs : Reg → UInt32)
    (data : Bytes) (base : regs 24 = Wipe.base) :
    RV32Memory.run fetch allowed 73 ⟨⟨0x60062dd8, regs⟩, data⟩ =
      some ⟨⟨0x60062e5a, registers regs⟩, saved regs data⟩ := by
  obtain ⟨p0, p1, p2, p3, p4, p5, p6, call, clear, nr, store⟩ := code
  rw [show 73 = 9 + 64 by decide, run_append
    (pair p0 runtime allowed _ _ (by exact base) (permits _ (by decide) (by decide)) (by decide)) 64]
  simp only [UInt32.reduceAdd]
  rw [show 64 = 9 + 55 by decide, run_append
    (pair p1 runtime allowed (Wipe.called regs 0x60062de4) _ (by exact base) (permits _ (by decide) (by decide)) (by decide)) 55]
  simp only [UInt32.reduceAdd, called_twice]
  rw [show 55 = 9 + 46 by decide, run_append
    (pair p2 runtime allowed (Wipe.called regs 0x60062df4) _ (by exact base) (permits _ (by decide) (by decide)) (by decide)) 46]
  simp only [UInt32.reduceAdd, called_twice]
  rw [show 46 = 9 + 37 by decide, run_append
    (pair p3 runtime allowed (Wipe.called regs 0x60062e04) _ (by exact base) (permits _ (by decide) (by decide)) (by decide)) 37]
  simp only [UInt32.reduceAdd, called_twice]
  rw [show 37 = 9 + 28 by decide, run_append
    (pair p4 runtime allowed (Wipe.called regs 0x60062e14) _ (by exact base) (permits _ (by decide) (by decide)) (by decide)) 28]
  simp only [UInt32.reduceAdd, called_twice]
  rw [show 28 = 9 + 19 by decide, run_append
    (pair p5 runtime allowed (Wipe.called regs 0x60062e24) _ (by exact base) (permits _ (by decide) (by decide)) (by decide)) 19]
  simp only [UInt32.reduceAdd, called_twice]
  rw [show 19 = 9 + 10 by decide, run_append
    (pair p6 runtime allowed (Wipe.called regs 0x60062e34) _ (by exact base) (permits _ (by decide) (by decide)) (by decide)) 10]
  simp only [UInt32.reduceAdd, called_twice]
  rw [show 10 = 8 + 2 by decide, run_append (lift_run (BoxCall.call runtime call _) allowed _) 2,
    reg_next _ clear, store_next _ nr store (by
      change allowed (regs 24 + 207) = true
      rw [base]; exact permits _ (by decide) (by decide))]
  simp only [called_twice, UInt32.reduceAdd]
  simp [RV32Memory.run, write, Store.address, execute, State.read, State.write, Wipe.called,
    base, saved]
  funext r
  by_cases zeroed : r = 21
  · subst r; rfl
  · simp [registers, Wipe.called, zeroed]

end LeanKey.Machine.ThetaStores

#print axioms LeanKey.Machine.ThetaStores.run
