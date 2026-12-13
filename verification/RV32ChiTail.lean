import verification.RV32ChiTailCode

set_option autoImplicit false

namespace LeanKey.Machine.ChiTail

open LeanNative LeanNative.RV32Leaf LeanNative.RV32Memory

def addr (ptr : UInt32) (i : Fin 8) := ptr + (i.val.toUInt32 - 207)

def Access (allowed : Writable) (regs : Reg → UInt32) : Prop :=
  (∀ i : Fin 8, allowed (addr (regs 19) i) = true) ∧
  wordAllowed allowed (regs 2 + 364) = true ∧ wordAllowed allowed (regs 2 + 368) = true

def Apart (regs : Reg → UInt32) : Prop :=
  ∀ slot : UInt32, slot = 364 ∨ slot = 368 → ∀ j : Fin 4, ∀ i : Fin 8,
    regs 2 + slot + j.val.toUInt32 ≠ addr (regs 19) i

def firstSeven (data : Bytes) (ptr low high : UInt32) : Bytes :=
  let data := put data (addr ptr 0) low.toUInt8
  let data := put data (addr ptr 1) (low >>> 8).toUInt8
  let data := put data (addr ptr 2) (low >>> 16).toUInt8
  let data := put data (addr ptr 3) (low >>> 24).toUInt8
  let data := put data (addr ptr 4) high.toUInt8
  let data := put data (addr ptr 5) (high >>> 8).toUInt8
  put data (addr ptr 6) (high >>> 16).toUInt8

def saved (regs : Reg → UInt32) (data : Bytes) : Bytes :=
  put (firstSeven data (regs 19) (regs 9) (regs 8)) (addr (regs 19) 7) (regs 8 >>> 24).toUInt8

private def beforeLoads (regs : Reg → UInt32) (r : Reg) : UInt32 :=
  if r = 9 then regs 22 else if r = 21 then regs 8 >>> 24
  else if r = 20 then regs 8 >>> 16 else if r = 18 then regs 8 >>> 8
  else Wipe.called regs 0x60063ef8 r

def registers (regs : Reg → UInt32) (data : Bytes) (r : Reg) : UInt32 :=
  if r = 10 then 52 else if r = 19 then regs 19 + 8
  else if r = 13 then RV32Word.load data (regs 2 + 364) + 1
  else if r = 23 then regs 23 + 1
  else if r = 12 then RV32Word.load data (regs 2 + 368) + 1
  else beforeLoads regs r

private theorem kept (regs : Reg → UInt32) (data : Bytes) (apart : Apart regs)
    (slot : UInt32) (which : slot = 364 ∨ slot = 368) :
    RV32Word.load (firstSeven data (regs 19) (regs 9) (regs 8)) (regs 2 + slot) =
      RV32Word.load data (regs 2 + slot) := by
  have byte (j : Fin 4) :
      firstSeven data (regs 19) (regs 9) (regs 8) (regs 2 + slot + j.val.toUInt32) =
        data (regs 2 + slot + j.val.toUInt32) := by
    simp only [firstSeven, put, ite_eq_right (apart slot which j 0), ite_eq_right (apart slot which j 1),
      ite_eq_right (apart slot which j 2), ite_eq_right (apart slot which j 3),
      ite_eq_right (apart slot which j 4), ite_eq_right (apart slot which j 5),
      ite_eq_right (apart slot which j 6)]
  apply RV32Word.load_congr
  · simpa only [show (0 : Fin 4).val.toUInt32 = 0 from rfl, UInt32.add_zero] using byte 0
  · exact byte 1
  · exact byte 2
  · exact byte 3

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private theorem prefixRun {fetch : Fetch} (code : Code fetch) (runtime : Loaded fetch Wipe.boxPC Wipe.boxBytes)
    (allowed : Writable) (regs : Reg → UInt32) (data : Bytes) (access : Access allowed regs) :
    RV32Memory.run fetch allowed 78 ⟨⟨0x60063e64, regs⟩, data⟩ =
      some ⟨⟨0x60063ef8, beforeLoads regs⟩, firstSeven data (regs 19) (regs 9) (regs 8)⟩ := by
  obtain ⟨call0, byte0, call1, high8, low8, byte1, call2, high16, low16, byte2, call3, high24,
    low24, byte3, move, call4, byte4, call5, byte5, call6, byte6, call7, _⟩ := code
  change RV32Memory.run fetch allowed (8 + 70) ⟨⟨0x60063e64, _⟩, _⟩ = _
  rw [RV32Memory.run_append (lift_run (BoxCall.call runtime call0 _) allowed _) 70]
  rw [store_next _ byte0.1 byte0.2 (by exact access.1 0)]
  change RV32Memory.run fetch allowed (8 + 61) ⟨⟨0x60063e74, _⟩, _⟩ = _
  rw [RV32Memory.run_append (lift_run (BoxCall.call runtime call1 _) allowed _) 61]
  rw [reg_next _ high8]
  rw [reg_next _ low8]
  rw [store_next _ byte1.1 byte1.2 (by exact access.1 1)]
  change RV32Memory.run fetch allowed (8 + 50) ⟨⟨0x60063e8c, _⟩, _⟩ = _
  rw [RV32Memory.run_append (lift_run (BoxCall.call runtime call2 _) allowed _) 50]
  rw [reg_next _ high16]
  rw [reg_next _ low16]
  rw [store_next _ byte2.1 byte2.2 (by exact access.1 2)]
  change RV32Memory.run fetch allowed (8 + 39) ⟨⟨0x60063ea4, _⟩, _⟩ = _
  rw [RV32Memory.run_append (lift_run (BoxCall.call runtime call3 _) allowed _) 39]
  rw [reg_next _ high24]
  rw [reg_next _ low24]
  rw [store_next _ byte3.1 byte3.2 (by exact access.1 3)]
  rw [reg_next _ move]
  change RV32Memory.run fetch allowed (8 + 27) ⟨⟨0x60063ebc, _⟩, _⟩ = _
  rw [RV32Memory.run_append (lift_run (BoxCall.call runtime call4 _) allowed _) 27]
  rw [store_next _ byte4.1 byte4.2 (by exact access.1 4)]
  change RV32Memory.run fetch allowed (8 + 18) ⟨⟨0x60063ecc, _⟩, _⟩ = _
  rw [RV32Memory.run_append (lift_run (BoxCall.call runtime call5 _) allowed _) 18]
  rw [store_next _ byte5.1 byte5.2 (by exact access.1 5)]
  change RV32Memory.run fetch allowed (8 + 9) ⟨⟨0x60063edc, _⟩, _⟩ = _
  rw [RV32Memory.run_append (lift_run (BoxCall.call runtime call6 _) allowed _) 9]
  rw [store_next _ byte6.1 byte6.2 (by exact access.1 6)]
  change RV32Memory.run fetch allowed (8 + 0) ⟨⟨0x60063eec, _⟩, _⟩ = _
  rw [RV32Memory.run_append (lift_run (BoxCall.call runtime call7 _) allowed _) 0]
  simp [RV32Memory.run, execute, Op.eval, write, Store.address, State.read, State.write, Wipe.called]
  refine ⟨?_, rfl⟩
  funext r
  by_cases r0 : r = 0
  · subst r; rfl
  by_cases r1 : r = 1
  · subst r; rfl
  by_cases r9 : r = 9
  · subst r; rfl
  by_cases r10 : r = 10
  · subst r; rfl
  by_cases r11 : r = 11
  · subst r; rfl
  by_cases r18 : r = 18
  · subst r; rfl
  by_cases r20 : r = 20
  · subst r; rfl
  by_cases r21 : r = 21
  · subst r; rfl
  simp [beforeLoads, Wipe.called, *]

set_option maxHeartbeats 1000000 in
theorem run {fetch : Fetch} (code : Code fetch) (runtime : Loaded fetch Wipe.boxPC Wipe.boxBytes)
    (allowed : Writable) (regs : Reg → UInt32) (data : Bytes)
    (access : Access allowed regs) (apart : Apart regs) :
    RV32Memory.run fetch allowed 87 ⟨⟨0x60063e64, regs⟩, data⟩ =
      some ⟨⟨if regs 23 + 1 = 52 then 0x60063f14 else 0x60063bfc, registers regs data⟩,
        saved regs data⟩ := by
  rw [show 87 = 78 + 9 by decide, RV32Memory.run_append (prefixRun code runtime allowed regs data access) 9]
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, load13, load12, byte7, inc12, inc23, inc13, inc19, limit, branch⟩ := code
  rw [word_next _ load13.1 load13.2.1 load13.2.2.1 load13.2.2.2.1 load13.2.2.2.2 (by exact access.2.1),
    word_next _ load12.1 load12.2.1 load12.2.2.1 load12.2.2.2.1 load12.2.2.2.2 (by exact access.2.2),
    store_next _ byte7.1 byte7.2 (by exact access.1 7), reg_next _ inc12, reg_next _ inc23,
    reg_next _ inc13, reg_next _ inc19, reg_next _ limit, reg_next _ branch]
  simp [RV32Memory.run, execute, wordExec, WordOp.address, State.read, State.write, write, Store.address,
    beforeLoads, Wipe.called, kept regs data apart 364 (.inl rfl), kept regs data apart 368 (.inr rfl)]
  refine ⟨⟨?_, ?_⟩, rfl⟩
  · by_cases exit : regs 23 + 1 = 52 <;> simp [exit] <;> decide
  · funext r
    by_cases zero : r = 0
    · subst r; rfl
    by_cases r10 : r = 10
    · subst r; rfl
    by_cases r19 : r = 19
    · subst r; rfl
    by_cases r13 : r = 13
    · subst r; rfl
    by_cases r23 : r = 23
    · subst r; rfl
    by_cases r12 : r = 12
    · subst r; rfl
    simp [registers, beforeLoads, Wipe.called, zero, r10, r19, r13, r23, r12]

end LeanKey.Machine.ChiTail

#print axioms LeanKey.Machine.ChiTail.run
