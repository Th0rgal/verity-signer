import verification.RV32ChiHeadStoreCode
import verification.RV32RoundsStack

set_option autoImplicit false

namespace LeanKey.Machine.ChiHeadStores

open LeanNative LeanNative.RV32Leaf LeanNative.RV32Memory RoundsStack

def saved (data : RV32Memory.Bytes) (top low high : UInt32) : RV32Memory.Bytes :=
  let data := put data Wipe.base low.toUInt8
  let data := put data (Wipe.base + 1) (low >>> 8).toUInt8
  let data := RV32Word.store data (top + 332) ((high <<< 16) ||| (low >>> 16))
  let data := put data (Wipe.base + 2) (low >>> 16).toUInt8
  let data := RV32Word.store data (top + 336) low
  let data := put data (Wipe.base + 3) (low >>> 24).toUInt8
  let data := RV32Word.store data (top + 348) high
  let data := put data (Wipe.base + 4) high.toUInt8
  let data := RV32Word.store data (top + 344) (high >>> 8)
  let data := put data (Wipe.base + 5) (high >>> 8).toUInt8
  let data := RV32Word.store data (top + 340) (high >>> 16)
  let data := put data (Wipe.base + 6) (high >>> 16).toUInt8
  put data (Wipe.base + 7) (high >>> 24).toUInt8

def registers (live : Reg → UInt32) (r : Reg) : UInt32 :=
  if r = 13 then 2 else if r = 23 then 28 else if r = 12 then 3 else if r = 9 then 1
  else if r = 18 then live 9 >>> 24 else if r = 21 then live 9 >>> 16
  else if r = 20 then live 9 >>> 8 else Wipe.called live 0x60063bf0 r

theorem preserved (live : Reg → UInt32) :
    registers live 2 = live 2 ∧ registers live 24 = live 24 ∧ registers live 19 = live 19 :=
  ⟨rfl, rfl, rfl⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
theorem run {fetch : Fetch} (code : Code fetch) (runtime : Loaded fetch Wipe.boxPC Wipe.boxBytes)
    {allowed : Writable} (permits : Wipe.Permits allowed) {regs : Frame.Regs} (stack : Stack allowed regs)
    (live : Reg → UInt32) (data : RV32Memory.Bytes) (top : live 2 = sp regs) (base : live 24 = Wipe.base) :
    RV32Memory.run fetch allowed 90 ⟨⟨0x60063b3e, live⟩, data⟩ =
      some ⟨⟨0x60063bfc, registers live⟩, saved data (live 2) (live 8) (live 9)⟩ := by
  obtain ⟨box0, lui, byte0, box1, high8, low8, byte1, box2, low16, shiftHigh, mix, saveMix, high16,
    byte2, box3, high24, saveLow, low24, byte3, box4, saveHigh, byte4, box5, saveHigh8,
    byte5, box6, saveHigh16, byte6, box7, byte7, one, three, offset,
    two⟩ := code
  change RV32Memory.run fetch allowed (8 + 82) ⟨⟨0x60063b3e, _⟩, _⟩ = _
  rw [RV32Memory.run_append (lift_run (BoxCall.call runtime box0 _) allowed _) 82]
  rw [reg_next _ lui]
  change RV32Memory.run fetch allowed 81 ⟨execute ⟨0x60063b4a, Wipe.called live 0x60063b4a⟩
    (.immediate 10 0 Wipe.base), data⟩ = _
  rw [store_next (allowed := allowed) (state := ⟨execute ⟨0x60063b4a, Wipe.called live 0x60063b4a⟩
      (.immediate 10 0 Wipe.base), data⟩) ⟨10, 8, 0⟩ byte0.1 byte0.2 (by
    simpa [Store.address, execute, State.read, State.write] using
      permits Wipe.base (by decide) (by decide))]
  change RV32Memory.run fetch allowed (8 + 72) ⟨⟨0x60063b52, _⟩, _⟩ = _
  rw [RV32Memory.run_append (lift_run (BoxCall.call runtime box1 _) allowed _) 72]
  rw [reg_next _ high8]
  rw [reg_next _ low8]
  rw [store_next _ byte1.1 byte1.2 (by
    change allowed (live 24 + 1) = true
    rw [base]; exact permits _ (by decide) (by decide))]
  change RV32Memory.run fetch allowed (8 + 61) ⟨⟨0x60063b6a, _⟩, _⟩ = _
  rw [RV32Memory.run_append (lift_run (BoxCall.call runtime box2 _) allowed _) 61]
  rw [reg_next _ low16]
  rw [reg_next _ shiftHigh]
  rw [reg_next _ mix]
  rw [word_next _ saveMix.1 saveMix.2.1 saveMix.2.2.1 saveMix.2.2.2.1 saveMix.2.2.2.2 (by
    change wordAllowed allowed (live 2 + 332) = true
    rw [top]; exact stack.words 83)]
  rw [reg_next _ high16]
  rw [store_next _ byte2.1 byte2.2 (by
    change allowed (live 24 + 2) = true
    rw [base]; exact permits _ (by decide) (by decide))]
  change RV32Memory.run fetch allowed (8 + 47) ⟨⟨0x60063b8c, _⟩, _⟩ = _
  rw [RV32Memory.run_append (lift_run (BoxCall.call runtime box3 _) allowed _) 47]
  rw [reg_next _ high24]
  rw [word_next _ saveLow.1 saveLow.2.1 saveLow.2.2.1 saveLow.2.2.2.1 saveLow.2.2.2.2 (by
    change wordAllowed allowed (live 2 + 336) = true
    rw [top]; exact stack.words 84)]
  rw [reg_next _ low24]
  rw [store_next _ byte3.1 byte3.2 (by
    change allowed (live 24 + 3) = true
    rw [base]; exact permits _ (by decide) (by decide))]
  change RV32Memory.run fetch allowed (8 + 35) ⟨⟨0x60063ba8, _⟩, _⟩ = _
  rw [RV32Memory.run_append (lift_run (BoxCall.call runtime box4 _) allowed _) 35]
  rw [word_next _ saveHigh.1 saveHigh.2.1 saveHigh.2.2.1 saveHigh.2.2.2.1 saveHigh.2.2.2.2 (by
    change wordAllowed allowed (live 2 + 348) = true
    rw [top]; exact stack.words 87)]
  rw [store_next _ byte4.1 byte4.2 (by
    change allowed (live 24 + 4) = true
    rw [base]; exact permits _ (by decide) (by decide))]
  change RV32Memory.run fetch allowed (8 + 25) ⟨⟨0x60063bbc, _⟩, _⟩ = _
  rw [RV32Memory.run_append (lift_run (BoxCall.call runtime box5 _) allowed _) 25]
  rw [word_next _ saveHigh8.1 saveHigh8.2.1 saveHigh8.2.2.1 saveHigh8.2.2.2.1 saveHigh8.2.2.2.2 (by
    change wordAllowed allowed (live 2 + 344) = true
    rw [top]; exact stack.words 86)]
  rw [store_next _ byte5.1 byte5.2 (by
    change allowed (live 24 + 5) = true
    rw [base]; exact permits _ (by decide) (by decide))]
  change RV32Memory.run fetch allowed (8 + 15) ⟨⟨0x60063bd0, _⟩, _⟩ = _
  rw [RV32Memory.run_append (lift_run (BoxCall.call runtime box6 _) allowed _) 15]
  rw [word_next _ saveHigh16.1 saveHigh16.2.1 saveHigh16.2.2.1 saveHigh16.2.2.2.1 saveHigh16.2.2.2.2 (by
    change wordAllowed allowed (live 2 + 340) = true
    rw [top]; exact stack.words 85)]
  rw [store_next _ byte6.1 byte6.2 (by
    change allowed (live 24 + 6) = true
    rw [base]; exact permits _ (by decide) (by decide))]
  change RV32Memory.run fetch allowed (8 + 5) ⟨⟨0x60063be4, _⟩, _⟩ = _
  rw [RV32Memory.run_append (lift_run (BoxCall.call runtime box7 _) allowed _) 5]
  rw [store_next _ byte7.1 byte7.2 (by
    change allowed (live 24 + 7) = true
    rw [base]; exact permits _ (by decide) (by decide))]
  rw [reg_next _ one]
  rw [reg_next _ three]
  rw [reg_next _ offset]
  rw [reg_next _ two]
  simp [RV32Memory.run, execute, Op.eval, write, Store.address, wordExec, WordOp.address,
    State.read, State.write, Wipe.called, base, saved]
  funext r
  by_cases zero : r = 0
  · subst r; rfl
  by_cases r1 : r = 1
  · subst r; rfl
  by_cases r9 : r = 9
  · subst r; rfl
  by_cases r10 : r = 10
  · subst r; rfl
  by_cases r11 : r = 11
  · subst r; rfl
  by_cases r12 : r = 12
  · subst r; rfl
  by_cases r13 : r = 13
  · subst r; rfl
  by_cases r18 : r = 18
  · subst r; rfl
  by_cases r20 : r = 20
  · subst r; rfl
  by_cases r21 : r = 21
  · subst r; rfl
  by_cases r23 : r = 23
  · subst r; rfl
  simp [registers, Wipe.called, *]

end LeanKey.Machine.ChiHeadStores

#print axioms LeanKey.Machine.ChiHeadStores.run
#print axioms LeanKey.Machine.ChiHeadStores.preserved
