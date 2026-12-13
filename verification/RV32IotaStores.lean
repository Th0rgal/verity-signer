import verification.RV32IotaStoreCode
import verification.RV32IotaValue

set_option autoImplicit false

namespace LeanKey.Machine.IotaStores

open LeanNative LeanNative.RV32Leaf LeanNative.RV32Memory

def registers (live : Reg → UInt32) (r : Reg) : UInt32 :=
  if r = 10 then 24 else if r = 8 then 1 else if r = 19 then live 19 + 1
  else if r = 9 then (live 9 ^^^ live 11) >>> 24 else if r = 18 then live 10 ^^^ live 20
  else Wipe.called live 0x6006257c r

theorem preserved (live : Reg → UInt32) :
    registers live 2 = live 2 ∧ registers live 24 = live 24 ∧
    registers live 8 = 1 ∧ registers live 19 = live 19 + 1 := ⟨rfl, rfl, rfl, rfl⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
theorem run {fetch : Fetch} (code : Code fetch) (runtime : Loaded fetch Wipe.boxPC Wipe.boxBytes)
    {allowed : Writable} (permits : Wipe.Permits allowed) (live : Reg → UInt32)
    (data : RV32Memory.Bytes) (base : live 24 = Wipe.base) :
    RV32Memory.run fetch allowed 82 ⟨⟨0x600624ec, live⟩, data⟩ = some
      ⟨⟨if live 19 + 1 = 24 then 0x6006258a else 0x6006258e, registers live⟩,
        IotaValue.saved data (live 9) (live 20) (live 23) (live 21) (live 22) (live 11) (live 10)⟩ := by
  obtain ⟨xorHi, xorLo, call0, lui, byte0, low8, call1, byte1, call2, byte2, high24, low24,
    call3, byte3, call4, byte4, call5, byte5, call6, byte6, call7, byte7, inc, one, limit, branch⟩ := code
  rw [reg_next _ xorHi]
  rw [reg_next _ xorLo]
  change RV32Memory.run fetch allowed (8 + 72) ⟨⟨0x600624f2, _⟩, _⟩ = _
  rw [RV32Memory.run_append (lift_run (BoxCall.call runtime call0 _) allowed _) 72]
  rw [reg_next _ lui]
  rw [store_next ⟨10, 9, 0⟩ byte0.1 byte0.2 (by
    simpa [Store.address, execute, State.read, State.write] using
      permits Wipe.base (by decide) (by decide))]
  rw [reg_next _ low8]
  change RV32Memory.run fetch allowed (8 + 61) ⟨⟨0x6006250a, _⟩, _⟩ = _
  rw [RV32Memory.run_append (lift_run (BoxCall.call runtime call1 _) allowed _) 61]
  rw [store_next _ byte1.1 byte1.2 (by
    change allowed (live 24 + 1) = true
    rw [base]; exact permits _ (by decide) (by decide))]
  change RV32Memory.run fetch allowed (8 + 52) ⟨⟨0x6006251a, _⟩, _⟩ = _
  rw [RV32Memory.run_append (lift_run (BoxCall.call runtime call2 _) allowed _) 52]
  rw [store_next _ byte2.1 byte2.2 (by
    change allowed (live 24 + 2) = true
    rw [base]; exact permits _ (by decide) (by decide))]
  rw [reg_next _ high24]
  rw [reg_next _ low24]
  change RV32Memory.run fetch allowed (8 + 41) ⟨⟨0x60062530, _⟩, _⟩ = _
  rw [RV32Memory.run_append (lift_run (BoxCall.call runtime call3 _) allowed _) 41]
  rw [store_next _ byte3.1 byte3.2 (by
    change allowed (live 24 + 3) = true
    rw [base]; exact permits _ (by decide) (by decide))]
  change RV32Memory.run fetch allowed (8 + 32) ⟨⟨0x60062540, _⟩, _⟩ = _
  rw [RV32Memory.run_append (lift_run (BoxCall.call runtime call4 _) allowed _) 32]
  rw [store_next _ byte4.1 byte4.2 (by
    change allowed (live 24 + 4) = true
    rw [base]; exact permits _ (by decide) (by decide))]
  change RV32Memory.run fetch allowed (8 + 23) ⟨⟨0x60062550, _⟩, _⟩ = _
  rw [RV32Memory.run_append (lift_run (BoxCall.call runtime call5 _) allowed _) 23]
  rw [store_next _ byte5.1 byte5.2 (by
    change allowed (live 24 + 5) = true
    rw [base]; exact permits _ (by decide) (by decide))]
  change RV32Memory.run fetch allowed (8 + 14) ⟨⟨0x60062560, _⟩, _⟩ = _
  rw [RV32Memory.run_append (lift_run (BoxCall.call runtime call6 _) allowed _) 14]
  rw [store_next _ byte6.1 byte6.2 (by
    change allowed (live 24 + 6) = true
    rw [base]; exact permits _ (by decide) (by decide))]
  change RV32Memory.run fetch allowed (8 + 5) ⟨⟨0x60062570, _⟩, _⟩ = _
  rw [RV32Memory.run_append (lift_run (BoxCall.call runtime call7 _) allowed _) 5]
  rw [store_next _ byte7.1 byte7.2 (by
    change allowed (live 24 + 7) = true
    rw [base]; exact permits _ (by decide) (by decide))]
  rw [reg_next _ inc]
  rw [reg_next _ one]
  rw [reg_next _ limit]
  rw [reg_next _ branch]
  simp [RV32Memory.run, execute, write, Store.address, Op.eval, State.read, State.write,
    Wipe.called, IotaValue.saved, base]
  constructor
  · by_cases done : live 19 + 1 = 24 <;> simp [done]
  · funext r
    by_cases r0 : r = 0
    · subst r; rfl
    by_cases r1 : r = 1
    · subst r; rfl
    by_cases r8 : r = 8
    · subst r; rfl
    by_cases r9 : r = 9
    · subst r; rfl
    by_cases r10 : r = 10
    · subst r; rfl
    by_cases r11 : r = 11
    · subst r; rfl
    by_cases r18 : r = 18
    · subst r; rfl
    by_cases r19 : r = 19
    · subst r; rfl
    simp [registers, Wipe.called, *]

end LeanKey.Machine.IotaStores

#print axioms LeanKey.Machine.IotaStores.run
#print axioms LeanKey.Machine.IotaStores.preserved
