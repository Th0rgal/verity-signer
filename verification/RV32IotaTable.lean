import verification.RV32IotaSwitch

set_option autoImplicit false

namespace LeanKey.Machine.IotaTable

open LeanNative LeanNative.RV32Leaf LeanNative.RV32Memory IotaSwitch

def target (i : Fin 22) : UInt32 :=
  #[0x600624ec, 0x60064012, 0x60063fea, 0x60064006, 0x60063fc8, 0x6006404e,
    0x60063fa0, 0x60064070, 0x60063fe0, 0x60064066, 0x60063fbc, 0x60063fd4,
    0x60064040, 0x60063fb0, 0x60063ff8, 0x600624e4, 0x6006401a, 0x6006405a,
    0x600640a8, 0x60064026, 0x60063fa0, 0x60064032][i.val]

def Table (rom : Fetch) : Prop := ∀ i : Fin 22,
  readOnlyWord rom (fun _ => false) (address i.val.toUInt32) = some (target i)

instance (rom : Fetch) : Decidable (Table rom) := by unfold Table; infer_instance

def Protected (allowed : Writable) : Prop := ∀ i : Fin 22,
  wordAllowed (fun pos => !allowed pos) (address i.val.toUInt32) = true

instance (allowed : Writable) : Decidable (Protected allowed) := by unfold Protected; infer_instance

theorem read {rom : Fetch} {allowed : Writable} (table : Table rom) (safe : Protected allowed)
    (i : Fin 22) : readOnlyWord rom allowed (address i.val.toUInt32) = some (target i) := by
  have align : ∀ j : Fin 22, wordAllowed (fun _ => true) (address j.val.toUInt32) = true := by
    decide +kernel
  simpa [readOnlyWord, safe i, align i] using table i

theorem indexed {fetch rom : Fetch} {allowed : Writable} (code : IotaSwitch.Code fetch)
    (table : Table rom) (safe : Protected allowed) (regs : Reg → UInt32) (data : RV32Memory.Bytes)
    (i : Fin 22) (round : regs 19 = i.val.toUInt32) (access : Access allowed (regs 2))
    (base : RV32Word.load data (regs 2 + 12) = 0x600743ac) :
    mappedRun fetch rom allowed 12 ⟨⟨0x60063f7c, regs⟩, data⟩ =
      some ⟨⟨target i, registers regs data (target i)⟩, data⟩ := by
  have aligned : ∀ j : Fin 22, target j &&& 0xfffffffe = target j := by decide +kernel
  exact IotaSwitch.run code allowed regs data _ access base (round ▸ read table safe i) (aligned i)

end LeanKey.Machine.IotaTable

#print axioms LeanKey.Machine.IotaTable.read
#print axioms LeanKey.Machine.IotaTable.indexed
