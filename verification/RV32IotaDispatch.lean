import verification.RV32IotaLoad
import verification.RV32IotaCases
import verification.RV32IotaDefault
import verification.RV32IotaValue

set_option autoImplicit false

namespace LeanKey.Machine.IotaDispatch

open LeanNative LeanNative.RV32Leaf LeanNative.RV32Memory RoundsStack IotaValue

structure Code (fetch rom : Fetch) : Prop where
  runtime : Loaded fetch Wipe.boxPC Wipe.boxBytes
  header : IotaLoad.Code fetch
  switch : IotaSwitch.Code fetch
  table : IotaTable.Table rom
  cases : IotaCases.Code fetch
  fallback : IotaDefault.Code fetch

def Slots (top : UInt32) (round : Round) (data : RV32Memory.Bytes) :=
  RV32Word.load data (top + 0) = 0x80008008 ∧ RV32Word.load data (top + 4) = 0x8082 ∧
  RV32Word.load data (top + 8) = 0x80000001 ∧ RV32Word.load data (top + 12) = 0x600743ac ∧
  RV32Word.load data (top + 16) = round.val.toUInt32

def Ready (top : UInt32) (round : Round) (data : RV32Memory.Bytes) (live : Reg → UInt32) :=
  let word := fun offset => RV32Word.load data (top + offset)
  live 2 = top ∧ live 24 = Wipe.base ∧ live 19 = round.val.toUInt32 ∧
  live 10 = high round ∧ live 11 = low round ∧ live 9 = word 336 ∧ live 20 = word 348 ∧
  live 23 = word 332 ∧ live 21 = word 344 ∧ live 22 = word 340

theorem run {fetch rom : Fetch} (code : Code fetch rom) {allowed : Writable}
    (safe : IotaTable.Protected allowed) {regs : Frame.Regs} (stack : Stack allowed regs)
    (live : Reg → UInt32) (data : RV32Memory.Bytes) (round : Round) (top : live 2 = sp regs)
    (base : live 24 = Wipe.base) (slots : Slots (sp regs) round data) :
    ∃ steps final, mappedRun fetch rom allowed steps ⟨⟨0x60063f14, live⟩, data⟩ =
      some ⟨⟨0x600624ec, final⟩, data⟩ ∧ Ready (sp regs) round data final := by
  obtain ⟨at0, at4, at8, table, counter⟩ := slots
  have header := IotaLoad.run code.header code.runtime allowed live data (by rw [top]; exact stack.words 4)
  rw [top, counter] at header
  let mid := IotaLoad.registers live data
  have midTop : mid 2 = sp regs := top
  have current : mid 19 = round.val.toUInt32 := by
    change RV32Word.load data (live 2 + 16) = _
    rw [top, counter]
  by_cases small : round.val < 22
  · let index : Fin 22 := ⟨round.val, small⟩
    have bound : ∀ i : Fin 22, ¬ 21 < i.val.toUInt32 := by decide +kernel
    rw [ite_eq_right (bound index)] at header
    have access : IotaSwitch.Access allowed (mid 2) := by
      rw [midTop]
      exact ⟨stack.words 3, stack.words 87, stack.words 86, stack.words 85, stack.words 84, stack.words 83⟩
    have jump := IotaTable.indexed code.switch code.table safe mid data index current access
      (by rw [midTop]; exact table)
    let active := IotaSwitch.registers mid data (IotaTable.target index)
    have activeTop : active 2 = sp regs := top
    have select := IotaCases.run code.cases index active data rfl rfl (allowed := allowed)
      (by rw [activeTop]; exact stack.words 1) (by rw [activeTop]; exact at4)
    have jumped := (mapped_append (lift_mapped header rom) 12).trans jump
    refine ⟨_, _, (mapped_append jumped _).trans (lift_mapped select rom), top, base, current,
      rfl, rfl, ?_, ?_, ?_, ?_, ?_⟩
    all_goals rw [← midTop]; rfl
  · have last : ∀ i : Round, ¬ i.val < 22 →
        (i.val.toUInt32 = 22 ∨ i.val.toUInt32 = 23) ∧ 21 < i.val.toUInt32 ∧
        (if i.val.toUInt32 = 22 then 0 else 0x80000000) = high i ∧
        (if i.val.toUInt32 = 22 then 0x80000001 else 0x80008008) = low i := by decide +kernel
    obtain ⟨cases, test, hi, lo⟩ := last round small
    rw [ite_eq_left test] at header
    have access : IotaDefault.Access allowed (mid 2) (mid 19) := by
      rw [midTop]
      exact ⟨stack.words 2, fun _ => by simpa using stack.words 0, stack.words 84, stack.words 87,
        stack.words 86, stack.words 85, stack.words 83⟩
    have fallback := IotaDefault.run code.fallback allowed mid data (by rw [current]; exact cases) access
    obtain ⟨upper, lower, _⟩ := IotaDefault.outputs mid data (by rw [midTop]; exact at8)
      (by rw [midTop]; simpa using at0)
    rw [current, hi] at upper
    rw [current, lo] at lower
    refine ⟨_, _, (mapped_append (lift_mapped header rom) _).trans (lift_mapped fallback rom),
      top, base, current, upper, lower, ?_, ?_, ?_, ?_, ?_⟩
    all_goals rw [← midTop]; rfl

end LeanKey.Machine.IotaDispatch

#print axioms LeanKey.Machine.IotaDispatch.run
