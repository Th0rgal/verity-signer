import verification.RV32LevelRange
import verification.RV32SpongeScope

set_option autoImplicit false

namespace LeanKey.Machine.ParentHash

open LeanNative LeanNative.RV32Leaf LeanNative.RV32Memory LeanKey.Fast

def Code (fetch : Fetch) :=
  fetchInst fetch 0x60069b6c = some (.alu .add 10 24 25) ∧
  fetchInst fetch 0x60069b70 = some (.branch true 10 19 (0x60069664 - 0x60069b70)) ∧
  fetchInst fetch 0x60069b74 = some (.li 10 1) ∧
  fetchInst fetch 0x60069b76 = some (.immediate 11 0 700) ∧
  fetchInst fetch 0x60069b7a = some (.immediate 12 0 76) ∧
  fetchInst fetch 0x60069b7e = some (.li 14 18) ∧
  fetchInst fetch 0x60069b80 = some (.compact .add 13 0 24) ∧
  fetchInst fetch 0x60069b82 = some (.compact .add 15 0 9) ∧
  fetchInst fetch 0x60069b84 = some (.auipc 1 0xffffb000) ∧
  fetchInst fetch 0x60069b88 = some (.jalr 1 1 0x252)

instance (fetch) : Decidable (Code fetch) := by unfold Code; infer_instance

def BackCode (fetch : Fetch) :=
  fetchInst fetch 0x60069b8c = some (.compact .add 8 0 10) ∧
  fetchInst fetch 0x60069b8e = some (.jump (0x60069676 - 0x60069b8e))

instance (fetch) : Decidable (BackCode fetch) := by unfold BackCode; infer_instance

def registers (live : Frame.Regs) (reg : Reg) :=
  if reg = 1 then 0x60069b8c else if reg = 10 then 1 else if reg = 11 then 700 else
  if reg = 12 then 76 else if reg = 13 then live 24 else if reg = 14 then 18 else
  if reg = 15 then live 9 else live reg

theorem call {fetch} (code : Code fetch) (live : Frame.Regs) (valid : live 19 ≤ live 24 + live 25) :
    RV32Leaf.run fetch 10 ⟨0x60069b6c, live⟩ = some ⟨0x60064dd6, registers live⟩ := by
  obtain ⟨add, guard, tag, src, len, count, dst, base, upper, jump⟩ := code
  rw [run_next add, run_next guard]
  simp [execute, State.read, State.write, Op.eval, UInt32.not_lt.mpr valid]
  rw [run_next tag, run_next src, run_next len, run_next count, run_next dst, run_next base,
    run_next upper, run_next jump]
  simp [RV32Leaf.run, execute, Op.eval, State.read, State.write]
  funext reg
  by_cases zero : reg = 0 <;> simp [registers, zero]
  by_cases link : reg = 1 <;> simp [link]
  by_cases arg : reg = 10 <;> simp [arg]
  repeat' first | split <;> rename_i eq | subst reg; rfl | simp_all

theorem back {fetch} (code : BackCode fetch) (live : Frame.Regs) :
    RV32Leaf.run fetch 2 ⟨0x60069b8c, live⟩ =
      some ⟨0x60069676, fun reg => if reg = 8 then live 10 else live reg⟩ := by
  rw [run_next code.1, run_next code.2]
  simp [RV32Leaf.run, execute, State.read, State.write, Op.eval]
  funext reg
  by_cases zero : reg = 0 <;> simp [zero]

def layoutRegs := Frame.sampleRegs 0x611fffa0
def inner := SqueezeSpace.window 0x611ffe70

theorem space : SqueezeEntry.Stack inner layoutRegs ∧ SpongeScope.Outside inner (SqueezeEntry.sp layoutRegs) :=
  SpongeScope.layout layoutRegs _ rfl (.inr (.inr (.inr rfl)))

theorem region : Wipe.Permits inner ∧ RhoTable.Protected inner ∧ IotaTable.Protected inner ∧
    ∀ addr, inner addr = true → Frame.sampleRam addr = true := by
  refine ⟨?_, by decide +kernel, by decide +kernel, ?_⟩
  · intro addr lo hi; exact decide_eq_true ⟨lo, UInt32.lt_trans hi (by decide)⟩
  · intro addr inside
    obtain ⟨lo, hi⟩ := of_decide_eq_true inside
    exact decide_eq_true ⟨lo, UInt32.lt_trans hi (by decide)⟩

def Short (fetch rom : Fetch) :=
  ∀ {dst : Region} {buf : Buf} {origin : Machine}, dst.len = 18 → FirstLane.Entry .parent layoutRegs dst buf origin →
    ∃ steps final, mappedRun fetch rom inner steps origin = some final ∧
      SqueezeLoop.Exit (SqueezeEntry.sp layoutRegs) (sponge 1 ShortAbsorb.Profile.parent.src dst buf) final

end LeanKey.Machine.ParentHash

#print axioms LeanKey.Machine.ParentHash.call
#print axioms LeanKey.Machine.ParentHash.back
#print axioms LeanKey.Machine.ParentHash.space
#print axioms LeanKey.Machine.ParentHash.region
