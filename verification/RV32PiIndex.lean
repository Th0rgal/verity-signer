import LeanNative.Semantics.RV32Memory
import LeanKey.Fast.Permute

set_option autoImplicit false

namespace LeanKey.Machine.PiIndex

open LeanNative LeanNative.RV32Leaf LeanNative.RV32Memory

def Code (fetch : Fetch) : Prop :=
  fetchInst fetch 0x60063660 = some (.alu .mulhu 10 18 19) ∧
  fetchInst fetch 0x60063664 = some (.cshift false 10 2) ∧
  fetchInst fetch 0x60063666 = some (.slli 11 10 3) ∧
  fetchInst fetch 0x6006366a = some (.compact .sub 11 11 10) ∧
  fetchInst fetch 0x6006366c = some (.alu .sub 12 26 11) ∧
  fetchInst fetch 0x60063670 = some (.alu .mulhu 12 12 19) ∧
  fetchInst fetch 0x60063674 = some (.srli 13 12 2) ∧
  fetchInst fetch 0x60063678 = some (.candi 12 0xfffffffc) ∧
  fetchInst fetch 0x6006367a = some (.compact .add 12 12 13) ∧
  fetchInst fetch 0x6006367c = some (.alu .sub 11 26 11) ∧
  fetchInst fetch 0x60063680 = some (.compact .sub 11 11 12) ∧
  fetchInst fetch 0x60063682 = some (.slli 24 11 2) ∧
  fetchInst fetch 0x60063686 = some (.compact .add 10 10 11) ∧
  fetchInst fetch 0x60063688 = some (.compact .add 24 24 10)

instance (fetch : Fetch) : Decidable (Code fetch) := by unfold Code; infer_instance

def registers (regs : Reg → UInt32) (r : Reg) : UInt32 :=
  let q : UInt32 := Op.mulhu.eval (regs 18) (regs 19) >>> 2
  let t : UInt32 := regs 26 - ((q <<< 3) - q)
  let h : UInt32 := Op.mulhu.eval t (regs 19)
  let multiple : UInt32 := (h &&& (0xfffffffc : UInt32)) + (h >>> 2)
  let rem : UInt32 := t - multiple
  if r = 24 then (rem <<< 2) + (q + rem)
  else if r = 10 then q + rem
  else if r = 11 then rem
  else if r = 12 then multiple
  else if r = 13 then h >>> 2
  else regs r

theorem sp (regs : Reg → UInt32) : registers regs 2 = regs 2 := rfl

theorem run {fetch : Fetch} (code : Code fetch) (allowed : Writable)
    (regs : Reg → UInt32) (data : RV32Memory.Bytes) :
    RV32Memory.run fetch allowed 14 ⟨⟨0x60063660, regs⟩, data⟩ =
      some ⟨⟨0x6006368a, registers regs⟩, data⟩ := by
  obtain ⟨a,b,c,d,e,f,g,h,i,j,k,l,m,n⟩ := code
  rw [reg_next _ a, reg_next _ b, reg_next _ c, reg_next _ d, reg_next _ e,
    reg_next _ f, reg_next _ g, reg_next _ h, reg_next _ i, reg_next _ j,
    reg_next _ k, reg_next _ l, reg_next _ m, reg_next _ n]
  simp [RV32Memory.run, execute, State.read, State.write, Op.eval]
  funext r
  by_cases zero : r = 0
  · subst r; rfl
  by_cases a : r = 24 <;> by_cases b : r = 10 <;> by_cases c : r = 11 <;>
    by_cases d : r = 12 <;> by_cases e : r = 13 <;> simp_all [registers, Op.eval] <;> rfl

theorem piDst (regs : Reg → UInt32) (bound : regs 18 < 25)
    (magic : regs 19 = 0xcccccccd) (twice : regs 26 = 2 * regs 18) :
    registers regs 24 = Fast.piDst (regs 18) := by
  have all25 : ∀ i : Fin 25,
      let lane := i.val.toUInt32
      let q : UInt32 := Op.mulhu.eval lane 0xcccccccd >>> 2
      let t : UInt32 := (2 : UInt32) * lane - ((q <<< 3) - q)
      let h : UInt32 := Op.mulhu.eval t 0xcccccccd
      let rem : UInt32 := t - ((h &&& (0xfffffffc : UInt32)) + (h >>> 2))
      (rem <<< 2) + (q + rem) = Fast.piDst lane := by decide +kernel
  simpa [registers, magic, twice] using all25 ⟨(regs 18).toNat, bound⟩

end LeanKey.Machine.PiIndex

#print axioms LeanKey.Machine.PiIndex.run
#print axioms LeanKey.Machine.PiIndex.piDst
#print axioms LeanKey.Machine.PiIndex.sp
