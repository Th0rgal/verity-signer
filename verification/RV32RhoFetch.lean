import verification.RV32RhoByte

set_option autoImplicit false

namespace LeanKey.Machine.RhoFetch

open LeanNative LeanNative.RV32Leaf LeanNative.RV32Memory

def Code (fetch : Fetch) (pc : UInt32) (src dst : Reg) (off : UInt32)
    (slot : Option (UInt32 × Bool)) : Prop :=
  match slot with
  | none => fetchInst fetch pc = none ∧ storeAt fetch pc = none ∧ stackAt fetch pc = none ∧
      loadAt fetch pc = some ⟨src, dst, off⟩
  | some (offset, short) => dst = 10 ∧ RhoByte.Body fetch pc src off offset short

instance (fetch : Fetch) (pc : UInt32) (src dst : Reg) (off : UInt32)
    (slot : Option (UInt32 × Bool)) : Decidable (Code fetch pc src dst off slot) := by
  cases slot <;> unfold Code <;> infer_instance

def steps (slot : Option (UInt32 × Bool)) : Nat := if slot.isSome then 2 else 1

def width (slot : Option (UInt32 × Bool)) : UInt32 :=
  match slot with
  | none => 4
  | some (_, short) => if short then 6 else 8

def regs (live : Reg → UInt32) (dst : Reg) (value : UInt32) (r : Reg) : UInt32 :=
  if r ≠ 0 ∧ r = dst then value else live r

def saved (data : Bytes) (top value : UInt32) (slot : Option (UInt32 × Bool)) : Bytes :=
  match slot with
  | none => data
  | some (offset, _) => RV32Word.store data (top + offset) value

def Access (allowed : Writable) (top : UInt32) (slot : Option (UInt32 × Bool)) : Prop :=
  match slot with
  | none => True
  | some (offset, _) => wordAllowed allowed (top + offset) = true

theorem run {fetch : Fetch} {pc : UInt32} {src dst : Reg} {off : UInt32}
    {slot : Option (UInt32 × Bool)} (code : Code fetch pc src dst off slot)
    (allowed : Writable) (live : Reg → UInt32) (data : Bytes) (addr : UInt32)
    (address : (State.mk pc live).read src + off = addr) (readable : allowed addr = true)
    (access : Access allowed (live 2) slot) :
    RV32Memory.run fetch allowed (steps slot) ⟨⟨pc, live⟩, data⟩ =
      some ⟨⟨pc + width slot, regs live dst (data addr).toUInt32⟩,
        saved data (live 2) (data addr).toUInt32 slot⟩ := by
  cases slot with
  | none =>
    obtain ⟨nr, ns, nt, lb⟩ := code
    refine (load_next (state := ⟨⟨pc, live⟩, data⟩) (fuel := 0)
      ⟨src, dst, off⟩ nr ns nt lb (by change allowed (_ + off) = true; rwa [address])).trans ?_
    rw [← address]
    rfl
  | some pair =>
    obtain ⟨offset, short⟩ := pair
    obtain ⟨rfl, body⟩ := code
    have eqRegs : RhoByte.registers live (data addr).toUInt32 =
        regs live 10 (data addr).toUInt32 := by
      funext r
      by_cases h : r = 10 <;> simp [RhoByte.registers, regs, h]
    simpa [steps, width, saved, eqRegs] using RhoByte.body body allowed live data addr address readable access

end LeanKey.Machine.RhoFetch

#print axioms LeanKey.Machine.RhoFetch.run
