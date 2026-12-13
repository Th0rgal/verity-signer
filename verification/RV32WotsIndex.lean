import verification.RV32BoxCall
import verification.RV32AddressEntry

set_option autoImplicit false

namespace LeanKey.Machine.WotsIndex

open LeanNative LeanNative.RV32Leaf LeanNative.RV32Memory LeanKey.Fast

def StoreCall (fetch : Fetch) (pc : UInt32) (src : Reg) (off lower : UInt32) : Prop :=
  fetchInst fetch pc = none ∧ storeAt fetch pc = some ⟨18, src, off⟩ ∧
  BoxCall.Code fetch (pc + 4) 0xffffc000 lower

def Code (fetch : Fetch) : Prop :=
  fetchInst fetch 0x6006614a = some (.li 10 0x1000) ∧
  fetchInst fetch 0x6006614c = some (.immediate 19 10 0xfffffcc2) ∧
  fetchInst fetch 0x60066150 = some (.li 10 18) ∧
  fetchInst fetch 0x60066152 = some (.alu .mul 9 20 10) ∧
  fetchInst fetch 0x60066156 = some (.immediate 10 0 Wipe.base) ∧
  fetchInst fetch 0x6006615a = some (.immediate 18 10 0) ∧
  StoreCall fetch 0x6006615e 0 732 0x2de ∧ StoreCall fetch 0x6006616e 0 733 0x2ce ∧
  StoreCall fetch 0x6006617e 0 734 0x2be ∧ StoreCall fetch 0x6006618e 20 735 0x2ae

instance (fetch : Fetch) : Decidable (Code fetch) := by unfold Code StoreCall; infer_instance

private theorem storeCall {fetch : Fetch} {pc off lower : UInt32} {src : Reg}
    (code : StoreCall fetch pc src off lower) (runtime : Loaded fetch Wipe.boxPC Wipe.boxBytes)
    (allowed : Writable) (live : Reg → UInt32) (data : RV32Memory.Bytes)
    (ok : allowed (live 18 + off) = true) :
    RV32Memory.run fetch allowed 9 ⟨⟨pc, live⟩, data⟩ =
      some ⟨⟨pc + 4 + 12, Wipe.called live (pc + 4 + 12)⟩,
        put data (live 18 + off) ((State.mk pc live).read src).toUInt8⟩ := by
  rw [store_next _ code.1 code.2.1 (by exact ok)]
  exact lift_run (BoxCall.call runtime code.2.2 live) allowed _

def registers (live : Reg → UInt32) (r : Reg) : UInt32 :=
  if r = 1 then 0x6006619e else if r = 9 then 18 * live 20 else if r = 10 then 1
  else if r = 11 then 0 else if r = 18 then Wipe.base else if r = 19 then 3266 else live r

def written (data : RV32Memory.Bytes) (index : UInt32) :=
  let data := put data (Wipe.base + 732) 0
  let data := put data (Wipe.base + 733) 0
  let data := put data (Wipe.base + 734) 0
  put data (Wipe.base + 735) index.toUInt8

theorem run {fetch : Fetch} (code : Code fetch) (runtime : Loaded fetch Wipe.boxPC Wipe.boxBytes)
    (allowed : Writable) (permits : Wipe.Permits allowed) (live : Reg → UInt32) (data : RV32Memory.Bytes) :
    RV32Memory.run fetch allowed 42 ⟨⟨0x6006614a, live⟩, data⟩ =
      some ⟨⟨0x6006619e, registers live⟩, written data (live 20)⟩ := by
  obtain ⟨upper, size, stride, mul, base, copy, s0, s1, s2, s3⟩ := code
  rw [reg_next _ upper, reg_next _ size, reg_next _ stride, reg_next _ mul, reg_next _ base, reg_next _ copy]
  simp [execute, State.read, State.write, Op.eval]
  rw [show 36 = 9 + 27 by decide, RV32Memory.run_append (storeCall s0 runtime allowed _ _
    (by exact permits (Wipe.base + 732) (by decide) (by decide))) 27]
  simp only [UInt32.reduceAdd]
  rw [show 27 = 9 + 18 by decide, RV32Memory.run_append (storeCall s1 runtime allowed _ _
    (by exact permits (Wipe.base + 733) (by decide) (by decide))) 18]
  simp only [UInt32.reduceAdd]
  rw [show 18 = 9 + 9 by decide, RV32Memory.run_append (storeCall s2 runtime allowed _ _
    (by exact permits (Wipe.base + 734) (by decide) (by decide))) 9]
  simp only [UInt32.reduceAdd]
  rw [storeCall s3 runtime allowed _ _ (by exact permits (Wipe.base + 735) (by decide) (by decide))]
  simp [Wipe.called, State.read, written]
  funext r
  by_cases h : r = 9
  · subst r; exact UInt32.mul_comm _ _
  repeat' first | split <;> rename_i eq | (subst r; rfl) | simp_all [registers, Wipe.called]

theorem represents {data : RV32Memory.Bytes} {buf : Buf} (rep : Frame.Represents data buf)
    (index : UInt32) (active : index < 36) :
    Frame.Represents (written data index) (put32 buf 732 index) := by
  have shift (n : UInt32) (bound : 36 ≤ 2 ^ (n.toNat % 32)) : index >>> n = 0 := by
    apply UInt32.toNat_inj.mp
    rw [UInt32.toNat_shiftRight, Nat.shiftRight_eq_div_pow]
    exact Nat.div_eq_of_lt (Nat.lt_of_lt_of_le active bound)
  unfold put32 written
  rw [shift 24 (by decide), shift 16 (by decide), shift 8 (by decide)]
  repeat' apply Frame.store_byte _ _ _ (by decide)
  exact rep

theorem above (data : RV32Memory.Bytes) (index addr : UInt32) (high : Wipe.limit ≤ addr) :
    written data index addr = data addr := by
  have ne (off : UInt32) (below : Wipe.base + off < Wipe.limit) : addr ≠ Wipe.base + off :=
    Ne.symm (UInt32.ne_of_lt (UInt32.lt_of_lt_of_le below high))
  simp only [written, RV32Memory.put, ite_eq_right (ne 735 (by decide)), ite_eq_right (ne 734 (by decide)),
    ite_eq_right (ne 733 (by decide)), ite_eq_right (ne 732 (by decide))]

theorem refines {fetch : Fetch} (code : Code fetch) (runtime : Loaded fetch Wipe.boxPC Wipe.boxBytes)
    (allowed : Writable) (permits : Wipe.Permits allowed) (live : Reg → UInt32)
    (data : RV32Memory.Bytes) (buf : Buf) (rep : Frame.Represents data buf) (active : live 20 < 36) :
    ∃ final, RV32Memory.run fetch allowed 42 ⟨⟨0x6006614a, live⟩, data⟩ = some final ∧
      final.cpu.pc = 0x6006619e ∧ final.cpu.regs 9 = 18 * live 20 ∧ final.cpu.regs 19 = 3266 ∧
      final.cpu.regs 18 = Wipe.base ∧ final.cpu.regs 2 = live 2 ∧ final.cpu.regs 20 = live 20 ∧
      Frame.Represents final.data (put32 buf 732 (live 20)) ∧
      ∀ addr, Wipe.limit ≤ addr → final.data addr = data addr :=
  ⟨_, run code runtime allowed permits live data, rfl, rfl, rfl, rfl, rfl, rfl,
    represents rep _ active, above data _⟩

end LeanKey.Machine.WotsIndex

#print axioms LeanKey.Machine.WotsIndex.run
#print axioms LeanKey.Machine.WotsIndex.represents
#print axioms LeanKey.Machine.WotsIndex.above

#print axioms LeanKey.Machine.WotsIndex.refines
