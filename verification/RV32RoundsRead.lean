import verification.RV32CopyBlock

set_option autoImplicit false

namespace LeanKey.Machine.RoundsRead

open LeanNative LeanNative.RV32Leaf LeanNative.RV32Memory

def Site (fetch : Fetch) (pc : UInt32) (dst : Reg) (off : UInt32) : Prop :=
  CopyBlock.Call fetch pc ∧ fetchInst fetch (pc + 12) = none ∧
  storeAt fetch (pc + 12) = none ∧ stackAt fetch (pc + 12) = none ∧
  loadAt fetch (pc + 12) = some ⟨24, dst, off⟩

instance (fetch : Fetch) (pc : UInt32) (dst : Reg) (off : UInt32) :
    Decidable (Site fetch pc dst off) := by unfold Site; infer_instance

def Code (fetch : Fetch) : Prop :=
  Site fetch 0x600625ac 19 1 ∧
  Site fetch 0x600625bc 20 2 ∧
  Site fetch 0x600625cc 22 3 ∧
  Site fetch 0x600625dc 21 4 ∧
  Site fetch 0x600625ec 8 5 ∧
  Site fetch 0x600625fc 9 6 ∧
  CopyBlock.Call fetch 0x6006260c

instance (fetch : Fetch) : Decidable (Code fetch) := by unfold Code; infer_instance

def readRegs (regs : Reg → UInt32) (data : RV32Memory.Bytes) (pc : UInt32)
    (dst : Reg) (off : UInt32) (r : Reg) : UInt32 :=
  if r ≠ 0 ∧ r = dst then (data (Wipe.base + off)).toUInt32 else Wipe.called regs (pc + 12) r

theorem one {fetch : Fetch} {pc off : UInt32} {dst : Reg} (site : Site fetch pc dst off)
    (runtime : Loaded fetch Wipe.boxPC Wipe.boxBytes) (allowed : Writable)
    (regs : Reg → UInt32) (data : RV32Memory.Bytes) (base : regs 24 = Wipe.base)
    (readable : allowed (Wipe.base + off) = true) :
    RV32Memory.run fetch allowed 9 ⟨⟨pc, regs⟩, data⟩ =
      some ⟨⟨pc + 16, readRegs regs data pc dst off⟩, data⟩ := by
  obtain ⟨call, nr, ns, nt, load⟩ := site
  change RV32Memory.run fetch allowed (8 + 1) _ = _
  rw [RV32Memory.run_append (lift_run (BoxCall.call runtime call regs) allowed data) 1,
    load_next (state := ⟨⟨pc + 12, Wipe.called regs (pc + 12)⟩, data⟩) (fuel := 0)
      ⟨24, dst, off⟩ nr ns nt load (by simpa [Load.address, State.read, Wipe.called, base] using readable)]
  simp [RV32Memory.run, readByte, Load.address, State.read, State.write, Wipe.called, base,
    UInt32.add_assoc]
  rfl

def registers (regs : Reg → UInt32) (data : RV32Memory.Bytes) (r : Reg) : UInt32 :=
  if r = 19 then (data (Wipe.base + 1)).toUInt32 else
  if r = 20 then (data (Wipe.base + 2)).toUInt32 else
  if r = 22 then (data (Wipe.base + 3)).toUInt32 else
  if r = 21 then (data (Wipe.base + 4)).toUInt32 else
  if r = 8 then (data (Wipe.base + 5)).toUInt32 else
  if r = 9 then (data (Wipe.base + 6)).toUInt32 else
  Wipe.called regs 0x60062618 r

theorem run {fetch : Fetch} (code : Code fetch) (runtime : Loaded fetch Wipe.boxPC Wipe.boxBytes)
    (allowed : Writable) (regs : Reg → UInt32) (data : RV32Memory.Bytes)
    (base : regs 24 = Wipe.base) (permits : Wipe.Permits allowed) :
    RV32Memory.run fetch allowed 62 ⟨⟨0x600625ac, regs⟩, data⟩ =
      some ⟨⟨0x60062618, registers regs data⟩, data⟩ := by
  obtain ⟨s1, s2, s3, s4, s5, s6, call⟩ := code
  change RV32Memory.run fetch allowed (9 + 53) ⟨⟨0x600625ac, _⟩, data⟩ = _
  rw [RV32Memory.run_append (one s1 runtime allowed _ data (by exact base)
    (permits _ (by decide) (by decide))) 53]
  change RV32Memory.run fetch allowed (9 + 44) ⟨⟨0x600625bc, _⟩, data⟩ = _
  rw [RV32Memory.run_append (one s2 runtime allowed _ data (by exact base)
    (permits _ (by decide) (by decide))) 44]
  change RV32Memory.run fetch allowed (9 + 35) ⟨⟨0x600625cc, _⟩, data⟩ = _
  rw [RV32Memory.run_append (one s3 runtime allowed _ data (by exact base)
    (permits _ (by decide) (by decide))) 35]
  change RV32Memory.run fetch allowed (9 + 26) ⟨⟨0x600625dc, _⟩, data⟩ = _
  rw [RV32Memory.run_append (one s4 runtime allowed _ data (by exact base)
    (permits _ (by decide) (by decide))) 26]
  change RV32Memory.run fetch allowed (9 + 17) ⟨⟨0x600625ec, _⟩, data⟩ = _
  rw [RV32Memory.run_append (one s5 runtime allowed _ data (by exact base)
    (permits _ (by decide) (by decide))) 17]
  change RV32Memory.run fetch allowed (9 + 8) ⟨⟨0x600625fc, _⟩, data⟩ = _
  rw [RV32Memory.run_append (one s6 runtime allowed _ data (by exact base)
    (permits _ (by decide) (by decide))) 8]
  change RV32Memory.run fetch allowed 8 ⟨⟨0x6006260c, _⟩, data⟩ = _
  rw [lift_run (BoxCall.call runtime call _) allowed data]
  congr 3
  funext r
  by_cases h0 : r = 0
  · subst r; rfl
  by_cases h1 : r = 1
  · subst r; rfl
  by_cases h10 : r = 10
  · subst r; rfl
  by_cases h11 : r = 11
  · subst r; rfl
  by_cases h19 : r = 19
  · subst r; rfl
  by_cases h20 : r = 20
  · subst r; rfl
  by_cases h22 : r = 22
  · subst r; rfl
  by_cases h21 : r = 21
  · subst r; rfl
  by_cases h8 : r = 8
  · subst r; rfl
  by_cases h9 : r = 9
  · subst r; rfl
  simp [registers, readRegs, Wipe.called, *]

end LeanKey.Machine.RoundsRead

#print axioms LeanKey.Machine.RoundsRead.one
#print axioms LeanKey.Machine.RoundsRead.run
