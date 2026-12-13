import verification.RV32CopyBlock

set_option autoImplicit false

namespace LeanKey.Machine.LoopStores

open LeanNative LeanNative.RV32Leaf LeanNative.RV32Memory

def Site (fetch : Fetch) (pc : UInt32) (src : Reg) (disp : UInt32) : Prop :=
  CopyBlock.Call fetch pc ∧ fetchInst fetch (pc + 12) = none ∧
  storeAt fetch (pc + 12) = some ⟨19, src, disp⟩

instance (fetch : Fetch) (pc : UInt32) (src : Reg) (disp : UInt32) :
    Decidable (Site fetch pc src disp) := by unfold Site; infer_instance

def Code (fetch : Fetch) : Prop :=
  Site fetch 0x60064892 9 (0 - 7) ∧
  fetchInst fetch 0x600648a2 = some (.srli 22 8 8) ∧
  fetchInst fetch 0x600648a6 = some (.srli 23 9 8) ∧
  Site fetch 0x600648aa 23 (1 - 7) ∧
  fetchInst fetch 0x600648ba = some (.srli 23 8 16) ∧
  fetchInst fetch 0x600648be = some (.srli 24 9 16) ∧
  Site fetch 0x600648c2 24 (2 - 7) ∧
  fetchInst fetch 0x600648d2 = some (.srli 24 8 24) ∧
  fetchInst fetch 0x600648d6 = some (.cshift false 9 24) ∧
  Site fetch 0x600648d8 9 (3 - 7) ∧
  Site fetch 0x600648e8 8 (4 - 7) ∧
  Site fetch 0x600648f8 22 (5 - 7) ∧
  Site fetch 0x60064908 23 (6 - 7) ∧
  Site fetch 0x60064918 24 (7 - 7)

instance (fetch : Fetch) : Decidable (Code fetch) := by unfold Code; infer_instance

def written (data : RV32Memory.Bytes) (addr low high : UInt32) : RV32Memory.Bytes :=
  let data := put data (addr + (0 - 7)) low.toUInt8
  let data := put data (addr + (1 - 7)) (low >>> 8).toUInt8
  let data := put data (addr + (2 - 7)) (low >>> 16).toUInt8
  let data := put data (addr + (3 - 7)) (low >>> 24).toUInt8
  let data := put data (addr + (4 - 7)) high.toUInt8
  let data := put data (addr + (5 - 7)) (high >>> 8).toUInt8
  let data := put data (addr + (6 - 7)) (high >>> 16).toUInt8
  put data (addr + (7 - 7)) (high >>> 24).toUInt8

def registers (regs : Reg → UInt32) (r : Reg) : UInt32 :=
  if r = 9 then regs 9 >>> 24 else if r = 22 then regs 8 >>> 8 else
  if r = 23 then regs 8 >>> 16 else if r = 24 then regs 8 >>> 24 else
  Wipe.called regs 0x60064924 r

set_option maxHeartbeats 1500000 in
private theorem next {fetch : Fetch} {pc disp : UInt32} {src : Reg}
    (site : Site fetch pc src disp) (runtime : Loaded fetch Wipe.boxPC Wipe.boxBytes)
    (allowed : Writable) (regs : Reg → UInt32) (data : RV32Memory.Bytes)
    (source : src ≠ 0 ∧ src ≠ 1 ∧ src ≠ 10 ∧ src ≠ 11)
    (access : allowed (regs 19 + disp) = true) :
    RV32Memory.run fetch allowed 9 ⟨⟨pc, regs⟩, data⟩ =
      some ⟨⟨pc + 16, Wipe.called regs (pc + 12)⟩, put data (regs 19 + disp) (regs src).toUInt8⟩ := by
  obtain ⟨call, nr, sb⟩ := site
  change RV32Memory.run fetch allowed (8 + 1) _ = _
  rw [RV32Memory.run_append (lift_run (BoxCall.call runtime call regs) allowed data) 1,
    store_next (state := ⟨⟨pc + 12, Wipe.called regs (pc + 12)⟩, data⟩)
      (fuel := 0) ⟨19, src, disp⟩ nr sb (by exact access)]
  obtain ⟨nz, link, a0, a1⟩ := source
  simp [RV32Memory.run, write, Store.address, State.read, Wipe.called, nz, link, a0, a1,
    UInt32.add_assoc]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
theorem run {fetch : Fetch} (code : Code fetch) (runtime : Loaded fetch Wipe.boxPC Wipe.boxBytes)
    (allowed : Writable) (regs : Reg → UInt32) (data : RV32Memory.Bytes)
    (access : ∀ pos : Fin 8, allowed (regs 19 + (UInt32.ofNat pos.val - 7)) = true) :
    RV32Memory.run fetch allowed 78 ⟨⟨0x60064892, regs⟩, data⟩ =
      some ⟨⟨0x60064928, registers regs⟩, written data (regs 19) (regs 9) (regs 8)⟩ := by
  obtain ⟨s0, hi8, lo8, s1, hi16, lo16, s2, hi24, lo24, s3, s4, s5, s6, s7⟩ := code
  change RV32Memory.run fetch allowed (9 + 69) ⟨⟨0x60064892, _⟩, _⟩ = _
  rw [RV32Memory.run_append (next s0 runtime allowed _ _ (by decide) (by exact access 0)) 69,
    reg_next _ hi8, reg_next _ lo8]
  change RV32Memory.run fetch allowed (9 + 58) ⟨⟨0x600648aa, _⟩, _⟩ = _
  rw [RV32Memory.run_append (next s1 runtime allowed _ _ (by decide) (by exact access 1)) 58,
    reg_next _ hi16, reg_next _ lo16]
  change RV32Memory.run fetch allowed (9 + 47) ⟨⟨0x600648c2, _⟩, _⟩ = _
  rw [RV32Memory.run_append (next s2 runtime allowed _ _ (by decide) (by exact access 2)) 47,
    reg_next _ hi24, reg_next _ lo24]
  change RV32Memory.run fetch allowed (9 + 36) ⟨⟨0x600648d8, _⟩, _⟩ = _
  rw [RV32Memory.run_append (next s3 runtime allowed _ _ (by decide) (by exact access 3)) 36]
  change RV32Memory.run fetch allowed (9 + 27) ⟨⟨0x600648e8, _⟩, _⟩ = _
  rw [RV32Memory.run_append (next s4 runtime allowed _ _ (by decide) (by exact access 4)) 27]
  change RV32Memory.run fetch allowed (9 + 18) ⟨⟨0x600648f8, _⟩, _⟩ = _
  rw [RV32Memory.run_append (next s5 runtime allowed _ _ (by decide) (by exact access 5)) 18]
  change RV32Memory.run fetch allowed (9 + 9) ⟨⟨0x60064908, _⟩, _⟩ = _
  rw [RV32Memory.run_append (next s6 runtime allowed _ _ (by decide) (by exact access 6)) 9]
  change RV32Memory.run fetch allowed (9 + 0) ⟨⟨0x60064918, _⟩, _⟩ = _
  rw [RV32Memory.run_append (next s7 runtime allowed _ _ (by decide) (by exact access 7)) 0]
  simp [RV32Memory.run, execute, State.read, State.write, Wipe.called, written]
  refine ⟨?_, rfl⟩
  funext r
  by_cases h0 : r = 0
  · subst r; rfl
  by_cases h1 : r = 1
  · subst r; rfl
  by_cases h9 : r = 9
  · subst r; rfl
  by_cases h10 : r = 10
  · subst r; rfl
  by_cases h11 : r = 11
  · subst r; rfl
  by_cases h22 : r = 22
  · subst r; rfl
  by_cases h23 : r = 23
  · subst r; rfl
  by_cases h24 : r = 24
  · subst r; rfl
  simp [registers, Wipe.called, *]

end LeanKey.Machine.LoopStores

#print axioms LeanKey.Machine.LoopStores.run
