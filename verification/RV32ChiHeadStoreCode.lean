import verification.RV32CopyBlock

set_option autoImplicit false

namespace LeanKey.Machine.ChiHeadStores

open LeanNative LeanNative.RV32Leaf LeanNative.RV32Memory

def ByteStore (fetch : Fetch) (pc : UInt32) (base src : Reg) (off : UInt32) : Prop :=
  fetchInst fetch pc = none ∧ storeAt fetch pc = some ⟨base, src, off⟩

def StackStore (fetch : Fetch) (pc : UInt32) (src : Reg) (off : UInt32) : Prop :=
  fetchInst fetch pc = none ∧ storeAt fetch pc = none ∧ stackAt fetch pc = none ∧
  loadAt fetch pc = none ∧ wordAt fetch pc = some ⟨true, 2, src, off⟩

def Code (fetch : Fetch) : Prop :=
  CopyBlock.Call fetch 0x60063b3e ∧
  fetchInst fetch 0x60063b4a = some (.immediate 10 0 Wipe.base) ∧
  ByteStore fetch 0x60063b4e 10 8 0 ∧
  CopyBlock.Call fetch 0x60063b52 ∧
  fetchInst fetch 0x60063b5e = some (.srli 20 9 8) ∧
  fetchInst fetch 0x60063b62 = some (.srli 10 8 8) ∧
  ByteStore fetch 0x60063b66 24 10 1 ∧
  CopyBlock.Call fetch 0x60063b6a ∧
  fetchInst fetch 0x60063b76 = some (.srli 10 8 16) ∧
  fetchInst fetch 0x60063b7a = some (.slli 11 9 16) ∧
  fetchInst fetch 0x60063b7e = some (.compact .or 11 11 10) ∧
  StackStore fetch 0x60063b80 11 332 ∧
  fetchInst fetch 0x60063b84 = some (.srli 21 9 16) ∧
  ByteStore fetch 0x60063b88 24 10 2 ∧
  CopyBlock.Call fetch 0x60063b8c ∧
  fetchInst fetch 0x60063b98 = some (.srli 18 9 24) ∧
  StackStore fetch 0x60063b9c 8 336 ∧
  fetchInst fetch 0x60063ba0 = some (.srli 10 8 24) ∧
  ByteStore fetch 0x60063ba4 24 10 3 ∧
  CopyBlock.Call fetch 0x60063ba8 ∧
  StackStore fetch 0x60063bb4 9 348 ∧
  ByteStore fetch 0x60063bb8 24 9 4 ∧
  CopyBlock.Call fetch 0x60063bbc ∧
  StackStore fetch 0x60063bc8 20 344 ∧
  ByteStore fetch 0x60063bcc 24 20 5 ∧
  CopyBlock.Call fetch 0x60063bd0 ∧
  StackStore fetch 0x60063bdc 21 340 ∧
  ByteStore fetch 0x60063be0 24 21 6 ∧
  CopyBlock.Call fetch 0x60063be4 ∧
  ByteStore fetch 0x60063bf0 24 18 7 ∧
  fetchInst fetch 0x60063bf4 = some (.li 9 1) ∧
  fetchInst fetch 0x60063bf6 = some (.li 12 3) ∧
  fetchInst fetch 0x60063bf8 = some (.li 23 28) ∧
  fetchInst fetch 0x60063bfa = some (.li 13 2)

set_option synthInstance.maxSize 4096 in
instance (fetch : Fetch) : Decidable (Code fetch) := by
  unfold Code ByteStore StackStore
  infer_instance

end LeanKey.Machine.ChiHeadStores

#print axioms LeanKey.Machine.ChiHeadStores.Code
