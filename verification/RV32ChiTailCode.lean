import verification.RV32ChiHeadStoreCode

set_option autoImplicit false

namespace LeanKey.Machine.ChiTail

open LeanNative LeanNative.RV32Leaf LeanNative.RV32Memory

def Reload (fetch : Fetch) (pc : UInt32) (dst : Reg) (off : UInt32) : Prop :=
  fetchInst fetch pc = none ∧ storeAt fetch pc = none ∧ stackAt fetch pc = none ∧
  loadAt fetch pc = none ∧ wordAt fetch pc = some ⟨false, 2, dst, off⟩

def Code (fetch : Fetch) : Prop :=
  CopyBlock.Call fetch 0x60063e64 ∧
  ChiHeadStores.ByteStore fetch 0x60063e70 19 9 (0 - 207) ∧
  CopyBlock.Call fetch 0x60063e74 ∧
  fetchInst fetch 0x60063e80 = some (.srli 18 8 8) ∧
  fetchInst fetch 0x60063e84 = some (.srli 10 9 8) ∧
  ChiHeadStores.ByteStore fetch 0x60063e88 19 10 (0 - 206) ∧
  CopyBlock.Call fetch 0x60063e8c ∧
  fetchInst fetch 0x60063e98 = some (.srli 20 8 16) ∧
  fetchInst fetch 0x60063e9c = some (.srli 10 9 16) ∧
  ChiHeadStores.ByteStore fetch 0x60063ea0 19 10 (0 - 205) ∧
  CopyBlock.Call fetch 0x60063ea4 ∧
  fetchInst fetch 0x60063eb0 = some (.srli 21 8 24) ∧
  fetchInst fetch 0x60063eb4 = some (.cshift false 9 24) ∧
  ChiHeadStores.ByteStore fetch 0x60063eb6 19 9 (0 - 204) ∧
  fetchInst fetch 0x60063eba = some (.compact .add 9 0 22) ∧
  CopyBlock.Call fetch 0x60063ebc ∧
  ChiHeadStores.ByteStore fetch 0x60063ec8 19 8 (0 - 203) ∧
  CopyBlock.Call fetch 0x60063ecc ∧
  ChiHeadStores.ByteStore fetch 0x60063ed8 19 18 (0 - 202) ∧
  CopyBlock.Call fetch 0x60063edc ∧
  ChiHeadStores.ByteStore fetch 0x60063ee8 19 20 (0 - 201) ∧
  CopyBlock.Call fetch 0x60063eec ∧
  Reload fetch 0x60063ef8 13 364 ∧
  Reload fetch 0x60063efc 12 368 ∧
  ChiHeadStores.ByteStore fetch 0x60063f00 19 21 (0 - 200) ∧
  fetchInst fetch 0x60063f04 = some (.addi 12 1) ∧
  fetchInst fetch 0x60063f06 = some (.addi 23 1) ∧
  fetchInst fetch 0x60063f08 = some (.addi 13 1) ∧
  fetchInst fetch 0x60063f0a = some (.addi 19 8) ∧
  fetchInst fetch 0x60063f0c = some (.immediate 10 0 52) ∧
  fetchInst fetch 0x60063f10 = some (.equality false false 23 10 (0 - 0x314))

set_option synthInstance.maxSize 4096 in
instance (fetch : Fetch) : Decidable (Code fetch) := by
  unfold Code Reload ChiHeadStores.ByteStore
  infer_instance

end LeanKey.Machine.ChiTail

#print axioms LeanKey.Machine.ChiTail.Code
