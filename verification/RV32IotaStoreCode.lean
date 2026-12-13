import verification.RV32ChiHeadStoreCode

set_option autoImplicit false

namespace LeanKey.Machine.IotaStores

open LeanNative LeanNative.RV32Leaf

def Code (fetch : Fetch) : Prop :=
  fetchInst fetch 0x600624ec = some (.alu .xor 18 10 20) ∧
  fetchInst fetch 0x600624f0 = some (.compact .xor 9 9 11) ∧
  CopyBlock.Call fetch 0x600624f2 ∧
  fetchInst fetch 0x600624fe = some (.immediate 10 0 Wipe.base) ∧
  ChiHeadStores.ByteStore fetch 0x60062502 10 9 0 ∧
  fetchInst fetch 0x60062506 = some (.srli 8 9 8) ∧
  CopyBlock.Call fetch 0x6006250a ∧
  ChiHeadStores.ByteStore fetch 0x60062516 24 8 1 ∧
  CopyBlock.Call fetch 0x6006251a ∧
  ChiHeadStores.ByteStore fetch 0x60062526 24 23 2 ∧
  fetchInst fetch 0x6006252a = some (.srli 8 18 24) ∧
  fetchInst fetch 0x6006252e = some (.cshift false 9 24) ∧
  CopyBlock.Call fetch 0x60062530 ∧
  ChiHeadStores.ByteStore fetch 0x6006253c 24 9 3 ∧
  CopyBlock.Call fetch 0x60062540 ∧
  ChiHeadStores.ByteStore fetch 0x6006254c 24 20 4 ∧
  CopyBlock.Call fetch 0x60062550 ∧
  ChiHeadStores.ByteStore fetch 0x6006255c 24 21 5 ∧
  CopyBlock.Call fetch 0x60062560 ∧
  ChiHeadStores.ByteStore fetch 0x6006256c 24 22 6 ∧
  CopyBlock.Call fetch 0x60062570 ∧
  ChiHeadStores.ByteStore fetch 0x6006257c 24 8 7 ∧
  fetchInst fetch 0x60062580 = some (.addi 19 1) ∧
  fetchInst fetch 0x60062582 = some (.li 8 1) ∧
  fetchInst fetch 0x60062584 = some (.li 10 24) ∧
  fetchInst fetch 0x60062586 = some (.equality false false 19 10 8)

set_option synthInstance.maxSize 4096 in
instance (fetch : Fetch) : Decidable (Code fetch) := by
  unfold Code ChiHeadStores.ByteStore
  infer_instance

end LeanKey.Machine.IotaStores

#print axioms LeanKey.Machine.IotaStores.Code
