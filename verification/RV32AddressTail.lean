import verification.RV32AddressFields
import verification.RV32TreeDomain
import verification.RV32PutDomain

set_option autoImplicit false

namespace LeanKey.Machine.AddressTail

open LeanNative LeanNative.RV32Leaf AddressFields
open LeanKey.Fast (Buf put32 store)
open RV32Memory (Writable put)

structure Code (fetch : Fetch) : Prop where
  runtime : Loaded fetch Wipe.boxPC Wipe.boxBytes
  layer : Loaded fetch Layer.entry Layer.image
  tree : Loaded fetch TreeStore.entry TreeStore.image
  kind : Loaded fetch Kind.entry Kind.image
  word : ∀ block, Loaded fetch (PutWord.entry block) (PutWord.image block)

private theorem put_above (data : RV32Memory.Bytes) (dst addr : UInt32) (value : UInt8)
    (below : dst < Wipe.limit) (above : Wipe.limit ≤ addr) :
    put data dst value addr = data addr := by
  have different : addr ≠ dst := by
    intro same
    subst addr
    exact (UInt32.not_le.mpr below) above
  simp [RV32Memory.put, different]

theorem run {fetch : Fetch} (code : Code fetch) (regs : Frame.Regs) (data : RV32Memory.Bytes)
    (allowed : Writable) (ptr : regs 8 = Wipe.base) (permits : Wipe.Permits allowed)
    (input : Buf) (rep : Frame.Represents data input) (fits : TreeDomain.Fits (regs 20)) :
    ∃ finalRegs finalData, RV32Memory.run fetch allowed 201 ⟨⟨Layer.entry, regs⟩, data⟩ =
      some ⟨⟨0x60065e66, finalRegs⟩, finalData⟩ ∧ Preserved regs finalRegs ∧
      finalRegs 8 = Wipe.base ∧ Frame.Represents finalData
        (put32 (put32 (put32 (store (put32 (put32 (store input 718 (regs 21).toUInt8)
          719 0) 723 (regs 20)) 727 (regs 19).toUInt8) 728 (regs 23)) 732 (regs 22)) 736 (regs 18)) ∧
      ∀ addr, Wipe.limit ≤ addr → finalData addr = data addr := by
  let layer := put data (Wipe.base + 718) (regs 21).toUInt8
  let tree := TreeStore.written layer (regs 20)
  let kind := put tree (Wipe.base + 727) (regs 19).toUInt8
  let leaf := PutWord.written kind 728 (regs 23)
  let word2 := PutWord.written leaf 732 (regs 22)
  obtain ⟨r₁, h₁, p₁, b₁⟩ := Layer.run code.layer code.runtime regs data allowed ptr permits
  obtain ⟨r₂, h₂, p₂, b₂⟩ := TreeStore.run code.tree code.runtime r₁ layer allowed b₁ permits
  rw [p₁ 20 (by decide)] at h₂
  have keep₂ := p₁.trans p₂
  obtain ⟨r₃, h₃, p₃, b₃⟩ := Kind.run code.kind code.runtime r₂ tree allowed b₂ permits
  rw [keep₂ 19 (by decide)] at h₃
  have keep₃ := keep₂.trans p₃
  obtain ⟨r₄, h₄, p₄, b₄⟩ := PutWord.run .leaf (code.word _) code.runtime r₃ kind allowed b₃ permits
  rw [keep₃ (PutWord.source .leaf) (by decide)] at h₄
  have keep₄ := keep₃.trans p₄
  obtain ⟨r₅, h₅, p₅, b₅⟩ := PutWord.run .word2 (code.word _) code.runtime r₄ leaf allowed b₄ permits
  rw [keep₄ (PutWord.source .word2) (by decide)] at h₅
  have keep₅ := keep₄.trans p₅
  obtain ⟨r₆, h₆, p₆, b₆⟩ := PutWord.run .word3 (code.word _) code.runtime r₅ word2 allowed b₅ permits
  rw [keep₅ (PutWord.source .word3) (by decide)] at h₆
  have layerTree := (RV32Memory.run_append h₁ 34).trans h₂
  have fields := (RV32Memory.run_append layerTree 9).trans h₃
  have first := (RV32Memory.run_append fields 39).trans h₄
  have second := (RV32Memory.run_append first 39).trans h₅
  refine ⟨_, _, (RV32Memory.run_append second 39).trans h₆, keep₅.trans p₆, b₆, ?_, ?_⟩
  · have l := Frame.store_byte rep 718 (regs 21).toUInt8 (by decide)
    have t := TreeDomain.pair layer _ l (regs 20) fits
    have k := Frame.store_byte t 727 (regs 19).toUInt8 (by decide)
    have w₁ := PutDomain.word .leaf kind _ k (regs 23)
    have w₂ := PutDomain.word .word2 leaf _ w₁ (regs 22)
    exact PutDomain.word .word3 word2 _ w₂ (regs 18)
  · intro addr above
    dsimp only [word2, leaf, kind, tree, layer, PutWord.written, TreeStore.written, PutWord.offset]
    simp (disch := first | exact above | decide) only [put_above]

end LeanKey.Machine.AddressTail

#print axioms LeanKey.Machine.AddressTail.run
