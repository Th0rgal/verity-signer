import verification.RV32WotsGuardTailCode

set_option autoImplicit false
namespace LeanKey.Machine.WotsGuardTail
open LeanNative LeanNative.RV32Leaf LeanNative.RV32Memory LeanKey.Fast

def Code (f : Fetch) : Prop := Code0 f ∧ Code1 f ∧ Code2 f ∧ Code3 f ∧ Code4 f
instance (f) : Decidable (Code f) := by unfold Code; infer_instance

private theorem readByte {data : RV32Memory.Bytes} {buf : Buf} (rep : Frame.Represents data buf)
    (pos : UInt32) (fits : pos.toNat < arena) : data (Wipe.base + pos) = load buf pos := by
  have h := rep _ fits
  rwa [UInt32.ofNat_toNat, ← _root_.Spec.Fast.load_at _ _ fits] at h

theorem run {f : Fetch} (code : Code f) (runtime : Loaded f Wipe.boxPC Wipe.boxBytes)
    (i : Fin 36) (r0 : Frame.Regs) (d0 : RV32Memory.Bytes) (b0 : Buf)
    (rep0 : Frame.Represents d0 b0) (base0 : r0 18 = Wipe.base)
    (offset0 : r0 22 = slot i + 8) (ptr0 : r0 26 = Wipe.base + slot i + 8)
    (byte0 : r0 8 = (load b0 (slot i + 13)).toUInt32) :
    ∃ r mem, RV32Memory.run f Frame.sampleRam 98 ⟨⟨0x600669d6,r0⟩,d0⟩ = some ⟨⟨0x60066a9e,r⟩,mem⟩ ∧
      r 2 = r0 2 ∧ r 18 = r0 18 ∧ r 19 = r0 19 ∧ r 24 = r0 24 ∧ r 25 = r0 25 ∧ r 26 = r0 26 ∧
      r 20 = 0 ∧ r 21 = 0 ∧ r 22 = 0 ∧ r 23 = 0 ∧ r 27 = 1 ∧
      Frame.Represents mem (copyLoop b0 (slot i) 740 18 13) ∧ ∀ addr, Wipe.limit ≤ addr → mem addr = d0 addr := by
  obtain ⟨c0,c1,c2,c3,c4⟩ := code
  let d1 := put d0 (Wipe.base + 753) (r0 8).toUInt8
  let b1 := store b0 753 (load b0 (slot i + 13))
  obtain ⟨r1, run0, h1_2, h1_18, h1_19, h1_24, h1_25, h1_26, h1_22, z20, raw1⟩ := step0 c0 runtime r0 d0 base0
    (by rw [offset0]; exact (by decide +kernel : ∀ a : Fin 36, (slot a + 8 + 6) >>> 16 = 0) i)
    (by rw [ptr0]; exact (by decide +kernel : ∀ a : Fin 36, Frame.sampleRam (Wipe.base + slot a + 8 + 6) = true) i)
  have rep1 : Frame.Represents d1 b1 := by
    dsimp only [d1, b1]
    rw [byte0, UInt8.toUInt8_toUInt32]
    exact Frame.store_byte rep0 _ _ (by decide)
  have addr1 : r0 26 + 6 = Wipe.base + (slot i + 14) := by
    rw [ptr0]; exact (by decide +kernel : ∀ a : Fin 36, Wipe.base + slot a + 8 + 6 = Wipe.base + (slot a + 14)) i
  change r1 9 = (d1 _).toUInt32 at raw1
  rw [addr1, readByte rep1 _ ((by decide +kernel : ∀ a : Fin 36, (slot a + 14).toNat < arena) i)] at raw1
  have byte1 := raw1
  have base1 := h1_18.trans base0
  have ptr1 := h1_26.trans ptr0
  have offset1 := h1_22.trans offset0
  let d2 := put d1 (Wipe.base + 754) (r1 9).toUInt8
  let b2 := store b1 754 (load b1 (slot i + 14))
  obtain ⟨r2, run1, h2_2, h2_18, h2_19, h2_24, h2_25, h2_26, h2_22, h2_20, z21, raw2⟩ := step1 c1 runtime r1 d1 base1
    (by rw [offset1]; exact (by decide +kernel : ∀ a : Fin 36, (slot a + 8 + 7) >>> 16 = 0) i)
    (by rw [ptr1]; exact (by decide +kernel : ∀ a : Fin 36, Frame.sampleRam (Wipe.base + slot a + 8 + 7) = true) i)
  have rep2 : Frame.Represents d2 b2 := by
    dsimp only [d2, b2]
    rw [byte1, UInt8.toUInt8_toUInt32]
    exact Frame.store_byte rep1 _ _ (by decide)
  have addr2 : r1 26 + 7 = Wipe.base + (slot i + 15) := by
    rw [ptr1]; exact (by decide +kernel : ∀ a : Fin 36, Wipe.base + slot a + 8 + 7 = Wipe.base + (slot a + 15)) i
  change r2 27 = (d2 _).toUInt32 at raw2
  rw [addr2, readByte rep2 _ ((by decide +kernel : ∀ a : Fin 36, (slot a + 15).toNat < arena) i)] at raw2
  have byte2 := raw2
  have base2 := h2_18.trans base1
  have ptr2 := h2_26.trans ptr1
  have offset2 := h2_22.trans offset1
  let d3 := put d2 (Wipe.base + 755) (r2 27).toUInt8
  let b3 := store b2 755 (load b2 (slot i + 15))
  obtain ⟨r3, run2, h3_2, h3_18, h3_19, h3_24, h3_25, h3_26, h3_22, h3_20, h3_21, z23, raw3⟩ := step2 c2 runtime r2 d2 base2
    (by rw [offset2]; exact (by decide +kernel : ∀ a : Fin 36, (slot a + 8 + 8) >>> 16 = 0) i)
    (by rw [ptr2]; exact (by decide +kernel : ∀ a : Fin 36, Frame.sampleRam (Wipe.base + slot a + 8 + 8) = true) i)
  have rep3 : Frame.Represents d3 b3 := by
    dsimp only [d3, b3]
    rw [byte2, UInt8.toUInt8_toUInt32]
    exact Frame.store_byte rep2 _ _ (by decide)
  have addr3 : r2 26 + 8 = Wipe.base + (slot i + 16) := by
    rw [ptr2]; exact (by decide +kernel : ∀ a : Fin 36, Wipe.base + slot a + 8 + 8 = Wipe.base + (slot a + 16)) i
  change r3 9 = (d3 _).toUInt32 at raw3
  rw [addr3, readByte rep3 _ ((by decide +kernel : ∀ a : Fin 36, (slot a + 16).toNat < arena) i)] at raw3
  have byte3 := raw3
  have base3 := h3_18.trans base2
  have ptr3 := h3_26.trans ptr2
  have offset3 := h3_22.trans offset2
  let d4 := put d3 (Wipe.base + 756) (r3 9).toUInt8
  let b4 := store b3 756 (load b3 (slot i + 16))
  obtain ⟨r4, run3, h4_2, h4_18, h4_19, h4_24, h4_25, h4_26, h4_20, h4_21, h4_23, z22, raw4, z27⟩ := step3 c3 runtime r3 d3 base3
    (by rw [offset3]; exact (by decide +kernel : ∀ a : Fin 36, (slot a + 8 + 9) >>> 16 = 0) i)
    (by rw [ptr3]; exact (by decide +kernel : ∀ a : Fin 36, Frame.sampleRam (Wipe.base + slot a + 8 + 9) = true) i)
  have rep4 : Frame.Represents d4 b4 := by
    dsimp only [d4, b4]
    rw [byte3, UInt8.toUInt8_toUInt32]
    exact Frame.store_byte rep3 _ _ (by decide)
  have addr4 : r3 26 + 9 = Wipe.base + (slot i + 17) := by
    rw [ptr3]; exact (by decide +kernel : ∀ a : Fin 36, Wipe.base + slot a + 8 + 9 = Wipe.base + (slot a + 17)) i
  change r4 8 = (d4 _).toUInt32 at raw4
  rw [addr4, readByte rep4 _ ((by decide +kernel : ∀ a : Fin 36, (slot a + 17).toNat < arena) i)] at raw4
  have byte4 := raw4
  have base4 := h4_18.trans base3
  let d5 := put d4 (Wipe.base + 757) (r4 8).toUInt8
  let b5 := store b4 757 (load b4 (slot i + 17))
  obtain ⟨r5, run4, h5_2, h5_18, h5_19, h5_24, h5_25, h5_26, h5_20, h5_21, h5_23, h5_22, h5_27⟩ := step4 c4 runtime r4 d4 base4
  have rep5 : Frame.Represents d5 b5 := by
    dsimp only [d5, b5]
    rw [byte4, UInt8.toUInt8_toUInt32]
    exact Frame.store_byte rep4 _ _ (by decide)
  refine ⟨r5, d5, ?_, h5_2.trans (h4_2.trans (h3_2.trans (h2_2.trans (h1_2)))),
    h5_18.trans (h4_18.trans (h3_18.trans (h2_18.trans (h1_18)))),
    h5_19.trans (h4_19.trans (h3_19.trans (h2_19.trans (h1_19)))),
    h5_24.trans (h4_24.trans (h3_24.trans (h2_24.trans (h1_24)))),
    h5_25.trans (h4_25.trans (h3_25.trans (h2_25.trans (h1_25)))),
    h5_26.trans (h4_26.trans (h3_26.trans (h2_26.trans (h1_26)))),
    h5_20.trans (h4_20.trans (h3_20.trans (h2_20.trans (z20)))),
    h5_21.trans (h4_21.trans (h3_21.trans (z21))),
    h5_22.trans (z22),
    h5_23.trans (h4_23.trans (z23)),
    h5_27.trans (z27), ?_, ?_⟩
  · change RV32Memory.run f _ (22 + (22 + (22 + (23 + 9)))) _ = _
    rw [RV32Memory.run_append run0 _, RV32Memory.run_append run1 _, RV32Memory.run_append run2 _, RV32Memory.run_append run3 _]
    exact run4
  · rw [copyLoop, dite_eq_left (by decide), copyLoop, dite_eq_left (by decide), copyLoop, dite_eq_left (by decide), copyLoop, dite_eq_left (by decide), copyLoop, dite_eq_left (by decide), copyLoop, dite_eq_right (by decide)]
    exact rep5
  · intro addr hi
    have above (off : UInt32) (h : Wipe.base + off < Wipe.limit) : addr ≠ Wipe.base + off := Ne.symm (UInt32.ne_of_lt (UInt32.lt_of_lt_of_le h hi))
    simp only [d5,d4,d3,d2,d1,RV32Memory.put, ite_eq_right (above 753 (by decide)), ite_eq_right (above 754 (by decide)), ite_eq_right (above 755 (by decide)), ite_eq_right (above 756 (by decide)), ite_eq_right (above 757 (by decide))]

end LeanKey.Machine.WotsGuardTail
#print axioms LeanKey.Machine.WotsGuardTail.run
