import verification.RV32CopyBlock
import verification.RV32AddressEntry

set_option autoImplicit false

namespace LeanKey.Machine.ParentIndex
open LeanNative LeanNative.RV32Leaf LeanNative.RV32Memory LeanKey.Fast

def Store (f : Fetch) (pc : UInt32) (r : Reg) (off : UInt32) : Prop :=
  fetchInst f pc = none ∧ storeAt f pc = some ⟨9, r, off⟩

def Code (f : Fetch) : Prop :=
  CopyBlock.Call f 0x60069686 ∧
  fetchInst f 0x60069692 = some (.equality false false 8 9 (0x60069e20 - 0x60069692)) ∧
  fetchInst f 0x60069696 = some (.srli 10 18 24) ∧ Store f 0x6006969a 10 736 ∧
  CopyBlock.Call f 0x6006969e ∧
  fetchInst f 0x600696aa = some (.srli 10 18 16) ∧ Store f 0x600696ae 10 737 ∧
  CopyBlock.Call f 0x600696b2 ∧
  fetchInst f 0x600696be = some (.srli 10 18 8) ∧ Store f 0x600696c2 10 738 ∧
  CopyBlock.Call f 0x600696c6 ∧ Store f 0x600696d2 18 739 ∧
  fetchInst f 0x600696d6 = some (.immediate 8 21 0xffffffdd) ∧
  CopyBlock.Call f 0x600696da ∧ fetchInst f 0x600696e6 = some (.branch false 27 8 18)

instance (f : Fetch) : Decidable (Code f) := by unfold Code Store; infer_instance

def written (data : RV32Memory.Bytes) (v : UInt32) :=
  let d := put data (Wipe.base + 736) (v >>> 24).toUInt8
  let d := put d (Wipe.base + 737) (v >>> 16).toUInt8
  let d := put d (Wipe.base + 738) (v >>> 8).toUInt8
  put d (Wipe.base + 739) v.toUInt8

def registers (live : Reg → UInt32) (src : UInt32) (r : Reg) :=
  if r = 8 then src else Wipe.called live 0x600696e6 r

private theorem box {f : Fetch} {pc : UInt32} (code : CopyBlock.Call f pc)
    (rt : Loaded f Wipe.boxPC Wipe.boxBytes) (a : Writable) (l : Reg → UInt32) (d : RV32Memory.Bytes) :
    RV32Memory.run f a 8 ⟨⟨pc,l⟩,d⟩ = some ⟨⟨pc+12,Wipe.called l (pc+12)⟩,d⟩ :=
  lift_run (BoxCall.call rt code l) a d

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1500000 in
theorem run {f : Fetch} (code : Code f) (rt : Loaded f Wipe.boxPC Wipe.boxBytes)
    (a : Writable) (permits : Wipe.Permits a) (l : Reg → UInt32) (d : RV32Memory.Bytes)
    (src : UInt32) (h8 : l 8 = Wipe.base) (h9 : l 9 = Wipe.base)
    (h21 : l 21 = src + 35) (h27 : l 27 = 65500) (bound : src ≤ 65500) :
    RV32Memory.run f a 50 ⟨⟨0x60069686,l⟩,d⟩ =
      some ⟨⟨0x600696f8,registers l src⟩,written d (l 18)⟩ := by
  obtain ⟨b0,g,s0,w0,b1,s1,w1,b2,s2,w2,b3,w3,add,b4,test⟩ := code
  have cancel : l 21 + 0xffffffdd = src := by
    rw [h21, UInt32.add_assoc, show (35 : UInt32) + 0xffffffdd = 0 by decide, UInt32.add_zero]
  have no : ¬ l 27 < src := by rw [h27]; exact UInt32.not_lt.mpr bound
  rw [show 50 = 8 + 42 by decide, RV32Memory.run_append (box b0 rt a l d) 42]
  rw [reg_next _ g]
  have same : (Wipe.called l 0x60069692) 8 = (Wipe.called l 0x60069692) 9 := h8.trans h9.symm
  change RV32Memory.run f a 41 ⟨⟨0x60069692 + (if decide ((Wipe.called l 0x60069692) 8 =
    (Wipe.called l 0x60069692) 9) == false then _ else 4), _⟩,d⟩ = _
  rw [ite_eq_right (by rw [decide_eq_true same]; decide)]
  rw [reg_next _ s0, store_next _ w0.1 w0.2 (by
    change a (l 9 + 736) = true
    rw [h9]; exact permits _ (by decide) (by decide))]
  dsimp only [RV32Memory.write, execute, UInt32.reduceAdd]
  rw [show 39 = 8 + 31 by decide, RV32Memory.run_append (box b1 rt a _ _) 31]
  rw [reg_next _ s1, store_next _ w1.1 w1.2 (by
    change a (l 9 + 737) = true
    rw [h9]; exact permits _ (by decide) (by decide))]
  dsimp only [RV32Memory.write, execute, UInt32.reduceAdd]
  rw [show 29 = 8 + 21 by decide, RV32Memory.run_append (box b2 rt a _ _) 21]
  rw [reg_next _ s2, store_next _ w2.1 w2.2 (by
    change a (l 9 + 738) = true
    rw [h9]; exact permits _ (by decide) (by decide))]
  dsimp only [RV32Memory.write, execute, UInt32.reduceAdd]
  rw [show 19 = 8 + 11 by decide, RV32Memory.run_append (box b3 rt a _ _) 11]
  rw [store_next _ w3.1 w3.2 (by
    change a (l 9 + 739) = true
    rw [h9]; exact permits _ (by decide) (by decide)), reg_next _ add]
  dsimp only [RV32Memory.write, execute, UInt32.reduceAdd]
  rw [show 9 = 8 + 1 by decide, RV32Memory.run_append (box b4 rt a _ _) 1, reg_next _ test]
  change some (⟨⟨0x600696e6 + (if decide (l 27 < l 21 + 0xffffffdd) == false then 18 else 4), _⟩, _⟩ : RV32Memory.Machine) = _
  have ltFalse : decide (l 27 < l 21 + 0xffffffdd) = false := decide_eq_false (fun h => no (cancel ▸ h))
  rw [ltFalse]
  change some (⟨⟨0x600696f8, _⟩, _⟩ : RV32Memory.Machine) = _
  simp [State.write, State.read, Wipe.called, cancel, RV32Memory.Store.address, h9, written]
  funext r
  by_cases a8 : r = 8
  · subst r; rfl
  by_cases a10 : r = 10
  · subst r; rfl
  by_cases a11 : r = 11
  · subst r; rfl
  by_cases a1 : r = 1
  · subst r; rfl
  simp [registers, Wipe.called, a8, a10, a11, a1]

theorem represents {d : RV32Memory.Bytes} {buf : Buf} (rep : Frame.Represents d buf) (v : UInt32) :
    Frame.Represents (written d v) (put32 buf 736 v) := by
  unfold put32 written
  repeat' apply Frame.store_byte _ _ _ (by decide)
  exact rep

theorem above (d : RV32Memory.Bytes) (v addr : UInt32) (high : Wipe.limit ≤ addr) :
    written d v addr = d addr := by
  have ne (off : UInt32) (below : Wipe.base + off < Wipe.limit) : addr ≠ Wipe.base + off :=
    Ne.symm (UInt32.ne_of_lt (UInt32.lt_of_lt_of_le below high))
  simp only [written, RV32Memory.put, ite_eq_right (ne 739 (by decide)), ite_eq_right (ne 738 (by decide)),
    ite_eq_right (ne 737 (by decide)), ite_eq_right (ne 736 (by decide))]

end LeanKey.Machine.ParentIndex
#print axioms LeanKey.Machine.ParentIndex.run
#print axioms LeanKey.Machine.ParentIndex.represents
#print axioms LeanKey.Machine.ParentIndex.above
