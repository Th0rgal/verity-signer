import verification.RV32CopyBlock

set_option autoImplicit false

namespace LeanKey.Machine.LeafCopy

open LeanNative LeanNative.RV32Leaf LeanNative.RV32Memory

def Block (fetch : Fetch) (pc : UInt32) (srcBase dstBase tmp : Reg) (src dst : UInt32) : Prop :=
  CopyBlock.Call fetch pc ∧ fetchInst fetch (pc + 12) = none ∧ storeAt fetch (pc + 12) = none ∧
  stackAt fetch (pc + 12) = none ∧ loadAt fetch (pc + 12) = some ⟨srcBase, tmp, src⟩ ∧
  CopyBlock.Call fetch (pc + 16) ∧ fetchInst fetch (pc + 28) = none ∧
  storeAt fetch (pc + 28) = some ⟨dstBase, tmp, dst⟩

instance (fetch : Fetch) (pc : UInt32) (s d t : Reg) (src dst : UInt32) :
    Decidable (Block fetch pc s d t src dst) := by unfold Block; infer_instance

def pc (n : Nat) := (0x60069ea6 : UInt32) + (32 * n).toUInt32

def temp (n : Nat) : Reg := if n = 0 then 24 else 8

def Code (fetch : Fetch) (i : Fin 32) :=
  Block fetch (pc i.val) 9 9 (temp i.val) (400 + i.val.toUInt32) (740 + i.val.toUInt32)

instance (fetch : Fetch) (i : Fin 32) : Decidable (Code fetch i) := by unfold Code; infer_instance

def Stable (r : Reg) : Prop := r ≠ 0 ∧ r ≠ 1 ∧ r ≠ 10 ∧ r ≠ 11

def registers (live : Reg → UInt32) (ret : UInt32) (tmp : Reg) (value : UInt8) (r : Reg) :=
  if r = tmp then value.toUInt32 else Wipe.called live ret r

set_option maxHeartbeats 1500000 in
theorem blockRun {fetch : Fetch} {start src dst : UInt32} {s d t : Reg}
    (code : Block fetch start s d t src dst) (runtime : Loaded fetch Wipe.boxPC Wipe.boxBytes)
    (allowed : Writable) (live : Reg → UInt32) (data : Bytes)
    (srcReg : Stable s) (dstReg : Stable d) (tmpReg : Stable t) (apart : d ≠ t)
    (read : allowed (live s + src) = true) (write : allowed (live d + dst) = true) :
    let byte := data (live s + src)
    RV32Memory.run fetch allowed 18 ⟨⟨start, live⟩, data⟩ =
      some ⟨⟨start + 32, registers live (start + 28) t byte⟩, put data (live d + dst) byte⟩ := by
  obtain ⟨first, nr, ns, nt, lb, second, nr', sb⟩ := code
  unfold CopyBlock.Call at first second
  dsimp only at first second
  obtain ⟨sz, sl, sa, sb'⟩ := srcReg
  obtain ⟨dz, dl, da, db⟩ := dstReg
  obtain ⟨tz, tl, ta, tb⟩ := tmpReg
  dsimp only
  rw [show 18 = 8 + 10 by decide, RV32Memory.run_append (lift_run (BoxCall.call runtime first live) allowed data) 10,
    load_next (state := ⟨⟨start + 12, Wipe.called live (start + 12)⟩, data⟩)
      (allowed := allowed) ⟨s, t, src⟩ nr ns nt lb (by simpa [Load.address, State.read, Wipe.called, sz, sl, sa, sb'] using read)]
  let byte := data (live s + src)
  let mid := fun r => if r = t then byte.toUInt32 else Wipe.called live (start + 12) r
  have loaded : readByte ⟨⟨start + 12, Wipe.called live (start + 12)⟩, data⟩ ⟨s, t, src⟩ =
      ⟨⟨start + 16, mid⟩, data⟩ := by
    simp [readByte, Load.address, State.read, State.write, Wipe.called, sz, sl, sa, sb', UInt32.add_assoc]
    funext r
    by_cases h : r = t
    · subst r; simp [mid, byte, tz]
    · simp [mid, h, Wipe.called]
  rw [loaded, show 9 = 8 + 1 by decide, RV32Memory.run_append (lift_run (BoxCall.call runtime second mid) allowed data) 1]
  simp only [UInt32.add_assoc, UInt32.reduceAdd]
  rw [store_next (state := ⟨⟨start + 28, Wipe.called mid (start + 28)⟩, data⟩)
    (allowed := allowed) ⟨d, t, dst⟩ nr' sb (by
    simpa [Store.address, State.read, Wipe.called, mid, dz, dl, da, db, apart] using write)]
  simp [RV32Memory.run, RV32Memory.write, Store.address, State.read, mid, Wipe.called,
    dz, dl, da, db, apart, tz, tl, ta, tb, UInt32.add_assoc, byte]
  funext r
  by_cases h : r = t
  · subst r; simp [registers, Wipe.called, ta, tb, tl]
  simp (config := { contextual := true }) [registers, Wipe.called, h]

end LeanKey.Machine.LeafCopy

#print axioms LeanKey.Machine.LeafCopy.Code
#print axioms LeanKey.Machine.LeafCopy.blockRun
