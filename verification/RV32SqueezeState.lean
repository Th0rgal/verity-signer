import verification.RV32SqueezeWindow
import verification.RV32SqueezeSetup
import verification.RV32XorFrame

set_option autoImplicit false

namespace LeanKey.Machine.SqueezeState

open LeanNative LeanNative.RV32Leaf LeanNative.RV32Memory LeanKey.Fast SqueezeWindow

structure Words (top : UInt32) (dst : Region) (data : RV32Memory.Bytes) : Prop where
  count : RV32Word.load data (top + 12) = dst.len
  length : RV32Word.load data (top + 16) = 0 - dst.len
  limit : RV32Word.load data (top + 20) = 0xffff0000 + dst.off

structure Ready (top : UInt32) (dst : Region) (j : UInt32) (pos : Fin 136) (buf : Buf) (mid : Machine) : Prop where
  pc : mid.cpu.pc = 0x6006583e
  stack : mid.cpu.regs 2 = top
  count : mid.cpu.regs 9 = j + 1
  base : mid.cpu.regs 18 = Wipe.base
  pointer : mid.cpu.regs 20 = Wipe.base
  idx : mid.cpu.regs 24 = index pos
  dest : mid.cpu.regs 25 = Wipe.base + (dst.off + j)
  active : j < dst.len
  words : Words top dst mid.data
  rep : Frame.Represents mid.data buf

theorem setup (data : RV32Memory.Bytes) (top : UInt32) (dst : Region) : Words top dst (SqueezeSetup.saved data top dst) := by
  constructor <;> simp (disch := decide +kernel) only [SqueezeSetup.saved, RV32Word.load_store, XorFrame.load_other]

theorem spill {top j : UInt32} {dst : Region} {pos : Fin 136} {buf : Buf} {mid : Machine}
    (ready : Ready top dst j pos buf mid) :
    SqueezeRead.saved mid.cpu.regs mid.data = RV32Word.store mid.data (top + 24) (0xffff0000 + dst.off + (j + 1)) ∧
    Words top dst (SqueezeRead.saved mid.cpu.regs mid.data) ∧
    RV32Word.load (SqueezeRead.saved mid.cpu.regs mid.data) (top + 24) ≠ 1 := by
  rw [SqueezeRead.saved, ready.stack, ready.count, ready.words.limit]
  refine ⟨rfl, ⟨?_, ?_, ?_⟩, ?_⟩
  · rw [XorFrame.load_other _ _ _ _ _ (by decide +kernel)]; exact ready.words.count
  · rw [XorFrame.load_other _ _ _ _ _ (by decide +kernel)]; exact ready.words.length
  · rw [XorFrame.load_other _ _ _ _ _ (by decide +kernel)]; exact ready.words.limit
  · rw [RV32Word.load_store]; exact (destination ready.active).2.2.2

theorem keep {top : UInt32} {dst : Region} {data : RV32Memory.Bytes} (words : Words top dst data)
    (apart : ∀ off : UInt32, 12 ≤ off → off < 28 → Wipe.limit ≤ top + off)
    {addr : UInt32} (below : addr < Wipe.limit) (value : UInt8) :
    Words top dst (RV32Memory.put data addr value) := by
  have same (slot : UInt32) (lo : 12 ≤ slot) (hi : slot ≤ 20) :
      RV32Word.load (RV32Memory.put data addr value) (top + slot) = RV32Word.load data (top + slot) := by
    have diff (k : UInt32) (small : k < 4) : top + slot + k ≠ addr := by
      have range : 12 ≤ slot + k ∧ slot + k < 28 := by
        change 12 ≤ slot.toNat at lo
        change slot.toNat ≤ 20 at hi
        change k.toNat < 4 at small
        change 12 ≤ (slot + k).toNat ∧ (slot + k).toNat < 28
        rw [UInt32.toNat_add, Nat.mod_eq_of_lt (by omega)]
        constructor <;> omega
      rw [UInt32.add_assoc]
      exact Ne.symm (UInt32.ne_of_lt (UInt32.lt_of_lt_of_le below (apart _ range.1 range.2)))
    apply RV32Word.load_congr
    · have ne := diff 0 (by decide)
      rw [UInt32.add_zero] at ne
      exact ite_eq_right ne
    all_goals exact ite_eq_right (diff _ (by decide))
  exact ⟨(same 12 (by decide) (by decide)).trans words.count, (same 16 (by decide) (by decide)).trans words.length,
    (same 20 (by decide) (by decide)).trans words.limit⟩

theorem loads {fetch : Fetch} (readCode : SqueezeRead.Code fetch) (lastCode : SqueezeLast.Code fetch)
    (runtime : Loaded fetch Wipe.boxPC Wipe.boxBytes) {allowed : Writable} (permits : Wipe.Permits allowed)
    {top : UInt32} (word20 : wordAllowed allowed (top + 20) = true)
    (word24 : wordAllowed allowed (top + 24) = true) {dst : Region} {j : UInt32}
    {pos : Fin 136} {buf : Buf} {mid : Machine} (ready : Ready top dst j pos buf mid) :
    RV32Memory.run fetch allowed 94 mid = some ⟨⟨0x600658f4, live mid.cpu.regs mid.data⟩,
      SqueezeRead.saved mid.cpu.regs mid.data⟩ := by
  have access : SqueezeRead.Access allowed mid.cpu.regs := by
    refine ⟨?_, ready.stack ▸ word20, ready.stack ▸ word24⟩
    intro byte
    rw [SqueezeRead.address, ready.base, ready.idx]
    exact (read permits ready.rep pos byte.val (Nat.lt_trans byte.isLt (by decide))).1
  have first := SqueezeRead.runAt readCode runtime allowed mid.cpu.regs mid.data pos ready.idx
    (ready.pointer.trans ready.base.symm) access
  rw [← ready.pc] at first
  have addr := lastAddr mid.cpu.regs mid.data pos ready.base ready.idx
  have topEq : SqueezeRead.registers mid.cpu.regs mid.data 2 = top := ready.stack
  have last := SqueezeLast.run lastCode runtime allowed (SqueezeRead.registers mid.cpu.regs mid.data)
    (SqueezeRead.saved mid.cpu.regs mid.data) (by rw [addr]; exact (read permits ready.rep pos 7 (by decide)).1)
    (by rw [topEq]; exact word24) (by rw [topEq]; exact (spill ready).2.2)
  exact (RV32Memory.run_append first 15).trans last

end LeanKey.Machine.SqueezeState

#print axioms LeanKey.Machine.SqueezeState.setup
#print axioms LeanKey.Machine.SqueezeState.spill
#print axioms LeanKey.Machine.SqueezeState.keep
#print axioms LeanKey.Machine.SqueezeState.loads
