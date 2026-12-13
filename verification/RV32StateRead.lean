import verification.RV32LaneDispatch

set_option autoImplicit false

namespace LeanKey.Machine.StateRead

open LeanNative LeanNative.RV32Leaf LeanKey.Fast _root_.Spec.Fast LaneSweep LaneDispatch

def Slots (allowed : RV32Memory.Writable) (top : UInt32) : Prop :=
  RV32Memory.wordAllowed allowed (top + 96) = true ∧
  RV32Memory.wordAllowed allowed (top + 60) = true ∧
  ∀ part ∈ parts, Safe allowed top part

def Flow (regs last : Frame.Regs) (lane : UInt32) : Prop :=
  last 2 = regs 2 ∧ last 21 = regs 21 ∧ last 22 = regs 22 ∧ last 25 = regs 25 ∧
  last 19 = (regs 18 &&& 255) ∧ last 27 = offset lane ∧ last 18 = offset lane + 1

theorem refines {fetch : Fetch} (index : Loaded fetch XorIndex.entry XorIndex.image)
    (first : LaneLoad.Code fetch 0x6006413e 10 96 60) (layout : LaneSweep.Layout fetch)
    (runtime : Loaded fetch Wipe.boxPC Wipe.boxBytes) {allowed : RV32Memory.Writable}
    (permits : Wipe.Permits allowed) {top : UInt32} (apart : Apart top) (slots : Slots allowed top)
    {regs : Frame.Regs} {data : RV32Memory.Bytes} (input : Buf) (rep : Frame.Represents data input)
    (lane : UInt32) (active : lane < 17) (ready : Ready regs top lane) :
    ∃ final, RV32Memory.run fetch allowed 100 ⟨⟨XorIndex.entry, regs⟩, data⟩ = some final ∧
      final.cpu.pc = 0x60064212 ∧ Frame.Represents final.data input ∧
      LanePack.Values final.data top input lane ∧
      packed final.data top = ld input lane (UInt32.lt_trans active (by decide)) ∧
      Flow regs final.cpu.regs lane := by
  obtain ⟨stack, base, number⟩ := ready
  have size : 8 * lane.toNat < Fast.arena := by
    change lane.toNat < 17 at active
    change _ < 65536; omega
  have fits : regs 27 ≤ 16 := by
    rw [number]
    change lane.toNat < 17 at active
    change lane.toNat ≤ 16; omega
  have shift : XorIndex.indexed regs 27 = offset lane := by
    unfold offset
    rw [Nat.mul_comm, ← number, ← (XorIndex.arithmetic regs fits).1, UInt32.ofNat_toNat]
  have addr : XorIndex.indexed regs 10 = Wipe.base + offset lane := by
    rw [(XorIndex.arithmetic regs fits).2, base, number, Nat.mul_comm]; rfl
  have topEq : XorIndex.indexed regs 2 = top := stack
  have below := Frame.arena_bound _ size
  have low : Wipe.base ≤ Wipe.base + offset lane := by
    rw [UInt32.le_iff_toNat_le, UInt32.toNat_add, offset, UInt32.toNat_ofNat']
    change 8 * lane.toNat < 65536 at size
    change 1627389952 ≤ (1627389952 + 8 * lane.toNat % 4294967296) % 4294967296
    omega
  have start := RV32Memory.lift_run (XorIndex.run index regs) allowed data
  have step := LaneLoad.run first (XorIndex.indexed regs) data allowed (by decide)
    (by rw [addr]; exact permits _ low below) (by rw [topEq]; exact slots.1)
    (by rw [topEq]; exact slots.2.1) (by
      rw [addr, topEq]; exact apart_byte apart (by decide) below)
  rw [addr, topEq] at step
  have ran := (RV32Memory.run_append start 3).trans step
  let mid := LaneLoad.saved data top 96 60 (Wipe.base + offset lane)
  have represented : Frame.Represents mid input := by
    intro pos inside
    unfold mid LaneLoad.saved
    have bound := Frame.arena_bound pos inside
    rw [unchanged apart (by decide) bound, unchanged apart (by decide) bound, rep pos inside]
  have stored : RV32Word.load mid (top + 60) = (at_ input (8 * lane.toNat)).toUInt32 := by
    unfold mid LaneLoad.saved
    rw [RV32Word.load_store]
    exact congrArg UInt8.toUInt32 (rep _ size)
  let next := LaneLoad.result (XorIndex.indexed regs) (data (Wipe.base + offset lane))
  have prepared : Ready next top (offset lane) := ⟨stack, base, shift⟩
  obtain ⟨loaded, arena, values, same⟩ := LaneDispatch.refines layout runtime permits apart
    slots.2.2 input represented lane active prepared stored
  exact ⟨_, (RV32Memory.run_append ran 95).trans loaded, rfl, arena, values, same,
    rfl, rfl, rfl, rfl, rfl, shift, congrArg (· + 1) shift⟩

def Live (profile : ShortAbsorb.Profile) (regs : Frame.Regs) (top : UInt32) : Prop :=
  regs 2 = top ∧ regs 21 = profile.src.off ∧ regs 22 = profile.src.len ∧ regs 25 = 0 ∧ regs 19 = 1 ∧
  regs 27 = 0 ∧ regs 18 = 1 ∧ regs 26 = 2 ∧ regs 20 = 3 ∧ regs 23 = 4 ∧
  regs 8 = 6 ∧ regs 24 = 7

theorem after (regs : Frame.Regs) (bytes : UInt32 → UInt8) :
    let final := registers bytes (masked regs) 0x6006414a parts
    final 2 = regs 2 ∧ final 21 = regs 21 ∧ final 22 = regs 22 ∧ final 25 = regs 25 ∧
    final 19 = (regs 18 &&& 255) ∧ final 27 = regs 27 ∧ final 18 = regs 27 + 1 ∧
    final 26 = regs 27 + 2 ∧ final 20 = regs 27 + 3 ∧ final 23 = regs 27 + 4 ∧
    final 8 = regs 27 + 6 ∧ final 24 = regs 27 + 7 := by
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem live {profile : ShortAbsorb.Profile} {regs : Frame.Regs} {outputRegion : LeanKey.Fast.Region} {input : Buf}
    {final : RV32Memory.Machine} (loaded : LoadedLane profile regs outputRegion input final) :
    Live profile final.cpu.regs (sp regs) := by
  obtain ⟨_, _, _, _, initial, first, last, _⟩ := loaded
  obtain ⟨ready, _⟩ := LaneDispatch.start first
  obtain ⟨_, _, _, prior, indexed, next, _⟩ := first
  obtain ⟨_, _, _, _, _, before, atXor, index, _⟩ := indexed
  obtain ⟨_, src, len, _, fin, base, _⟩ := atXor.2.1
  obtain ⟨top, _, lane⟩ := ready
  obtain ⟨stack, off, size, pos, mask, zero, one, two, three, four, six, seven⟩ :=
    after initial.cpu.regs (bytes (state input) 0)
  have flag : initial.cpu.regs 18 = 1 := by rw [next, index]; exact fin
  rw [last]
  unfold Live
  rw [stack, off, size, pos, mask, zero, one, two, three, four, six, seven, top, flag, lane]
  rw [next, index]
  exact ⟨rfl, src, len, base, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

end LeanKey.Machine.StateRead

#print axioms LeanKey.Machine.StateRead.refines
#print axioms LeanKey.Machine.StateRead.after
#print axioms LeanKey.Machine.StateRead.live
