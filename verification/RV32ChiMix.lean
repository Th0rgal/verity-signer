import verification.RV32ChiEntry
import verification.RV32ChiCurrent
import verification.RV32ChiNeighbors

set_option autoImplicit false

namespace LeanKey.Machine.ChiMix

open LeanNative LeanNative.RV32Leaf LeanKey.Fast RhoPointers ChiEntry RoundsStack

def Ready (top : UInt32) (index : Lane) (buf : Buf) (state : RV32Memory.Machine) :=
  let live := state.cpu.regs
  let word := fun off => RV32Word.load state.data (top + off)
  state.cpu.pc = 0x60063ce0 ∧ live 2 = top ∧ live 9 = lane index ∧ live 19 = ptr index ∧
  live 23 = lane index + 27 ∧
  (((live 23 + live 25) <<< 3) + live 24) - 8 = Wipe.base + 8 * neighbor index 1 ∧
  live 24 + ((word 352 + live 23) <<< 3) = Wipe.base + 8 * neighbor index 2 ∧
  LaneXor.pair (word 360) (word 356) = ld buf (25 + lane index) (bounds index).1 ∧
  word 364 = lane index + 1 ∧ word 368 = lane index + 2 ∧
  RoundState.Pointers top state.data ∧ Frame.Represents state.data buf

def Output (top : UInt32) (index : Lane) (buf : Buf) (state : RV32Memory.Machine) :=
  let live := state.cpu.regs
  let word := fun off => RV32Word.load state.data (top + off)
  state.cpu.pc = 0x60063e64 ∧ live 2 = top ∧ live 19 = ptr index ∧ live 22 = lane index + 1 ∧
  live 23 = lane index + 27 ∧ live 24 = Wipe.base ∧
  LaneXor.pair (live 9) (live 8) = ChiEntry.value buf index ∧
  word 364 = lane index + 1 ∧ word 368 = lane index + 2 ∧
  RoundState.Pointers top state.data ∧ Frame.Represents state.data buf

private theorem byteBounds (n : UInt32) (fits : n < 50) (j : UInt32) (small : j < 8) :
    Wipe.base ≤ Wipe.base + (8 * n + j) ∧ Wipe.base + (8 * n + j) < Wipe.limit := by
  change n.toNat < 50 at fits
  change j.toNat < 8 at small
  rw [UInt32.le_iff_toNat_le, UInt32.lt_iff_toNat_lt]
  simp only [UInt32.toNat_add, UInt32.toNat_mul]
  change 1627389952 ≤ (1627389952 + ((8 * n.toNat % 4294967296 + j.toNat) % 4294967296)) % 4294967296 ∧ (1627389952 + ((8 * n.toNat % 4294967296 + j.toNat) % 4294967296))
    % 4294967296 < 1627455488
  constructor <;> omega

theorem run {fetch : Fetch} (left : ChiLeft.Code fetch) (code : ChiCurrent.Code fetch)
    (right : ChiRight.Code fetch) (runtime : Loaded fetch Wipe.boxPC Wipe.boxBytes)
    {allowed : RV32Memory.Writable} (arena : Wipe.Permits allowed) {regs : Frame.Regs}
    (stack : Stack allowed regs) {index : Lane} {buf : Buf} {state : RV32Memory.Machine}
    (ready : Ready (sp regs) index buf state) :
    ∃ final, RV32Memory.run fetch allowed 190 state = some final ∧
      Output (sp regs) index buf final ∧ Kept (sp regs) state.data final.data := by
  obtain ⟨⟨pc, live⟩, data⟩ := state
  obtain ⟨rfl, top, counter, pointer, count, addr1, addr2, current, s364, s368, slots, rep⟩ := ready
  dsimp only at top counter pointer count addr1 addr2 current s364 s368 slots rep
  let first := 8 * neighbor index 1
  let second := 8 * neighbor index 2
  have addr2' : live 24 + ((RV32Word.load data (live 2 + 352) + live 23) <<< 3) =
      Wipe.base + second := by rw [top]; exact addr2
  have permitted (n j : UInt32) (hn : n < 50) (hj : j < 8) :=
    arena _ (byteBounds n hn j hj).1 (byteBounds n hn j hj).2
  have leftAccess := ChiNeighbors.leftAccess live data first second addr1 addr2'
    (fun j => permitted _ _ (bounds index).2.1 (by change j.val % 4294967296 < 8; omega))
    (by simpa only [UInt32.add_zero] using permitted _ 0 (bounds index).2.2 (by decide))
    (by rw [top]; exact stack.words 88)
  have firstRun := ChiLeft.run left runtime live data leftAccess
  have leftOut := ChiNeighbors.left live data first second addr1 addr2'
  generalize ChiLeft.registers live data = mid at firstRun leftOut
  obtain ⟨high, low, byte, addr, x18, x9, x19, x2⟩ := leftOut
  have midTop := x2.trans top
  let saved := RV32Word.store data (sp regs + 352) (mid 10)
  have store := ChiCurrent.spill code.2.2 mid data (allowed := allowed)
    (by rw [midTop]; exact stack.words 88)
  rw [midTop] at store
  have kept : Kept (sp regs) data saved := keepStore _ _ 352 _ (by decide) (by decide)
  have intact : Frame.Represents saved buf := by
    intro pos fits
    exact (unchanged stack.apart (by decide) (Frame.arena_bound pos fits) data (mid 10)).trans (rep pos fits)
  have b0 : mid 20 = (ThetaParity.bytes saved second).toUInt32 := by
    rw [byte]
    exact congrArg UInt8.toUInt32 (unchanged stack.apart (by decide)
      (by simpa only [UInt32.add_zero] using (byteBounds _ (bounds index).2.2 0 (by decide)).2)
      data (mid 10)).symm
  have rightAccess := ChiNeighbors.rightAccess mid saved second addr
    (fun j => permitted _ _ (bounds index).2.2 (by
      change ((j.val + 1) % 4294967296) < 8
      omega))
    (by rw [midTop]; exact stack.words 94) (by rw [midTop]; exact stack.words 88)
    (by rw [midTop]; exact stack.words 89) (by rw [midTop]; exact stack.words 90)
  have lastRun := ChiRight.run right runtime mid saved rightAccess
  have rightOut := ChiNeighbors.right mid saved second addr b0
  generalize ChiRight.registers mid saved = final at lastRun rightOut
  obtain ⟨_, mixLo, mixHi, next, count', ptr', top', base⟩ := rightOut
  have both := (RV32Memory.run_append firstRun 1).trans store
  refine ⟨_, (RV32Memory.run_append both 86).trans lastRun, ?_, kept⟩
  have slot (off : UInt32) (apart : ∀ i j : Fin 4, XorFrame.byteOffset off i ≠ XorFrame.byteOffset 352 j) :
      RV32Word.load saved (sp regs + off) = RV32Word.load data (sp regs + off) :=
    XorFrame.load_other _ _ _ _ _ apart
  have finalSlots : RoundState.Pointers (sp regs) saved :=
    ⟨(kept 20 (by decide)).trans slots.1, (kept 24 (by decide)).trans slots.2.1,
     (kept 372 (by decide)).trans slots.2.2.1, (kept 376 (by decide)).trans slots.2.2.2⟩
  refine ⟨rfl, top'.trans midTop, ptr'.trans (x19.trans pointer), ?_, count'.trans (x18.trans count),
    ?_, ?_, (slot 364 (by decide)).trans s364, (slot 368 (by decide)).trans s368, finalSlots, intact⟩
  · change final 22 = _
    rw [next, x9, counter]
  · change final 24 = _
    rw [base, midTop]; exact finalSlots.2.2.2
  · change LaneXor.pair (final 9) (final 8) = _
    dsimp only at mixLo mixHi
    rw [mixLo, mixHi, midTop, low, slot 360 (by decide), slot 356 (by decide),
      show RV32Word.load saved (sp regs + 352) = mid 10 from RV32Word.load_store .., high,
      ChiValue.chi, current, ChiValue.load rep _ (bounds index).2.1,
      ChiValue.load intact _ (bounds index).2.2]
    rfl

end LeanKey.Machine.ChiMix

#print axioms LeanKey.Machine.ChiMix.run
