import verification.RV32LoopEntry
import verification.RV32LoopReadStart

set_option autoImplicit false

namespace LeanKey.Machine.LoopWindow

open LeanNative LeanNative.RV32Leaf LeanKey.Fast LaneDispatch

def lastAddr (lane : UInt32) := Wipe.base + (8 * (lane - 1) + 15)

theorem address (lane pos : UInt32) :
    lastAddr lane + (pos - 7) = Wipe.base + UInt32.ofNat (8 * lane.toNat + pos.toNat) := by
  rw [lastAddr, UInt32.add_assoc, UInt32.ofNat_add, UInt32.ofNat_mul,
    UInt32.ofNat_toNat, UInt32.ofNat_toNat, UInt32.mul_sub, UInt32.mul_one]
  have shift : (15 : UInt32) + (pos - 7) = 8 + pos := by
    rw [UInt32.sub_eq_add_neg, UInt32.add_comm pos, ← UInt32.add_assoc]; rfl
  rw [UInt32.add_assoc, shift, ← UInt32.add_assoc (8 * lane - 8), UInt32.sub_add_cancel]
  rfl

theorem read {allowed : RV32Memory.Writable} (permits : Wipe.Permits allowed)
    {data : RV32Memory.Bytes} {input : Buf} (rep : Frame.Represents data input)
    {lane pos : UInt32} (active : lane < 17) (small : pos < 8) :
    let addr := lastAddr lane + (pos - 7)
    allowed addr = true ∧ addr < Wipe.limit ∧ data addr = bytes input lane pos := by
  have fits : 8 * lane.toNat + pos.toNat < arena := by
    change lane.toNat < 17 at active
    change pos.toNat < 8 at small
    change _ < 65536; omega
  have below := Frame.arena_bound _ fits
  dsimp only
  rw [address]
  refine ⟨permits _ ?_ below, below, rep _ fits⟩
  change 8 * lane.toNat + pos.toNat < 65536 at fits
  rw [UInt32.le_iff_toNat_le, UInt32.toNat_add, UInt32.toNat_ofNat']
  change 1627389952 ≤ (1627389952 + (8 * lane.toNat + pos.toNat) % 4294967296) % 4294967296
  omega

theorem access {allowed : RV32Memory.Writable} {regs : Frame.Regs}
    (stack : EightBytes.Stack allowed regs) : LoopReadStart.Access allowed (sp regs) :=
  ⟨stack.seventh.1, stack.prior.access.2.1, stack.eighth.2.1, stack.prior.prior.prior.prior.access.1,
    stack.prior.prior.prior.prior.prior.first.inner.2.2.1⟩

theorem openWindow {fetch : Fetch} (code : LoopReadStart.Code fetch)
    (runtime : Loaded fetch Wipe.boxPC Wipe.boxBytes) {allowed : RV32Memory.Writable}
    {top lane : UInt32} (access : LoopReadStart.Access allowed top) (apart : LaneSweep.Apart top)
    {input : Buf} {mid : RV32Memory.Machine} (pc : mid.cpu.pc = 0x60064942)
    (rep : Frame.Represents mid.data input) (stack : mid.cpu.regs 2 = top)
    (ptr : mid.cpu.regs 9 = lastAddr lane) (offset : RV32Word.load mid.data (top + 76) = 0) :
    let regs := LoopReadStart.registers mid.cpu.regs mid.data
    let data := LoopReadStart.saved mid.cpu.regs mid.data
    RV32Memory.run fetch allowed 14 mid = some ⟨⟨0x6006495c, regs⟩, data⟩ ∧
      Frame.Represents data input ∧ regs 2 = top ∧ regs 8 = 0 ∧ regs 19 = lastAddr lane := by
  have step := LoopReadStart.run code runtime allowed mid.cpu.regs mid.data (by rw [stack]; exact access)
  rw [← pc] at step
  refine ⟨step, ?_, stack, ?_, ?_⟩
  · intro pos fits
    simp (disch := decide) only [LoopReadStart.saved, stack,
      LaneSweep.unchanged apart _ (Frame.arena_bound pos fits), rep pos fits]
  · change RV32Word.load mid.data (mid.cpu.regs 2 + 76) = _
    rw [stack, offset]
  · change mid.cpu.regs 9 + RV32Word.load mid.data (mid.cpu.regs 2 + 76) = _
    rw [stack, offset, UInt32.add_zero]; exact ptr

theorem start {profile : ShortAbsorb.Profile} {fetch : Fetch} (code : LoopReadStart.Code fetch)
    (runtime : Loaded fetch Wipe.boxPC Wipe.boxBytes) {allowed : RV32Memory.Writable}
    {top lane : UInt32} (access : LoopReadStart.Access allowed top) (apart : LaneSweep.Apart top)
    {input : Buf} {mid : RV32Memory.Machine} (ready : LoopEntry.Ready profile top lane input mid) :
    let regs := LoopReadStart.registers mid.cpu.regs mid.data
    let data := LoopReadStart.saved mid.cpu.regs mid.data
    RV32Memory.run fetch allowed 14 mid = some ⟨⟨0x6006495c, regs⟩, data⟩ ∧
      Frame.Represents data input ∧ regs 2 = top ∧ regs 8 = 0 ∧ regs 19 = lastAddr lane := by
  obtain ⟨pc, rep, stack, ptr, _, _, _, _, _, _, _, _, _, _, offset, _⟩ := ready
  exact openWindow code runtime access apart pc rep stack ptr offset

theorem reversed_offset : lastAddr 16 + (0 - 7) = Wipe.base + 128 ∧
    lastAddr 16 + (0 + 7) ≠ Wipe.base + 128 := by decide

end LeanKey.Machine.LoopWindow

#print axioms LeanKey.Machine.LoopWindow.address
#print axioms LeanKey.Machine.LoopWindow.read
#print axioms LeanKey.Machine.LoopWindow.access
#print axioms LeanKey.Machine.LoopWindow.start
#print axioms LeanKey.Machine.LoopWindow.openWindow
#print axioms LeanKey.Machine.LoopWindow.reversed_offset
