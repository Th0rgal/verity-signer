import verification.RV32PadHead
import verification.RV32PaddingIndex

set_option autoImplicit false

namespace LeanKey.Machine.PadValue

open LeanNative LeanNative.RV32Leaf LeanKey.Fast LeanKey.Upstream _root_.Spec.Fast LaneDispatch

theorem low (byte : UInt8) : byte.toUInt32 &&& 255 = byte.toUInt32 := by
  exact (by decide : ∀ value : UInt8, value.toUInt32 &&& 255 = value.toUInt32) byte

theorem refines (regs : Frame.Regs) (data : RV32Memory.Bytes) (input : Buf) (region : Region)
    (tag : UInt8) (base lane : UInt32) (index : regs 27 = base + 8 * lane)
    (size : RV32Word.load data (regs 2 + 120) = region.len)
    (domain : RV32Word.load data (regs 2 + 48) = tag.toUInt32)
    (raw : regs 21 = (rdz input region (base + 8 * lane)).toUInt32) :
    PadHead.registers regs data 11 = (inB input region tag true base (8 * lane)).toUInt32 := by
  change (regs 21 ^^^ Padding.domain (regs 27) (RV32Word.load data (regs 2 + 120))
    (RV32Word.load data (regs 2 + 48))) &&& 255 = _
  have interior := Padding.interior input region tag base lane 0 (by decide)
  simp only [UInt32.add_zero] at interior
  rw [index, size, domain, raw, interior, low]

def Ready (profile : ShortAbsorb.Profile) (regs : Frame.Regs) (outputRegion : LeanKey.Fast.Region) (input : Buf)
    (final : RV32Memory.Machine) : Prop :=
  final.cpu.pc = 0x600644ac ∧
  final.cpu.regs 11 = (inB (state input) profile.src profile.tag true 0 0).toUInt32 ∧
  ∃ mid, EightBytes.Read profile regs outputRegion input mid ∧ final.data = mid.data ∧
    final.cpu.regs = PadHead.registers mid.cpu.regs mid.data

theorem advance {profile : ShortAbsorb.Profile} {fetch : Fetch} (code : PadHead.Code fetch)
    {allowed : RV32Memory.Writable} {regs : Frame.Regs} (stack : EightBytes.Stack allowed regs)
    {outputRegion : LeanKey.Fast.Region} {input : Buf} {mid : RV32Memory.Machine}
    (read : EightBytes.Read profile regs outputRegion input mid) :
    ∃ final, RV32Memory.run fetch allowed 8 mid = some final ∧ Ready profile regs outputRegion input final := by
  obtain ⟨index, size⟩ := PaddingIndex.live read
  have witness := read
  obtain ⟨pc, _, _, first, _, _, _, _, _, _, _, top, _⟩ := read
  have step := PadHead.run code allowed mid.cpu.regs mid.data
    (by rw [top]; exact stack.seventh.2.1)
    (by rw [top]; exact stack.prior.prior.prior.prior.prior.first.inner.2.1)
  rw [← pc] at step
  refine ⟨_, step, rfl, ?_, mid, witness, rfl, rfl⟩
  change (mid.cpu.regs 21 ^^^ Padding.domain (mid.cpu.regs 27)
    (RV32Word.load mid.data (mid.cpu.regs 2 + 120)) (RV32Word.load mid.data (mid.cpu.regs 2 + 48)))
    &&& 255 = _
  rw [index, top, size, first]
  simp only [Padding.domain, Op.eval, UInt32.zero_xor, show (0 : UInt32) < profile.src.len by cases profile <;> decide,
    ite_true, show (1 + 0xffffffff : UInt32) = 0 from rfl, UInt32.zero_and, UInt32.xor_zero, low]

end LeanKey.Machine.PadValue

#print axioms LeanKey.Machine.PadValue.low
#print axioms LeanKey.Machine.PadValue.refines
#print axioms LeanKey.Machine.PadValue.advance
