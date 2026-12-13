import verification.RV32LoopCombined
import verification.RV32LoopStores
import verification.RV32LoopStoreValue
import verification.RV32LoopNext

set_option autoImplicit false

namespace LeanKey.Machine.LoopWrite

open LeanNative LeanNative.RV32Leaf LeanKey.Fast LaneDispatch

def updateLane (profile : ShortAbsorb.Profile) (input : Buf) (lane : UInt32) (active : lane < 17) :=
  let bound := UInt32.lt_trans active (by decide : (17 : UInt32) < 50)
  st input lane (ld input lane bound ^^^ lw input profile.src profile.tag true 0 lane) bound

theorem addresses (data : RV32Memory.Bytes) (lane low high : UInt32) :
    LoopStores.written data (LoopWindow.lastAddr lane) low high =
      LoopStoreValue.written data lane low high := by
  simp only [LoopStores.written, LoopWindow.address]
  rfl

theorem advance {profile : ShortAbsorb.Profile} {fetch : Fetch} (code : LoopStores.Code fetch)
    (runtime : Loaded fetch Wipe.boxPC Wipe.boxBytes) {allowed : RV32Memory.Writable}
    (permits : Wipe.Permits allowed) {top lane : UInt32} (apart : LaneSweep.Apart top)
    {input : Buf} {mid : RV32Memory.Machine} (computed : LoopCombined.Computed profile top lane input mid)
    (active : lane < 17) :
    ∃ final, RV32Memory.run fetch allowed 78 mid = some final ∧
      LoopNext.Ready profile top lane (updateLane profile input lane active) final ∧ LoopFrame.Kept top mid.data final.data := by
  obtain ⟨_, pc, rep, value, prior, live, stack, data, regs⟩ := computed
  have kept (reg : Reg) (which : reg = 2 ∨ reg = 18 ∨ reg = 19 ∨ reg = 20 ∨ reg = 21 ∨ reg = 27) :
      mid.cpu.regs reg = prior.cpu.regs reg := by
    rw [regs]
    rcases which with rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp [LoopXor.result, LoopXor.block, LoopPack.result, LoopPack.block, LoopPack.lower,
        LoopPack.upper, LoopPack.last, RV32Block.update]
  have ptr := (kept 19 (by decide)).trans live.x19
  have ran := LoopStores.run code runtime allowed mid.cpu.regs mid.data (by
    intro pos
    have small : UInt32.ofNat pos.val < 8 := by
      rw [UInt32.lt_iff_toNat_lt, UInt32.toNat_ofNat']; change pos.val % 4294967296 < 8; omega
    rw [ptr]; exact (LoopWindow.read permits rep active small).1)
  rw [← pc, ptr, addresses] at ran
  have same := LoopStoreValue.saved mid.data active (mid.cpu.regs 9) (mid.cpu.regs 8) apart
  have updated := LoopStoreValue.refines rep (UInt32.lt_trans active (by decide)) (mid.cpu.regs 9) (mid.cpu.regs 8)
  rw [value] at updated
  refine ⟨_, ran, ⟨rfl, updated, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, fun slot _ hi => same slot hi⟩
  · exact (kept 2 (by decide)).trans stack
  · rw [regs]
    change RV32Word.load prior.data (LoopPack.result prior.cpu.regs prior.data 2 + 104) = _
    rw [show LoopPack.result prior.cpu.regs prior.data 2 = top from stack]; exact live.slot104
  · exact (kept 18 (by decide)).trans live.x18
  · exact (kept 21 (by decide)).trans live.x21
  · exact (kept 20 (by decide)).trans live.x20
  · exact (kept 27 (by decide)).trans live.x27
  · simp (disch := decide) only [same]
    simp only [data, live.slot44, live.slot48, live.slot52, live.slot76,
      live.slot120, live.slot100, live.slot116, and_self]

end LeanKey.Machine.LoopWrite

#print axioms LeanKey.Machine.LoopWrite.addresses
#print axioms LeanKey.Machine.LoopWrite.advance
