import verification.RV32WholeSlots
import verification.RV32XorValue

set_option autoImplicit false

namespace LeanKey.Machine.WholeXor

open LeanNative LeanNative.RV32Leaf LeanNative.RV32Block LeanKey.Fast

def reload : List Assignment := [⟨25, .reload 116⟩]

def Code (fetch : Fetch) := check fetch 0x60064680 reload = true ∧
  fetchInst fetch 0x60064682 = some (.jump 4)

instance (fetch) : Decidable (Code fetch) := by unfold Code; infer_instance

def restored (regs : Frame.Regs) (data : RV32Memory.Bytes) :=
  reload.foldl (update (fun off => RV32Word.load data (regs 2 + off))) regs

theorem run {fetch : Fetch} (code : Code fetch) (xorCode : LaneXor.Code fetch)
    (regs : Frame.Regs) (data : RV32Memory.Bytes) (stack : regs 2 = 0x611ffe80) :
    RV32Memory.run fetch Frame.sampleRam 26 ⟨⟨0x60064680, regs⟩, data⟩ =
      some ⟨⟨0x600646ba, LaneXor.result (restored regs data) data⟩, data⟩ := by
  have load := validate (regs := regs) (allowed := Frame.sampleRam) code.1
    (by rw [stack]; simp only [reload, Permits, and_true]; decide +kernel) data
  rw [show finish 0x60064680 reload = 0x60064682 by decide +kernel] at load
  have top : restored regs data 2 = 0x611ffe80 := stack
  have step := validate (regs := restored regs data) (allowed := Frame.sampleRam) xorCode.2
    (by rw [top]; simp only [LaneXor.block, Permits, true_and, and_true]; decide +kernel) data
  rw [show finish 0x60064686 LaneXor.block = 0x600646ba by decide +kernel] at step
  refine (RV32Memory.run_append load 25).trans ?_
  rw [RV32Memory.reg_next (.jump 4) code.2]
  exact step

theorem computed {block : Fin 5} {regs : Frame.Regs} {data : RV32Memory.Bytes} {buf : Buf}
    (values : LanePack.Values data (regs 2) buf 0)
    (joined : PackValue.joined regs = lw buf LeafFinal.src 1 false (WholeRead.offset block) 0) :
    let out := LaneXor.result (restored regs data) data
    LaneXor.pair (out 8) (out 22) = ld buf 0 (by decide) ^^^
      lw buf LeafFinal.src 1 false (WholeRead.offset block) 0 := by
  have state := LanePack.roundtrip (by decide) values
  obtain ⟨v0, v1, v2, v3, v4, v5, v6, v7⟩ := values
  rw [← joined, ← state]
  exact XorValue.computed (restored regs data) (fun off => RV32Word.load data (regs 2 + off))
    _ _ _ _ _ _ _ _ v0 v1 v2 v3 v4 v5 v6 v7

end LeanKey.Machine.WholeXor

#print axioms LeanKey.Machine.WholeXor.run
#print axioms LeanKey.Machine.WholeXor.computed
