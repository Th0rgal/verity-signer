import verification.RV32BoxCall

set_option autoImplicit false

namespace LeanKey.Machine.CopyBlock

open LeanNative LeanNative.RV32Leaf

def start (index : Nat) : UInt32 := 0x60065aa6 + UInt32.ofNat (32 * index)

def Call (fetch : Fetch) (pc : UInt32) : Prop :=
  let upper : UInt32 := if pc < 0x60065c44 then 0xffffd000 else 0xffffc000
  BoxCall.Code fetch pc upper (Wipe.boxPC - (pc + 4 + upper))

instance (fetch : Fetch) (pc : UInt32) : Decidable (Call fetch pc) := by
  unfold Call; infer_instance

def Block (fetch : Fetch) (pc next src dst : UInt32) : Prop :=
  fetchInst fetch pc = none ∧ RV32Memory.storeAt fetch pc = none ∧
  RV32Memory.stackAt fetch pc = none ∧ RV32Memory.loadAt fetch pc = some ⟨8, 9, src⟩ ∧
  Call fetch (pc + 4) ∧ fetchInst fetch (pc + 4 + 12) = none ∧
  RV32Memory.storeAt fetch (pc + 4 + 12) = some ⟨8, 9, dst⟩ ∧
  Call fetch (pc + 4 + 12 + 4) ∧ pc + 4 + 12 + 4 + 12 = next

instance (fetch : Fetch) (pc next src dst : UInt32) : Decidable (Block fetch pc next src dst) := by
  unfold Block; infer_instance

abbrev Code (fetch : Fetch) (index : Nat) :=
  Block fetch (start index) (start (index + 1)) (432 + UInt32.ofNat index) (700 + UInt32.ofNat index)

set_option maxHeartbeats 1200000 in
theorem run {fetch : Fetch} {pc next src dst : UInt32} (code : Block fetch pc next src dst)
    (runtime : Loaded fetch Wipe.boxPC Wipe.boxBytes) (regs : Reg → UInt32)
    (data : RV32Memory.Bytes) (allowed : RV32Memory.Writable) (ptr : regs 8 = Wipe.base)
    (read : allowed (Wipe.base + src) = true) (write : allowed (Wipe.base + dst) = true) :
    ∃ final, RV32Memory.run fetch allowed 18 ⟨⟨pc, regs⟩, data⟩ =
      some ⟨⟨next, final⟩, RV32Memory.put data (Wipe.base + dst) (data (Wipe.base + src))⟩ ∧
      Preserved regs final ∧ final 8 = Wipe.base := by
  obtain ⟨nr, ns, nt, load, first, nr', store, second, endPC⟩ := code
  unfold Call at first second
  dsimp only at first second
  subst next
  rw [RV32Memory.load_next ⟨8, 9, src⟩ nr ns nt load (by
    simpa [RV32Memory.Load.address, State.read, ptr] using read)]
  let loaded := (RV32Memory.readByte ⟨⟨pc, regs⟩, data⟩ ⟨8, 9, src⟩).cpu.regs
  change ∃ final, RV32Memory.run fetch allowed (8 + 9) ⟨⟨pc + 4, loaded⟩, data⟩ = _ ∧ _
  rw [RV32Memory.run_append (RV32Memory.lift_run (BoxCall.call runtime first _) allowed _) 9]
  rw [RV32Memory.store_next ⟨8, 9, dst⟩ nr' store (by
    change allowed (regs 8 + dst) = true; rw [ptr]; exact write)]
  let middle := Wipe.called loaded (pc + 4 + 12)
  have value : (middle 9).toUInt8 = data (Wipe.base + src) := by
    change (data (regs 8 + src)).toUInt32.toUInt8 = _
    rw [ptr]; simp
  refine ⟨Wipe.called middle (pc + 4 + 12 + 4 + 12), ?_, ?_, ?_⟩
  · change RV32Memory.run fetch allowed 8 ⟨⟨pc + 4 + 12 + 4, middle⟩,
      RV32Memory.put data (regs 8 + dst) (middle 9).toUInt8⟩ = _
    rw [value, ptr]
    exact RV32Memory.lift_run (BoxCall.call runtime second middle) allowed _
  · provePreserved
  · exact ptr

end LeanKey.Machine.CopyBlock

#print axioms LeanKey.Machine.CopyBlock.run
