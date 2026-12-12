import verification.RV32LaneAdvance
import verification.RV32LaneLoad

set_option autoImplicit false

namespace LeanKey.Machine.LaneSweep

open LeanNative LeanNative.RV32Leaf LeanNative.RV32Memory

structure Part where
  dst : Reg
  delta : UInt32
  spill : Option UInt32
  pointer : UInt32
  value : UInt32
  last : Bool

def parts : List Part :=
  [⟨18, 1, none, 92, 56, false⟩, ⟨26, 2, none, 88, 44, false⟩,
   ⟨20, 3, none, 84, 40, false⟩, ⟨23, 4, none, 80, 36, false⟩,
   ⟨8, 5, some 108, 72, 32, false⟩, ⟨8, 6, some 104, 68, 28, false⟩,
   ⟨24, 7, some 112, 64, 24, true⟩]

def Part.addPC (part : Part) (pc : UInt32) := if part.spill.isSome then pc + 16 + 2 else pc + 16
def Part.loadPC (part : Part) (pc : UInt32) := part.addPC pc + (if part.last then 2 else 4)
def Part.next (part : Part) (pc : UInt32) := part.loadPC pc + 2 + 4 + 2
def Part.src (part : Part) : Reg := if part.last then 9 else 10
def Part.add (part : Part) : Inst :=
  if part.last then .compact .add 9 9 part.dst else .alu .add 10 9 part.dst

def WhenSpilled (slot : Option UInt32) (test : UInt32 → Prop) : Prop :=
  match slot with
  | none => True
  | some pos => test pos

instance (slot : Option UInt32) (test : UInt32 → Prop) [DecidablePred test] :
    Decidable (WhenSpilled slot test) := by cases slot <;> unfold WhenSpilled <;> infer_instance

def Code (fetch : Fetch) (pc : UInt32) (part : Part) : Prop :=
  LaneAdvance.Code fetch pc part.dst part.delta ∧
  WhenSpilled part.spill (fun slot => LaneLoad.Save fetch (pc + 16) part.dst slot) ∧
  fetchInst fetch (part.addPC pc) = some part.add ∧
  LaneLoad.Code fetch (part.loadPC pc) part.src part.pointer part.value

instance (fetch : Fetch) (pc : UInt32) (part : Part) : Decidable (Code fetch pc part) := by
  unfold Code LaneLoad.Save; infer_instance

def check (fetch : Fetch) (pc : UInt32) : List Part → Bool
  | [] => true
  | part :: rest => decide (Code fetch pc part) && (part.last == rest.isEmpty) &&
      check fetch (part.next pc) rest

def Layout (fetch : Fetch) : Prop :=
  fetchInst fetch 0x60064146 = some (.aluImm .and 19 18 255) ∧ check fetch 0x6006414a parts = true

instance (fetch : Fetch) : Decidable (Layout fetch) := by unfold Layout; infer_instance

def Slot (allowed : Writable) (sp offset : UInt32) : Prop :=
  wordAllowed allowed (sp + offset) = true ∧ offset ≤ 172

def Safe (allowed : Writable) (sp : UInt32) (part : Part) : Prop :=
  part.dst ≠ 0 ∧ part.dst ≠ 1 ∧ part.dst ≠ 2 ∧ part.dst ≠ 9 ∧ part.dst ≠ 10 ∧
  part.dst ≠ 11 ∧ part.dst ≠ 27 ∧ part.delta < 8 ∧
  WhenSpilled part.spill (Slot allowed sp) ∧
  Slot allowed sp part.pointer ∧ Slot allowed sp part.value

instance (allowed : Writable) (sp : UInt32) (part : Part) : Decidable (Safe allowed sp part) := by
  unfold Safe Slot; infer_instance

def Apart (sp : UInt32) : Prop := ∀ off : UInt32, off < 176 → Wipe.limit ≤ sp + off

theorem apart_byte {sp slot addr : UInt32} (apart : Apart sp) (small : slot ≤ 172)
    (below : addr < Wipe.limit) (off : UInt32) (hi : off < 4) : addr ≠ sp + slot + off := by
  rw [UInt32.add_assoc]
  have fits : slot + off < 176 := by
    rw [UInt32.lt_iff_toNat_lt, UInt32.toNat_add]
    change slot.toNat ≤ 172 at small
    change off.toNat < 4 at hi
    change (slot.toNat + off.toNat) % 4294967296 < 176
    omega
  intro same
  rw [same] at below
  exact UInt32.not_lt.mpr (apart _ fits) below

theorem unchanged {sp slot addr : UInt32} (apart : Apart sp) (small : slot ≤ 172)
    (below : addr < Wipe.limit) (data : Bytes) (value : UInt32) :
    RV32Word.store data (sp + slot) value addr = data addr := by
  apply RV32Word.store_other
  · simpa using apart_byte apart small below 0 (by decide)
  all_goals exact apart_byte apart small below _ (by decide)

def extra (data : Bytes) (sp offset : UInt32) : Option UInt32 → Bytes
  | none => data
  | some slot => RV32Word.store data (sp + slot) offset

def count (part : Part) := if part.spill.isSome then 14 else 13

def write (sp offset : UInt32) (bytes : UInt32 → UInt8) (data : Bytes) (part : Part) :=
  RV32Word.store (RV32Word.store (extra data sp (offset + part.delta) part.spill)
    (sp + part.pointer) (Wipe.base + (offset + part.delta)))
    (sp + part.value) (bytes part.delta).toUInt32

theorem extra_below {allowed : Writable} {sp : UInt32} {part : Part}
    (safe : Safe allowed sp part) (apart : Apart sp) (data : Bytes) (offset addr : UInt32)
    (below : addr < Wipe.limit) : extra data sp offset part.spill addr = data addr := by
  obtain ⟨_, _, _, _, _, _, _, _, access, _⟩ := safe
  cases option : part.spill with
  | none => rfl
  | some slot =>
    rw [option] at access
    exact unchanged apart (show Slot allowed sp slot from access).2 below data offset

theorem write_below {allowed : Writable} {sp : UInt32} {part : Part}
    (safe : Safe allowed sp part) (apart : Apart sp) (data : Bytes) (offset : UInt32)
    (bytes : UInt32 → UInt8) (addr : UInt32) (below : addr < Wipe.limit) :
    write sp offset bytes data part addr = data addr := by
  have original := safe
  obtain ⟨_, _, _, _, _, _, _, _, _, ptr, value⟩ := safe
  unfold write
  rw [unchanged apart value.2 below, unchanged apart ptr.2 below, extra_below original apart _ _ _ below]

theorem optional {fetch : Fetch} {pc : UInt32} {part : Part} (code : Code fetch pc part)
    (allowed : Writable) (regs : Reg → UInt32) (data : Bytes) (safe : Safe allowed (regs 2) part) :
    RV32Memory.run fetch allowed (if part.spill.isSome then 1 else 0) ⟨⟨pc + 16, regs⟩, data⟩ =
      some ⟨⟨part.addPC pc, regs⟩, extra data (regs 2) (regs part.dst) part.spill⟩ := by
  obtain ⟨nz, _, _, _, _, _, _, _, access, _⟩ := safe
  unfold Part.addPC
  cases option : part.spill with
  | none => rfl
  | some slot =>
    have saving := code.2.1
    rw [option] at saving access
    obtain ⟨nr, ns, st⟩ := (show LaneLoad.Save fetch (pc + 16) part.dst slot from saving)
    change RV32Memory.run fetch allowed 1 _ = _
    rw [RV32Memory.stack_next ⟨true, part.dst, slot⟩]
    case notReg => exact nr
    case notByte => exact ns
    case decoded => exact st
    case permitted => exact (show Slot allowed (regs 2) slot from access).1
    simp [RV32Memory.run, stackExec, StackOp.address, State.read, nz, extra]

def addressed (regs : Reg → UInt32) (part : Part) :=
  (execute ⟨0, regs⟩ part.add).regs

theorem add_step {fetch : Fetch} {pc : UInt32} {part : Part} (code : Code fetch pc part)
    (regs : Reg → UInt32) :
    RV32Leaf.run fetch 1 ⟨part.addPC pc, regs⟩ = some ⟨part.loadPC pc, addressed regs part⟩ := by
  rw [run_next (inst := part.add) (by exact code.2.2.1)]
  unfold Part.loadPC addressed Part.add
  cases part.last <;> rfl

end LeanKey.Machine.LaneSweep

#print axioms LeanKey.Machine.LaneSweep.unchanged
#print axioms LeanKey.Machine.LaneSweep.write_below
#print axioms LeanKey.Machine.LaneSweep.optional
#print axioms LeanKey.Machine.LaneSweep.add_step
