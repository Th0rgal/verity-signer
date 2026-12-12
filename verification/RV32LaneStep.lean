import verification.RV32LaneSweep

set_option autoImplicit false

namespace LeanKey.Machine.LaneSweep

open LeanNative LeanNative.RV32Leaf LeanNative.RV32Memory

def Ready (regs : Reg → UInt32) (sp offset : UInt32) : Prop :=
  regs 2 = sp ∧ regs 9 = Wipe.base ∧ regs 27 = offset

def Reads (data : Bytes) (offset : UInt32) (bytes : UInt32 → UInt8) : Prop :=
  ∀ pos : UInt32, pos < 8 → data (Wipe.base + (offset + pos)) = bytes pos

def Bounds (offset : UInt32) : Prop :=
  ∀ pos : UInt32, pos < 8 → Wipe.base ≤ Wipe.base + (offset + pos) ∧
    Wipe.base + (offset + pos) < Wipe.limit

def updated (regs : Reg → UInt32) (pc : UInt32) (part : Part) (bytes : UInt32 → UInt8) :=
  LaneLoad.result (addressed (LaneAdvance.advanced regs pc part.dst part.delta) part) (bytes part.delta)

theorem prepared {allowed : Writable} {sp offset pc : UInt32} {part : Part}
    {regs : Reg → UInt32} (safe : Safe allowed sp part) (ready : Ready regs sp offset) :
    let mid := LaneAdvance.advanced regs pc part.dst part.delta
    Ready mid sp offset ∧ mid part.dst = offset + part.delta := by
  obtain ⟨_, ra, stack, base, a0, a1, index, _⟩ := safe
  obtain ⟨top, ptr, lane⟩ := ready
  simp [Ready, LaneAdvance.advanced, Wipe.called, top, ptr, lane, Ne.symm stack,
    Ne.symm base, Ne.symm index, ra, a0, a1]

theorem address {sp offset : UInt32} {part : Part} {regs : Reg → UInt32}
    (ready : Ready regs sp offset) (nz : part.dst ≠ 0) (value : regs part.dst = offset + part.delta) :
    addressed regs part 2 = sp ∧ addressed regs part part.src = Wipe.base + (offset + part.delta) ∧
    (part.last = false → Ready (addressed regs part) sp offset) := by
  obtain ⟨top, ptr, lane⟩ := ready
  cases last : part.last <;>
    simp [Ready, addressed, Part.add, Part.src, last, execute, Op.eval, State.write, State.read,
      nz, value, top, ptr, lane]

theorem one {fetch : Fetch} {pc sp offset : UInt32} {part : Part} {regs : Reg → UInt32}
    {data : Bytes} {bytes : UInt32 → UInt8} {allowed : Writable}
    (code : Code fetch pc part) (runtime : Loaded fetch Wipe.boxPC Wipe.boxBytes)
    (permits : Wipe.Permits allowed) (apart : Apart sp) (bounds : Bounds offset)
    (safe : Safe allowed sp part) (ready : Ready regs sp offset) (reads : Reads data offset bytes) :
    RV32Memory.run fetch allowed (count part) ⟨⟨pc, regs⟩, data⟩ = some
      ⟨⟨part.next pc, updated regs pc part bytes⟩, LaneSweep.write sp offset bytes data part⟩ ∧
    (part.last = false → Ready (updated regs pc part bytes) sp offset) := by
  let mid := LaneAdvance.advanced regs pc part.dst part.delta
  have original := safe
  obtain ⟨nz, _, _, _, _, _, _, small, _, pointer, value⟩ := safe
  obtain ⟨low, high⟩ := bounds _ small
  obtain ⟨stable, val⟩ := prepared (pc := pc) original ready
  obtain ⟨top, addr, keep⟩ := address stable nz val
  have access : Safe allowed (mid 2) part := by rw [show mid 2 = sp from stable.1]; exact original
  have first := RV32Memory.lift_run (LaneAdvance.run code.1 runtime regs nz) allowed data
  have spill := optional code allowed mid data access
  rw [show mid 2 = sp from stable.1, show mid part.dst = _ from val] at spill
  have before := (RV32Memory.run_append first _).trans spill
  have add := (RV32Memory.run_append before 1).trans
    (RV32Memory.lift_run (add_step code mid) allowed _)
  let spilled := extra data sp (offset + part.delta) part.spill
  have src : part.src ≠ 0 := by unfold Part.src; split <;> decide
  have loaded := LaneLoad.run code.2.2.2 (addressed mid part) spilled allowed src
    (by rw [addr]; exact permits _ low high) (by rw [top]; exact pointer.1)
    (by rw [top]; exact value.1) (by rw [top, addr]; exact apart_byte apart pointer.2 high)
  have byte : spilled (Wipe.base + (offset + part.delta)) = bytes part.delta :=
    (extra_below original apart _ _ _ high).trans (reads _ small)
  unfold LaneLoad.saved at loaded
  rw [addr, top, byte] at loaded
  have total := (RV32Memory.run_append add 3).trans loaded
  constructor
  · have cost : count part = 9 + (if part.spill.isSome then 1 else 0) + 1 + 3 := by
      unfold count; cases part.spill <;> rfl
    rw [cost]; exact total
  · intro last
    obtain ⟨stack, base, lane⟩ := keep last
    exact ⟨stack, base, lane⟩

def finish (pc : UInt32) : List Part → UInt32
  | [] => pc
  | part :: rest => finish (part.next pc) rest

def fuel : List Part → Nat
  | [] => 0
  | part :: rest => count part + fuel rest

def registers (bytes : UInt32 → UInt8) (regs : Reg → UInt32) (pc : UInt32) : List Part → Reg → UInt32
  | [] => regs
  | part :: rest => registers bytes (updated regs pc part bytes) (part.next pc) rest

theorem walk {fetch : Fetch} {pc sp offset : UInt32} {regs : Reg → UInt32}
    {data : Bytes} {bytes : UInt32 → UInt8} {allowed : Writable} (path : List Part)
    (code : check fetch pc path = true) (runtime : Loaded fetch Wipe.boxPC Wipe.boxBytes)
    (permits : Wipe.Permits allowed) (apart : Apart sp) (bounds : Bounds offset)
    (safe : ∀ part ∈ path, Safe allowed sp part) (ready : Ready regs sp offset)
    (reads : Reads data offset bytes) :
    RV32Memory.run fetch allowed (fuel path) ⟨⟨pc, regs⟩, data⟩ = some
      ⟨⟨finish pc path, registers bytes regs pc path⟩, path.foldl (LaneSweep.write sp offset bytes) data⟩ ∧
    ∀ addr, addr < Wipe.limit → path.foldl (LaneSweep.write sp offset bytes) data addr = data addr := by
  induction path generalizing pc regs data with
  | nil => exact ⟨rfl, fun _ _ => rfl⟩
  | cons part rest ih =>
    simp only [check, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at code
    obtain ⟨⟨block, last⟩, tail⟩ := code
    have access := safe part (by simp)
    obtain ⟨ran, next⟩ := one block runtime permits apart bounds access ready reads
    have same := write_below access apart data offset bytes
    cases rest with
    | nil =>
      rw [fuel, fuel, Nat.add_zero]
      exact ⟨ran, same⟩
    | cons head more =>
      have kept : Reads (LaneSweep.write sp offset bytes data part) offset bytes := by
        intro pos small
        rw [same _ (bounds pos small).2, reads pos small]
      obtain ⟨done, agree⟩ := ih tail (fun p mem => safe p (List.mem_cons_of_mem _ mem))
        (next last) kept
      exact ⟨(RV32Memory.run_append ran _).trans done,
        fun addr below => (agree addr below).trans (same addr below)⟩

def masked (regs : Reg → UInt32) := (execute ⟨0, regs⟩ (.aluImm .and 19 18 255)).regs

theorem sweep {fetch : Fetch} {sp offset : UInt32} {regs : Reg → UInt32}
    {data : Bytes} {bytes : UInt32 → UInt8} {allowed : Writable}
    (code : Layout fetch) (runtime : Loaded fetch Wipe.boxPC Wipe.boxBytes)
    (permits : Wipe.Permits allowed) (apart : Apart sp) (bounds : Bounds offset)
    (safe : ∀ part ∈ parts, Safe allowed sp part) (ready : Ready regs sp offset)
    (reads : Reads data offset bytes) :
    RV32Memory.run fetch allowed 95 ⟨⟨0x60064146, regs⟩, data⟩ = some
      ⟨⟨0x60064212, registers bytes (masked regs) 0x6006414a parts⟩,
        parts.foldl (LaneSweep.write sp offset bytes) data⟩ ∧
    ∀ addr, addr < Wipe.limit → parts.foldl (LaneSweep.write sp offset bytes) data addr = data addr := by
  have start : Ready (masked regs) sp offset := ⟨ready.1, ready.2.1, ready.2.2⟩
  obtain ⟨ran, kept⟩ := walk parts code.2 runtime permits apart bounds safe start reads
  refine ⟨?_, kept⟩
  rw [RV32Memory.reg_next (.aluImm .and 19 18 255) (by exact code.1)]
  exact ran

end LeanKey.Machine.LaneSweep

#print axioms LeanKey.Machine.LaneSweep.one
#print axioms LeanKey.Machine.LaneSweep.walk
#print axioms LeanKey.Machine.LaneSweep.sweep
