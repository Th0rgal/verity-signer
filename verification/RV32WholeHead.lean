import verification.RV32WholeState
import verification.RV32WholeRead

set_option autoImplicit false

namespace LeanKey.Machine.WholeHead

open LeanNative LeanNative.RV32Leaf LeanNative.RV32Memory LeanKey.Fast

def Code (fetch : Fetch) := fetchInst fetch 0x600642cc = some (.branch false 27 22 0x28a)

instance (fetch) : Decidable (Code fetch) := by unfold Code; infer_instance

structure Live (block : Fin 5) (top : UInt32) (live : Frame.Regs) : Prop where
  stack : live 2 = top
  region : live 21 = LeafFinal.src.off
  len : live 22 = LeafFinal.src.len
  offset : live 25 = WholeRead.offset block
  flag : live 19 = 0
  lane : live 27 = 0
  one : live 18 = 1
  two : live 26 = 2
  three : live 20 = 3
  four : live 23 = 4

theorem flow {regs : Frame.Regs} {block : Fin 5} (args : WholeCall.Args regs (WholeRead.offset block))
    (buf : Buf) : Live block (XorFrame.sp regs) (WholeState.registers regs buf) := by
  obtain ⟨_, src, len, _, fin, base, _, lane⟩ := args
  let first := WholeState.firstRegs regs buf
  obtain ⟨sp, off, count, pos, mask, zero, one, two, three, four, _, _⟩ :=
    StateRead.after first (LaneDispatch.bytes buf 0)
  have flag : first 18 = 0 := fin
  have idx : first 27 = 0 := by
    change regs 16 <<< 3 = 0
    rw [lane]; rfl
  rw [flag] at mask
  rw [idx] at one two three four
  exact ⟨sp, off.trans src, count.trans len, pos.trans base, mask, zero.trans idx, one, two, three, four⟩

def registers (live : Frame.Regs) (data : RV32Memory.Bytes) :=
  RegionRead.result (InputGate.registers live) (InputGate.saved live data) (0x600642d0 + 14) 27 27 27

theorem run {fetch : Fetch} (gate : InputGate.Code fetch) (code : Code fetch) (load : WholeRead.Code fetch 0)
    (runtime : Loaded fetch Wipe.boxPC Wipe.boxBytes) {allowed : Writable} (permits : Wipe.Permits allowed)
    {top : UInt32} (access : InputGate.Access allowed top) (apart : LaneSweep.Apart top)
    {live : Frame.Regs} {block : Fin 5} (ready : Live block top live) {data : RV32Memory.Bytes} {buf : Buf}
    (rep : Frame.Represents data buf) (values : LanePack.Values data top buf 0) :
    let output := InputGate.saved live data
    RV32Memory.run fetch allowed 22 ⟨⟨0x60064212, live⟩, data⟩ = some ⟨⟨0x600642f4, registers live data⟩, output⟩ ∧
      Frame.Represents output buf ∧ LanePack.Values output top buf 0 ∧
      registers live data 27 = (rdz buf LeafFinal.src (WholeRead.offset block)).toUInt32 := by
  have start := InputGate.test gate allowed live (ready.stack.symm ▸ access) data
  rw [ite_eq_left ready.flag] at start
  have same := InputDispatch.saved_rep live (ready.stack.symm ▸ apart) rep
  have slots := InputSlots.values live data buf 0 (ready.stack.symm ▸ values)
  rw [ready.stack] at slots
  have ptr : InputGate.registers live 27 = WholeRead.offset block := by
    change live 27 + live 25 = _
    rw [ready.lane, ready.offset, UInt32.zero_add]
  have inside : InputGate.registers live 27 < InputGate.registers live 22 := by
    rw [ptr]; change _ < live 22
    rw [ready.len]; simpa using WholeRead.inside block 0
  have branch : RV32Leaf.run fetch 1 ⟨0x600642cc, InputGate.registers live⟩ =
      some ⟨0x600642d0, InputGate.registers live⟩ := by
    unfold Code at code
    rw [run_next code]
    simp [RV32Leaf.run, execute, State.read, inside]
  obtain ⟨read, byte⟩ := WholeRead.read load runtime permits (InputGate.registers live) same block ready.region
    (by change InputGate.registers live 27 = WholeRead.offset block + 0; rw [ptr, UInt32.add_zero])
  have prior := (RV32Memory.run_append start 1).trans (lift_run branch allowed _)
  refine ⟨(RV32Memory.run_append prior 15).trans read, same, slots, ?_⟩
  change registers live data 27 = (rdz buf LeafFinal.src (WholeRead.offset block + 0)).toUInt32 at byte
  rw [UInt32.add_zero] at byte; exact byte

structure Read (block : Fin 5) (origin : Machine) (buf : Buf) (final : Machine) : Prop where
  pc : final.cpu.pc = 0x600642f4
  rep : Frame.Represents final.data buf
  values : LanePack.Values final.data (XorFrame.sp origin.cpu.regs) buf 0
  byte : final.cpu.regs 27 = (rdz buf LeafFinal.src (WholeRead.offset block)).toUInt32
  regs : final.cpu.regs = registers (WholeState.registers origin.cpu.regs buf)
    (WholeState.saved origin.cpu.regs origin.data buf)
  mem : final.data = InputGate.saved (WholeState.registers origin.cpu.regs buf)
    (WholeState.saved origin.cpu.regs origin.data buf)

theorem advance {fetch : Fetch} (state : WholeState.Code fetch) (gate : InputGate.Code fetch)
    (code : Code fetch) (load : WholeRead.Code fetch 0) (runtime : Loaded fetch Wipe.boxPC Wipe.boxBytes)
    {block : Fin 5} {origin : Machine} {buf : Buf} (pc : origin.cpu.pc = 0x600640ee)
    (args : WholeCall.Args origin.cpu.regs (WholeRead.offset block)) (stack : origin.cpu.regs 2 = 0x611fff30)
    (rep : Frame.Represents origin.data buf) :
    ∃ final, RV32Memory.run fetch Frame.sampleRam 157 origin = some final ∧ Read block origin buf final := by
  have position : XorFrame.sp origin.cpu.regs = 0x611ffe80 := by rw [XorFrame.sp, stack]; rfl
  have space : FirstLane.Space Frame.sampleRam origin.cpu.regs := by
    unfold FirstLane.Space XorFrame.Accessible
    rw [position]
    refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
    intro off small
    rw [UInt32.le_iff_toNat_le, UInt32.toNat_add]
    change off.toNat < 176 at small
    simp only [Wipe.limit, UInt32.reduceToNat]; omega
  have safe : ∀ part ∈ LaneSweep.parts, LaneSweep.Safe Frame.sampleRam (XorFrame.sp origin.cpu.regs) part := by
    rw [position]; simp only [LaneSweep.parts, List.forall_mem_cons]; decide +kernel
  have access : InputGate.Access Frame.sampleRam (XorFrame.sp origin.cpu.regs) := by
    rw [position]; unfold InputGate.Access; decide +kernel
  have permits := Frame.stack_witness.2.2.1
  obtain ⟨start, represented, packed, _⟩ := WholeState.run state runtime permits origin.cpu.regs origin.data buf
    rep args.2.2.2.2.2.2.1 args.2.2.2.2.2.2.2 space safe
  rw [← pc] at start
  obtain ⟨body, same, values, byte⟩ := run gate code load runtime permits access space.2.2.2.2.2
    (flow args buf) represented packed
  exact ⟨_, (RV32Memory.run_append start 22).trans body, rfl, same, values, byte, rfl, rfl⟩

def Reached (regs : Frame.Regs) (input : Buf) (final : Machine) :=
  ∃ origin caller, WholeCall.Ready regs input origin ∧ LeafFinal.Entered regs input caller ∧
    origin.data = SpongeClear.cleared caller.cpu.regs caller.data ∧
    Read 0 origin (zeroF (LaneResume.snapshot caller.data) 0) final

theorem first {fetch : Fetch} (state : WholeState.Code fetch) (gate : InputGate.Code fetch)
    (code : Code fetch) (load : WholeRead.Code fetch 0) (runtime : Loaded fetch Wipe.boxPC Wipe.boxBytes)
    {regs input origin} (ready : WholeCall.Ready regs input origin) :
    ∃ final, RV32Memory.run fetch Frame.sampleRam 157 origin = some final ∧ Reached regs input final := by
  obtain ⟨caller, entry, rep, mem, _⟩ := ready.origin
  obtain ⟨final, ran, read⟩ := advance state gate code load runtime (block := 0) ready.pc ready.args ready.stack rep
  exact ⟨final, ran, origin, caller, ready, entry, mem, read⟩

end LeanKey.Machine.WholeHead

#print axioms LeanKey.Machine.WholeHead.flow
#print axioms LeanKey.Machine.WholeHead.run
#print axioms LeanKey.Machine.WholeHead.advance
#print axioms LeanKey.Machine.WholeHead.first
