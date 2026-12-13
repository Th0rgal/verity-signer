import verification.RV32ExtendSeed
import verification.RV32ExtendPairs
import verification.RV32ExtendRound

set_option autoImplicit false
set_option maxRecDepth 3500

namespace LeanKey.Machine.ExtendStep

open LeanNative LeanNative.RV32Leaf LeanNative.RV32Memory LeanKey.Fast KeygenKeep ExtendRound

structure Code (fetch : Fetch) : Prop where
  seed : ExtendSeed.Code fetch
  addr : ∀ index, AddrCode fetch index
  pairs : ∀ index right pos, ExtendPairs.Code fetch index right pos
  hash : ∀ index, HashCode fetch index

def prepared (index : Fin 8) (buf : Buf) :=
  let buf := address buf 2 0 2 0 (11 + index.val.toUInt32) 0
  copy (copy buf 610 740 18) (3900 + 18 * index.val.toUInt32) 758 18

def dst := Region.mk' 610 18 (by decide) (by decide)

theorem links : ∀ index : Fin 8, addrLink index &&& 0xfffffffe = ExtendPairs.start index ∧
    ExtendPairs.stop index = hashPC index ∧ hashLink index &&& 0xfffffffe = hashLink index := by decide +kernel

structure Ready (index : Fin 8) (buf : Buf) (mid : Machine) : Prop where
  pc : mid.cpu.pc = addrPC index
  arena : mid.cpu.regs 10 = Wipe.base
  ptr : mid.cpu.regs 8 = Wipe.base
  stack : mid.cpu.regs 2 = top
  anchor : index.val ≠ 0 → mid.cpu.regs 18 = Wipe.base + 2047
  rep : Frame.Represents mid.data buf

theorem prepare {fetch : Fetch} (code : Code fetch) {index : Fin 8} {buf : Buf} {mid : Machine}
    (ready : Ready index buf mid) :
    ∃ caller, RV32Memory.run fetch Frame.sampleRam (572 + ExtendPairs.steps index + 8) mid = some caller ∧
      ExtendSponge.Entry .parent dst (prepared index buf) caller ∧ caller.cpu.regs 1 = hashLink index ∧
      caller.cpu.regs 8 = Wipe.base ∧ caller.cpu.regs 18 = Wipe.base + 2047 ∧
      Above mid.data caller.data ∧ Stable mid.cpu.regs caller.cpu.regs := by
  have start := addrRun (code.addr index) Frame.sampleRam mid.cpu.regs mid.data
  rw [← ready.pc] at start
  let args := addrRegs index mid.cpu.regs
  obtain ⟨last, data, body, abi, output, high⟩ := ExtendSponge.addressRun code.seed.block.keygen.address
    (regs := args) ready.stack ready.arena rfl ready.rep
  rw [show args 1 = addrLink index by simp [args, addrRegs], (links index).1] at body
  have base := abi.2.1.trans ready.ptr
  obtain ⟨live, result, copied, kept, ptr, anchor, sp, represented, same⟩ := ExtendPairs.run index
    (code.pairs index) code.seed.block.clear.runtime Frame.stack_witness.2.2.1 last data _ output base
    (fun nz => (abi.2.2.2 18 (by decide)).trans (ready.anchor nz))
  rw [(links index).2.1] at copied
  have through := (RV32Memory.run_append start 564).trans body
  have moved := (RV32Memory.run_append through (ExtendPairs.steps index)).trans copied
  have call := hashRun (code.hash index) Frame.sampleRam live result
  refine ⟨_, (RV32Memory.run_append moved 8).trans call, ⟨rfl,
    sp.trans ((abi.2.2.2 2 (by decide)).trans ready.stack), rfl, rfl, rfl, rfl, rfl, ptr, by decide, represented⟩,
    rfl, ptr, anchor, high.trans (fun addr above => same addr (UInt32.le_trans (by decide) above)), ?_⟩
  intro reg lo hi
  change hashRegs index live reg = _
  have neq := @ExtendSeed.small reg
  have eq := (kept reg (neq lo (by decide)) (neq lo (by decide)) (neq lo (by decide))
    (neq lo (by decide)) (neq lo (by decide))).trans (stable abi.2.2.2 reg lo hi)
  simp (disch := exact ExtendSeed.small lo (by decide)) only [hashRegs, ite_eq_right, eq, args, addrRegs]

theorem run {fetch rom : Fetch} (code : Code fetch) (short : ExtendSponge.Short fetch rom)
    (protectedBytes : ∀ addr, rom addr ≠ none → Frame.sampleRam addr = false)
    {index : Fin 8} {buf : Buf} {mid : Machine} (ready : Ready index buf mid) :
    ∃ steps final, mappedRun fetch rom Frame.sampleRam steps mid = some final ∧
      final.cpu.pc = hashLink index ∧ final.cpu.regs 10 = Wipe.base ∧ final.cpu.regs 8 = Wipe.base ∧
      final.cpu.regs 2 = top ∧ final.cpu.regs 18 = Wipe.base + 2047 ∧
      Frame.Represents final.data (hashAt (prepared index buf) 700 76 610) ∧
      Above mid.data final.data ∧ Stable mid.cpu.regs final.cpu.regs := by
  obtain ⟨caller, setup, entry, link, base, anchor, high, live⟩ := prepare code ready
  obtain ⟨cost, out, body, returned, value, sp, abi, output, same⟩ :=
    ExtendSponge.run code.seed.block short code.seed.pop protectedBytes entry
  rw [link, (links index).2.2] at returned
  refine ⟨_, out, (mapped_append (lift_mapped setup rom) cost).trans body, returned, value, abi.2.1.trans base,
    sp, abi.2.2.2.1.trans anchor, ?_, high.trans same, live.trans (restored abi)⟩
  rw [hashAt, hashWork, dite_eq_left (by decide)]
  exact output

end LeanKey.Machine.ExtendStep

#print axioms LeanKey.Machine.ExtendStep.links
#print axioms LeanKey.Machine.ExtendStep.prepare
#print axioms LeanKey.Machine.ExtendStep.run
