import verification.RV32ExtendSponge

set_option autoImplicit false
set_option maxRecDepth 3500

namespace LeanKey.Machine.ExtendSeed

open LeanNative LeanNative.RV32Leaf LeanNative.RV32Memory LeanKey.Fast KeygenKeep

structure Code (fetch : Fetch) : Prop where
  call : ExtendCall.AddressCode fetch
  bytes : ∀ index, ExtendCall.ByteCode fetch index
  site : ExtendCall.SpongeCode fetch
  block : FirstBlock.Code fetch
  pop : SpongeReturn.Code fetch

def prepared (buf : Buf) := copy (address buf 2 0 8 0 0 0) 400 740 32
def dst := Region.mk' 3900 144 (by decide) (by decide)
def expanded (buf : Buf) := shakeAt (prepared buf) 700 72 3900 144

theorem small {reg addr : Reg} (lo : 19 ≤ reg) (bound : addr < 19) : reg ≠ addr :=
  Fin.ne_of_gt (Fin.lt_of_lt_of_le bound lo)

theorem prepare {fetch : Fetch} (code : Code fetch) {buf : Buf} {mid : Machine}
    (pc : mid.cpu.pc = 0x60070e06) (arena : mid.cpu.regs 10 = Wipe.base) (ptr : mid.cpu.regs 8 = Wipe.base)
    (stack : mid.cpu.regs 2 = top) (rep : Frame.Represents mid.data buf) :
    ∃ caller, RV32Memory.run fetch Frame.sampleRam 1157 mid = some caller ∧
      ExtendSponge.Entry .shake dst (prepared buf) caller ∧ caller.cpu.regs 1 = 0x60071238 ∧
      caller.cpu.regs 8 = Wipe.base ∧ Above mid.data caller.data ∧ Stable mid.cpu.regs caller.cpu.regs := by
  have start := ExtendCall.addressCall code.call Frame.sampleRam mid.cpu.regs mid.data
  rw [← pc] at start
  let args := ExtendCall.addressRegs mid.cpu.regs
  obtain ⟨last, data, body, abi, output, high⟩ := ExtendSponge.addressRun code.block.keygen.address
    (regs := args) stack arena rfl rep
  have base := abi.2.1.trans ptr
  rw [show args 1 = 0x60070e1a by simp [args, ExtendCall.addressRegs]] at body
  obtain ⟨live, result, copied, kept, site, sp, represented, same⟩ := ExtendCall.run code.bytes code.site
    code.block.clear.runtime Frame.stack_witness.2.2.1 last base data _ output
  have through := (RV32Memory.run_append start 564).trans body
  refine ⟨_, (RV32Memory.run_append through 585).trans copied, ⟨rfl,
    sp.trans ((abi.2.2.2 2 (by decide)).trans stack), rfl, rfl, rfl, rfl, rfl, site, by decide, represented⟩,
    rfl, (kept 8 (by decide) (by decide) (by decide) (by decide)).trans base,
    high.trans (fun addr above => same addr (UInt32.le_trans (by decide) above)), ?_⟩
  intro reg lo hi
  change ExtendCall.spongeRegs live reg = _
  have eq := (kept reg (small lo (by decide)) (small lo (by decide)) (small lo (by decide))
    (small lo (by decide))).trans (stable abi.2.2.2 reg lo hi)
  simp (disch := exact small lo (by decide)) only [ExtendCall.spongeRegs, ite_eq_right, eq, args,
    ExtendCall.addressRegs]

theorem run {fetch rom : Fetch} (code : Code fetch) (short : ExtendSponge.Short fetch rom)
    (protectedBytes : ∀ addr, rom addr ≠ none → Frame.sampleRam addr = false)
    {buf : Buf} {mid : Machine} (pc : mid.cpu.pc = 0x60070e06) (arena : mid.cpu.regs 10 = Wipe.base)
    (ptr : mid.cpu.regs 8 = Wipe.base) (stack : mid.cpu.regs 2 = top) (rep : Frame.Represents mid.data buf) :
    ∃ steps final, mappedRun fetch rom Frame.sampleRam steps mid = some final ∧
      final.cpu.pc = 0x60071238 ∧ final.cpu.regs 10 = Wipe.base ∧ final.cpu.regs 8 = Wipe.base ∧
      final.cpu.regs 2 = top ∧ Frame.Represents final.data (expanded buf) ∧
      Above mid.data final.data ∧ Stable mid.cpu.regs final.cpu.regs := by
  obtain ⟨caller, setup, ready, link, base, high, live⟩ := prepare code pc arena ptr stack rep
  obtain ⟨cost, out, body, returned, value, sp, abi, output, same⟩ :=
    ExtendSponge.run code.block short code.pop protectedBytes ready
  rw [link] at returned
  refine ⟨_, out, (mapped_append (lift_mapped setup rom) cost).trans body, returned, value, abi.2.1.trans base,
    sp, ?_, high.trans same, live.trans (restored abi)⟩
  rw [expanded, shakeAt, hashWork, dite_eq_left (by decide)]
  exact output

end LeanKey.Machine.ExtendSeed

#print axioms LeanKey.Machine.ExtendSeed.prepare
#print axioms LeanKey.Machine.ExtendSeed.run
