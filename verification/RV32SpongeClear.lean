import verification.RV32BoxSeries
import verification.RV32Memset
import verification.RV32SpongeFrame
import verification.RV32SpongeSetup
import verification.RV32ZeroLanes
import verification.RV32KeygenSponge

set_option autoImplicit false

namespace LeanKey.Machine.SpongeClear

open LeanNative LeanNative.RV32Leaf LeanKey.Fast SpongeFrame

structure Code (fetch : Fetch) : Prop where
  push : Loaded fetch SpongeFrame.entry header
  setup : Loaded fetch SpongeSetup.entry SpongeSetup.image
  runtime : Loaded fetch Wipe.boxPC Wipe.boxBytes
  series : ∀ index : Fin 199, BoxSeries.Code fetch index.val
  call : Loaded fetch BoxSeries.entry BoxSeries.image
  clear : Loaded fetch Memset.entry Memset.image

def Ready (regs last : Frame.Regs) : Prop :=
  last 2 = sp regs ∧ last 3 = regs 3 ∧ last 4 = regs 4 ∧ last 19 = Wipe.base ∧
  last 20 = regs 10 ∧ last 21 = regs 11 ∧ last 22 = regs 12 ∧
  last 18 = regs 13 ∧ last 24 = regs 14

def cleared (regs : Frame.Regs) (data : RV32Memory.Bytes) :=
  SealRange.erase (saved regs data) 0 200

theorem refines {fetch : Fetch} (code : Code fetch) (allowed : RV32Memory.Writable)
    (permits : Wipe.Permits allowed) (regs : Frame.Regs) (data : RV32Memory.Bytes)
    (access : Accessible allowed regs) (apart : Separate regs)
    (input : Buf) (rep : Frame.Represents data input) (ptr : regs 15 = Wipe.base) :
    ∃ last, RV32Memory.run fetch allowed 2438 ⟨⟨SpongeFrame.entry, regs⟩, data⟩ =
      some ⟨⟨0x6006577a, last⟩, cleared regs data⟩ ∧ Ready regs last ∧
      Frame.Represents (cleared regs data) (zeroF input 0) := by
  have pushedRun := SpongeFrame.enter code.push regs data allowed access
  have framed : Frame.Represents (saved regs data) input := by
    intro pos inside
    rw [saved_below regs data apart _ (Frame.arena_bound pos inside), rep pos inside]
  obtain ⟨first, setup, stack, _, base, dom, src, len, dst, count, gp, tp⟩ :=
    SpongeSetup.run code.setup code.runtime (pushed regs) ptr
  obtain ⟨middle, repeated, kept⟩ := BoxSeries.series code.series code.runtime 0 199 rfl first
  obtain ⟨args, call, link, address, zero, size, live⟩ :=
    BoxSeries.call code.call middle ((kept 19 (by decide)).trans base)
  obtain ⟨last, ran, same⟩ := Memset.run code.clear allowed permits args (saved regs data) address zero size
  rw [link] at ran
  have phase := (run_append setup 1592).trans repeated
  have throughCall := (run_append phase 5).trans call
  have body := (RV32Memory.run_append pushedRun (17 + 1592 + 5)).trans
    (RV32Memory.lift_run throughCall allowed (saved regs data))
  have stable : Preserved first last := by
    apply (kept.trans live).trans
    apply preserved_of_cases
    intro reg member
    simp only [List.mem_cons, List.not_mem_nil] at member
    repeat' first | apply Or.elim member <;> clear member <;> intro member
    all_goals first | subst reg; exact same _ (by decide) (by decide) (by decide) | contradiction
  refine ⟨last, (RV32Memory.run_append body 810).trans ran, ?_, ZeroLanes.represents _ _ framed⟩
  exact ⟨(stable 2 (by decide)).trans stack, (stable 3 (by decide)).trans gp,
    (stable 4 (by decide)).trans tp, (stable 19 (by decide)).trans base,
    (stable 20 (by decide)).trans dom, (stable 21 (by decide)).trans src,
    (stable 22 (by decide)).trans len, (stable 18 (by decide)).trans dst,
    (stable 24 (by decide)).trans count⟩

theorem first_clear {fetch : Fetch} (keygen : KeygenSponge.Code fetch) (code : Code fetch)
    (allowed : RV32Memory.Writable) (permits : Wipe.Permits allowed)
    (regs : Frame.Regs) (data : RV32Memory.Bytes)
    (access : AddressFrame.Accessible allowed (Address.caller regs))
    (apart : AddressFrame.Separate (Address.caller regs))
    (deep : Accessible allowed (Address.caller regs)) (safe : Separate (Address.caller regs))
    (input : Buf) (steps : Nat) (middle : RV32Memory.Machine)
    (ran : RV32Memory.run fetch allowed steps ⟨⟨Frame.entry, regs⟩, data⟩ = some middle)
    (entered : AddressEntry regs data input middle) :
    ∃ before memory last, RV32Memory.run fetch allowed (steps + 3759) ⟨⟨Frame.entry, regs⟩, data⟩ =
      some ⟨⟨0x6006577a, last⟩, cleared before memory⟩ ∧ KeygenSponge.Args before ∧
      Preserved middle.cpu.regs before ∧ Ready before last ∧
      Frame.Represents (cleared before memory) (zeroF (KeygenSponge.prepared input) 0) ∧
      ∀ addr, Wipe.limit ≤ addr → memory addr = AddressFrame.saved middle.cpu.regs middle.data addr := by
  obtain ⟨before, memory, jumped, args, kept, rep, above⟩ := KeygenSponge.enter keygen allowed
    permits regs data access apart input steps middle ran entered
  have same : sp before = sp (Address.caller regs) := by
    unfold sp
    rw [kept 2 (by decide), entered.2.2.1]; rfl
  have available : Accessible allowed before := by unfold Accessible; rw [same]; exact deep
  have separate : Separate before := by unfold Separate; rw [same]; exact safe
  obtain ⟨last, body, ready, output⟩ := refines code allowed permits before memory available separate
    _ rep args.2.2.2.2.2.2.1
  exact ⟨before, memory, last, (RV32Memory.run_append jumped 2438).trans body, args, kept,
    ready, output, above⟩

theorem stack_witness :
    let regs := Address.caller (Frame.sampleRegs 0x611ffff0)
    Accessible Frame.sampleRam regs ∧ Separate regs := by
  intro regs
  constructor
  · unfold Accessible; decide +kernel
  · intro offset _ hi
    rw [UInt32.le_iff_toNat_le, UInt32.toNat_add]
    rw [UInt32.lt_iff_toNat_lt] at hi
    change offset.toNat < 80 at hi
    have top : (sp regs).toNat = 1629486960 := by decide +kernel
    rw [top]
    change 1627455488 ≤ (1629486960 + offset.toNat) % 4294967296
    rw [Nat.mod_eq_of_lt (by omega)]; omega

end LeanKey.Machine.SpongeClear

#print axioms LeanKey.Machine.SpongeClear.refines
#print axioms LeanKey.Machine.SpongeClear.first_clear
#print axioms LeanKey.Machine.SpongeClear.stack_witness
