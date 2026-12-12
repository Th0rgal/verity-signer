import verification.RV32AddressFrame
import verification.RV32AddressSetup
import verification.RV32AddressCopy
import verification.RV32AddressTail

set_option autoImplicit false

namespace LeanKey.Machine.Address

open LeanNative LeanNative.RV32Leaf LeanKey.Fast AddressFrame

structure Code (fetch : Fetch) : Prop where
  push : Loaded fetch KeygenInit.target header
  setup : Loaded fetch AddressSetup.entry AddressSetup.image
  copies : ∀ index : Fin 18, CopyBlock.Code fetch index.val
  fields : AddressTail.Code fetch
  ret : Loaded fetch 0x60065e66 footer

theorem refines {fetch : Fetch} (code : Code fetch) (allowed : RV32Memory.Writable)
    (permits : Wipe.Permits allowed) (regs : Frame.Regs) (data : RV32Memory.Bytes)
    (access : Accessible allowed regs) (apart : Separate regs)
    (input : Buf) (rep : Frame.Represents data input) (ptr : regs 10 = Wipe.base)
    (fits : TreeDomain.Fits (regs 12)) :
    ∃ last result, RV32Memory.run fetch allowed 564 ⟨⟨KeygenInit.target, regs⟩, data⟩ =
      some ⟨⟨regs 1 &&& 0xfffffffe, last⟩, result⟩ ∧ Frame.ABI regs last ∧
      Frame.Represents result (address input (regs 11) (regs 12) (regs 13) (regs 14) (regs 15) (regs 16)) ∧
      ∀ addr, Wipe.limit ≤ addr → result addr = saved regs data addr := by
  have push := enter code.push regs data allowed access
  have framed : Frame.Represents (saved regs data) input := by
    intro pos inside
    rw [saved_below regs data apart _ (Frame.arena_bound pos inside), rep pos inside]
  obtain ⟨ready, setup, base, _, layer, tree, kind, leaf, second, third, stack, kept⟩ :=
    AddressSetup.run code.setup code.fields.runtime (pushed regs) ptr allowed (saved regs data)
  obtain ⟨mid, copied, copies, stable, base', copiedRep, untouched⟩ :=
    AddressCopy.run code.copies code.fields.runtime allowed permits ready base _ input framed
  have small : TreeDomain.Fits (mid 20) := by rw [stable 20 (by decide), tree]; exact fits
  obtain ⟨finish, result, fields, stable', _, output, above⟩ :=
    AddressTail.run code.fields mid copied allowed base' permits _ copiedRep small
  have unchanged := stable.trans stable'
  have outside (addr : UInt32) (high : Wipe.limit ≤ addr) :=
    (above addr high).trans (untouched addr high)
  have slots := (saved_intact regs data).of_agree_above apart outside
  have ret := pop code.ret regs finish result allowed access slots
    ((unchanged 2 (by decide)).trans stack)
  have live : ∀ reg : Reg, reg = 3 ∨ reg = 4 ∨ 24 ≤ reg ∧ reg ≤ 27 → finish reg = regs reg := by
    intro reg condition
    have cases : ∀ reg : Reg, reg = 3 ∨ reg = 4 ∨ 24 ≤ reg ∧ reg ≤ 27 →
        (reg = 2 ∨ reg = 3 ∨ reg = 4 ∨ 18 ≤ reg ∧ reg ≤ 27) ∧ reg ≠ 2 := by decide
    obtain ⟨preserve, other⟩ := cases reg condition
    rw [unchanged reg preserve, kept reg condition, pushed, ite_eq_right other]
  obtain ⟨link, s0, s1, _, abi⟩ := restored_abi regs finish live
  refine ⟨_, result, ?_, ⟨link, s0, s1, abi⟩, ?_, outside⟩
  · have first := (RV32Memory.run_append push 18).trans setup
    have throughCopy := (RV32Memory.run_append first 324).trans copies
    have body := (RV32Memory.run_append throughCopy 201).trans fields
    exact (RV32Memory.run_append body 11).trans ret
  · rw [stable 21 (by decide), stable 20 (by decide), stable 19 (by decide),
      stable 23 (by decide), stable 22 (by decide), stable 18 (by decide),
      layer, tree, kind, leaf, second, third] at output
    exact output

def caller (regs : Frame.Regs) := KeygenFrame.pushed (FinishFrame.pushed regs)

theorem first_call {fetch : Fetch} (code : Code fetch) (allowed : RV32Memory.Writable)
    (permits : Wipe.Permits allowed) (regs : Frame.Regs) (data : RV32Memory.Bytes)
    (access : Accessible allowed (caller regs)) (apart : Separate (caller regs))
    (input : Buf) (steps : Nat) (middle : RV32Memory.Machine)
    (ran : RV32Memory.run fetch allowed steps ⟨⟨Frame.entry, regs⟩, data⟩ = some middle)
    (entered : AddressEntry regs data input middle) :
    ∃ last result, RV32Memory.run fetch allowed (steps + 564) ⟨⟨Frame.entry, regs⟩, data⟩ =
      some ⟨⟨0x60070872, last⟩, result⟩ ∧ Frame.ABI middle.cpu.regs last ∧
      last 8 = Wipe.base ∧ last 9 = Wipe.base ∧
      Frame.Represents result (address (store input 646 0) 0 0 9 0 0 0) ∧
      ∀ addr, Wipe.limit ≤ addr → result addr = saved middle.cpu.regs middle.data addr := by
  obtain ⟨⟨pc, current⟩, memory⟩ := middle
  obtain ⟨target, args, stack, _, rep, _⟩ := entered
  change pc = KeygenInit.target at target
  subst pc
  change KeygenInit.Args current at args
  obtain ⟨link, s0, s1, ptr, layer, tree, kind, leaf, second, third⟩ := args
  have same : sp current = sp (caller regs) := by
    change current 2 = FinishFrame.sp regs + 0xfffffff0 at stack
    unfold sp; rw [stack]; rfl
  have available : Accessible allowed current := by unfold Accessible; rw [same]; exact access
  have separate : Separate current := by unfold Separate; rw [same]; exact apart
  obtain ⟨last, result, called, abi, output, above⟩ := refines code allowed permits current memory
    available separate _ rep ptr (by rw [tree]; exact (TreeDomain.source_trees input).1)
  rw [link] at called
  rw [layer, tree, kind, leaf, second, third] at output
  exact ⟨last, result, (RV32Memory.run_append ran 564).trans called, abi,
    abi.2.1.trans s0, abi.2.2.1.trans s1, output, above⟩

theorem stack_witness :
    let regs := caller (Frame.sampleRegs 0x611ffff0)
    Accessible Frame.sampleRam regs ∧ Separate regs := by
  intro regs
  constructor
  · unfold Accessible; decide +kernel
  · intro offset _ hi
    rw [UInt32.le_iff_toNat_le, UInt32.toNat_add]
    rw [UInt32.lt_iff_toNat_lt] at hi
    change offset.toNat < 48 at hi
    have top : (sp regs).toNat = 1629486992 := by decide +kernel
    rw [top]
    change 1627455488 ≤ (1629486992 + offset.toNat) % 4294967296
    rw [Nat.mod_eq_of_lt (by omega)]; omega

end LeanKey.Machine.Address

#print axioms LeanKey.Machine.Address.refines
#print axioms LeanKey.Machine.Address.first_call
#print axioms LeanKey.Machine.Address.stack_witness
