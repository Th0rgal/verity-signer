import verification.RV32LevelsEntry
import verification.RV32LevelsAddressCall

set_option autoImplicit false

namespace LeanKey.Machine.LevelsInvoke

open LeanNative LeanNative.RV32Leaf LeanNative.RV32Memory LeanKey.Fast

private def below (addr : UInt32) := Frame.sampleRam addr && decide (addr < LevelsEntry.top)

theorem invoke {fetch : Fetch} (code : Address.Code fetch) (args : Frame.Regs)
    (data : RV32Memory.Bytes) (buf : Buf) (level : UInt32) (rep : Frame.Represents data buf)
    (stack : args 2 = LevelsEntry.top) (link : args 1 = 0x6006963e) (base : args 10 = Wipe.base)
    (layer : args 11 = 2) (tree : args 12 = 0) (kind : args 13 = 2) (leaf : args 14 = 0)
    (height : args 15 = level + 1) (index : args 16 = 0) :
    ∃ last result, RV32Memory.run fetch Frame.sampleRam 564 ⟨⟨0x60065a6c, args⟩, data⟩ =
      some ⟨⟨0x6006963e, last⟩, result⟩ ∧ Frame.ABI args last ∧
      Frame.Represents result (address buf 2 0 2 0 (level + 1) 0) ∧
      ∀ addr, LevelsEntry.top ≤ addr → result addr = data addr := by
  have permits : Wipe.Permits below := by
    intro addr lo hi
    exact Bool.and_eq_true _ _ |>.mpr ⟨Frame.stack_witness.2.2.1 addr lo hi,
      decide_eq_true (UInt32.lt_of_lt_of_le hi (by decide))⟩
  have access : AddressFrame.Accessible below args := by
    unfold AddressFrame.Accessible AddressFrame.sp
    rw [stack]; decide +kernel
  have apart : AddressFrame.Separate args := by
    intro off _ small
    rw [AddressFrame.sp, stack, UInt32.le_iff_toNat_le, UInt32.toNat_add]
    change off.toNat < 48 at small
    change 1627455488 ≤ (1629486912 + off.toNat) % 4294967296
    omega
  obtain ⟨last, result, body, abi, output, _⟩ := Address.refines code below permits args data
    access apart buf rep base (by rw [tree]; exact (TreeDomain.source_trees buf).1)
  have wide := run_widen (b := Frame.sampleRam) (fun _ ok => (Bool.and_eq_true _ _ |>.mp ok).1) body
  rw [link] at wide
  rw [layer, tree, kind, leaf, height, index] at output
  refine ⟨last, result, wide, abi, output, ?_⟩
  intro addr above
  exact run_frame body addr (by simp only [below, decide_eq_false (UInt32.not_lt.mpr above), Bool.and_false])

theorem run {fetch : Fetch} (code : Address.Code fetch) (live : Frame.Regs)
    (data : RV32Memory.Bytes) (buf : Buf) (level : UInt32)
    (stack : live 2 = LevelsEntry.top) (base : live 8 = Wipe.base) (pos : live 16 = level)
    (layer : RV32Word.load data (LevelsEntry.top + 12) = 2)
    (tree : RV32Word.load data (LevelsEntry.top + 16) = 0)
    (rep : Frame.Represents data buf) :
    let args := LevelsAddressCall.registers live data
    let mem := LevelsAddressCall.saved live data
    ∃ last result, RV32Memory.run fetch Frame.sampleRam 564 ⟨⟨0x60065a6c, args⟩, mem⟩ =
      some ⟨⟨0x6006963e, last⟩, result⟩ ∧ Frame.ABI args last ∧
      Frame.Represents result (address buf 2 0 2 0 (level + 1) 0) ∧
      ∀ addr, LevelsEntry.top ≤ addr → result addr = mem addr := by
  have same : Frame.Represents (LevelsAddressCall.saved live data) buf := by
    intro p fits
    rw [LevelsAddressCall.saved_other, rep p fits]
    intro i
    apply UInt32.ne_of_lt
    apply UInt32.lt_of_lt_of_le (Frame.arena_bound p fits)
    rw [stack]
    exact (by decide +kernel : ∀ i : Fin 4, Wipe.limit ≤ LevelsEntry.top + 24 + i.val.toUInt32) i
  rw [← stack] at layer tree
  exact invoke code _ _ buf level same stack rfl base layer tree
    rfl rfl (congrArg (· + 1) pos) rfl

end LeanKey.Machine.LevelsInvoke

#print axioms LeanKey.Machine.LevelsInvoke.invoke
#print axioms LeanKey.Machine.LevelsInvoke.run
