import verification.RV32Decision
import verification.RV32CryptoFlag
import verification.RV32CryptoReject
import verification.RV32SignCall
import verification.RV32SealCall

set_option autoImplicit false

namespace LeanKey.Machine.CryptoReturn

open LeanNative LeanNative.RV32Leaf LeanKey.Fast _root_.Spec.Fast

structure Layout (fetch : Fetch) : Prop where
  runtime : Loaded fetch Wipe.boxPC Wipe.boxBytes
  flags : CryptoFlag.Layout fetch
  failure : CryptoReject.Layout fetch
  reject : Reject.Layout fetch
  sign : Loaded fetch SignCall.entry SignCall.image
  tailCall : Loaded fetch SealCall.entry SealCall.image

def Ready (regs current : Frame.Regs) (data : RV32Memory.Bytes) : Prop :=
  current 10 = Wipe.base ∧ current 8 = Wipe.base ∧ current 2 = FinishFrame.sp regs ∧
  Message.Kept regs current ∧ FinishFrame.Intact regs data

def Returned (regs : Frame.Regs) (data : RV32Memory.Bytes) (output : Buf)
    (final : RV32Memory.Machine) : Prop :=
  final.cpu.pc = regs 1 &&& 0xfffffffe ∧ final.cpu.regs 10 = Wipe.base ∧
  Frame.ABI regs final.cpu.regs ∧ final.data = Wipe.refused data ∧
  Frame.Represents final.data (refuseDemo output)

theorem failure {fetch : Fetch} (code : Layout fetch) (allowed : RV32Memory.Writable)
    (permits : Wipe.Permits allowed) (regs current : Frame.Regs) (data : RV32Memory.Bytes)
    (access : FinishFrame.Accessible allowed regs) (apart : FinishFrame.Separate regs)
    (stack : current 2 = FinishFrame.sp regs) (kept : Message.Kept regs current)
    (slots : FinishFrame.Intact regs data) (output : Buf) {pc : UInt32}
    (edge : pc = 0x60073efa ∨ pc = 0x60074010) :
    ∃ final, RV32Memory.run fetch allowed 720912 ⟨⟨pc, current⟩, data⟩ = some final ∧
      Returned regs data output final := by
  obtain ⟨middle, cleared, stable⟩ := CryptoReject.run code.failure code.runtime allowed permits edge current data
  obtain ⟨last, marked, result, same⟩ := Reject.suffix code.reject.edges code.runtime allowed permits
    middle (Wipe.cleared data)
  have preserved := stable.trans same
  have pop := FinishFrame.pop code.reject.restore regs last _ allowed access (slots.refused apart)
    ((preserved 2 (.inl rfl)).trans stack)
  have wiped := (RV32Memory.run_append cleared 13).trans marked
  refine ⟨_, (RV32Memory.run_append wiped 7).trans pop, rfl, result,
    ⟨rfl, rfl, rfl, FinishFrame.restored_preserved regs last (Reject.kept_after kept preserved)⟩, rfl, ?_⟩
  intro pos inside
  rw [refuse_at output pos inside]
  exact refusal_visible data pos inside

def Next (signed : Bool) (regs : Frame.Regs) (data : RV32Memory.Bytes)
    (final : RV32Memory.Machine) : Prop :=
  final.data = data ∧ final.cpu.regs 10 = Wipe.base ∧
  if signed then final.cpu.pc = SealCall.target ∧ Frame.ABI regs final.cpu.regs
  else final.cpu.pc = SignCall.target ∧ final.cpu.regs 1 = SignCall.link ∧
    Ready regs final.cpu.regs final.data

def link (signed : Bool) := if signed then SignCall.link else KeygenCall.link
def destination (signed : Bool) := if signed then SealCall.entry else SignCall.entry

theorem resume {fetch : Fetch} (code : Layout fetch) (allowed : RV32Memory.Writable)
    (permits : Wipe.Permits allowed) (regs current : Frame.Regs) (data : RV32Memory.Bytes)
    (access : FinishFrame.Accessible allowed regs) (apart : FinishFrame.Separate regs)
    (ready : Ready regs current data) (output : Buf) (represented : Frame.Represents data output)
    (signed : Bool) :
    ∃ final, RV32Memory.run fetch allowed (if load output 646 ≠ 0 then 720932 else if signed then 22 else 17)
      ⟨⟨link signed, current⟩, data⟩ = some final ∧
      (if load output 646 ≠ 0 then Returned regs data output final else Next signed regs data final) := by
  obtain ⟨ptr, saved, stack, kept, slots⟩ := ready
  have region : CryptoFlag.Region fetch (link signed) (destination signed) := by
    cases signed
    · exact code.flags.1
    · exact code.flags.2
  obtain ⟨middle, ran, stable⟩ := CryptoFlag.run region code.runtime allowed
    (permits _ (by decide) (by decide)) current data ptr saved
  have flag : data (Wipe.base + 0x286) = load output 646 :=
    (represented 646 (by decide)).trans (load_at output 646 (by decide)).symm
  rw [flag] at ran
  have same := (stable 2 (.inl rfl)).trans stack
  have tracked := Reject.kept_after kept stable
  by_cases clean : load output 646 = 0
  · simp only [clean, ne_eq, not_true_eq_false, ↓reduceIte] at ran ⊢
    cases signed
    · obtain ⟨last, jumped, ret, arg, base, unchanged⟩ := SignCall.call code.sign middle
      exact ⟨_, (RV32Memory.run_append ran 5).trans (RV32Memory.lift_run jumped allowed data),
        rfl, arg, rfl, ret, arg, base, (unchanged 2 (.inl rfl)).trans same,
        Reject.kept_after tracked unchanged, slots⟩
    · have jumped := SealCall.call code.tailCall regs middle data allowed access slots same
      exact ⟨_, (RV32Memory.run_append ran 10).trans jumped, rfl, rfl, rfl, SealCall.abi regs middle tracked⟩
  · simp only [clean, ne_eq, not_false_eq_true, ↓reduceIte] at ran ⊢
    have edge : link signed + 36 = 0x60073efa ∨ link signed + 36 = 0x60074010 := by
      cases signed <;> decide +kernel
    obtain ⟨last, wiped, result⟩ := failure code allowed permits regs middle data access apart same tracked
      slots output edge
    exact ⟨_, (RV32Memory.run_append ran 720912).trans wiped, result⟩

end LeanKey.Machine.CryptoReturn

#print axioms LeanKey.Machine.CryptoReturn.failure
#print axioms LeanKey.Machine.CryptoReturn.resume
