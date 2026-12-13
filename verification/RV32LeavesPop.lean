import verification.RV32LeavesFrame
import verification.RV32SpongeReturn

set_option autoImplicit false
namespace LeanKey.Machine.LeavesPop
open LeanNative LeanNative.RV32Leaf LeanNative.RV32Memory LeanNative.RV32Block

def reloads : List Assignment := [
  ⟨1,.reload 60⟩, ⟨8,.reload 56⟩, ⟨9,.reload 52⟩, ⟨18,.reload 48⟩,
  ⟨19,.reload 44⟩, ⟨20,.reload 40⟩, ⟨21,.reload 36⟩, ⟨22,.reload 32⟩,
  ⟨23,.reload 28⟩, ⟨24,.reload 24⟩, ⟨25,.reload 20⟩, ⟨26,.reload 16⟩, ⟨27,.reload 12⟩]

def Code (fetch : Fetch) : Prop :=
  check fetch 0x6006a81c reloads = true ∧
  fetchInst fetch 0x6006a836 = some (.addi 2 64) ∧ fetchInst fetch 0x6006a838 = some (.jr 1)

instance (f) : Decidable (Code f) := by unfold Code; infer_instance

def reloaded (live : Reg → UInt32) (data : RV32Memory.Bytes) :=
  reloads.foldl (update (fun off => RV32Word.load data (live 2 + off))) live

def returned (live : Reg → UInt32) (data : RV32Memory.Bytes) (r : Reg) :=
  if r = 2 then live 2 + 64 else reloaded live data r

theorem run {fetch} (code : Code fetch) (allowed : Writable) (live : Reg → UInt32)
    (data : RV32Memory.Bytes) (access : LeavesFrame.Access allowed (live 2)) :
    RV32Memory.run fetch allowed 15 ⟨⟨0x6006a81c,live⟩,data⟩ =
      some ⟨⟨RV32Word.load data (live 2+60) &&& 0xfffffffe,returned live data⟩,data⟩ := by
  obtain ⟨block,pop,ret⟩ := code
  have perms : Permits allowed (live 2) reloads := by
    simp only [reloads, Permits, and_true]
    exact ⟨access 12,access 11,access 10,access 9,access 8,access 7,access 6,
      access 5,access 4,access 3,access 2,access 1,access 0⟩
  have body := validate (regs := live) block perms data
  change RV32Memory.run fetch allowed 13 _ = some ⟨⟨0x6006a836,reloaded live data⟩,data⟩ at body
  rw [show 15 = 13+2 by decide, run_append body 2,reg_next _ pop,reg_next _ ret]
  have sp : reloaded live data 2 = live 2 := rfl
  have link : reloaded live data 1 = RV32Word.load data (live 2+60) := rfl
  simp [RV32Memory.run,execute,State.read,State.write,sp,link]
  funext r
  by_cases h : r=2 <;> simp [returned,h]

theorem restore {fetch} (code : Code fetch) (allowed : Writable) (live caller : Reg → UInt32)
    (data : RV32Memory.Bytes) (access : LeavesFrame.Access allowed (live 2))
    (top : live 2 = LeavesFrame.sp caller) (intact : LeavesFrame.Intact caller data) :
    let out := returned live data
    RV32Memory.run fetch allowed 15 ⟨⟨0x6006a81c,live⟩,data⟩ =
      some ⟨⟨caller 1 &&& 0xfffffffe,out⟩,data⟩ ∧ out 10 = live 10 ∧ out 2 = caller 2 ∧
      SpongeReturn.Restored out caller := by
  have ran := run code allowed live data access
  have link : RV32Word.load data (live 2+60) = caller 1 := top ▸ intact.1
  rw [link] at ran
  refine ⟨ran,rfl,?_,?_⟩
  · change live 2 + 64 = caller 2
    rw [top,LeavesFrame.sp,UInt32.sub_add_cancel]
  · unfold LeavesFrame.Intact at intact
    rw [← top] at intact
    exact intact

/-- Byte agreement is needed only for the saved words of the 64-byte frame. -/
theorem intact_of_saved {caller : Reg → UInt32} {before data : RV32Memory.Bytes}
    (same : ∀ off : UInt32, 12 ≤ off → off < 64 →
      data (LeavesFrame.sp caller+off) = LeavesFrame.saved caller before (LeavesFrame.sp caller+off)) :
    LeavesFrame.Intact caller data := by
  have word (off : UInt32) (bounds : ∀ i : Fin 4, 12 ≤ off+i.val.toUInt32 ∧ off+i.val.toUInt32 < 64) :
      RV32Word.load data (LeavesFrame.sp caller+off) =
        RV32Word.load (LeavesFrame.saved caller before) (LeavesFrame.sp caller+off) := by
    have byte (i : Fin 4) := same _ (bounds i).1 (bounds i).2
    apply RV32Word.load_congr
    · simpa only [show (0 : Fin 4).val.toUInt32 = 0 from rfl,UInt32.add_zero] using byte 0
    all_goals rw [UInt32.add_assoc]; first | exact byte 1 | exact byte 2 | exact byte 3
  simp (disch := decide +kernel) only [LeavesFrame.Intact,word]
  exact LeavesFrame.saved_intact caller before

end LeanKey.Machine.LeavesPop
#print axioms LeanKey.Machine.LeavesPop.run
#print axioms LeanKey.Machine.LeavesPop.restore
#print axioms LeanKey.Machine.LeavesPop.intact_of_saved
