import verification.RV32LevelsFrame
import verification.RV32SpongeReturn

set_option autoImplicit false
namespace LeanKey.Machine.LevelsPop
open LeanNative LeanNative.RV32Leaf LeanNative.RV32Memory LeanNative.RV32Block

def reloads : List Assignment := [
  ⟨1,.reload 76⟩, ⟨8,.reload 72⟩, ⟨9,.reload 68⟩, ⟨18,.reload 64⟩,
  ⟨19,.reload 60⟩, ⟨20,.reload 56⟩, ⟨21,.reload 52⟩, ⟨22,.reload 48⟩,
  ⟨23,.reload 44⟩, ⟨24,.reload 40⟩, ⟨25,.reload 36⟩, ⟨26,.reload 32⟩, ⟨27,.reload 28⟩]

def Code (fetch : Fetch) : Prop :=
  check fetch 0x60069e02 reloads = true ∧
  fetchInst fetch 0x60069e1c = some (.addi 2 80) ∧ fetchInst fetch 0x60069e1e = some (.jr 1)

instance (f) : Decidable (Code f) := by unfold Code; infer_instance

def reloaded (live : Reg → UInt32) (data : RV32Memory.Bytes) :=
  reloads.foldl (update (fun off => RV32Word.load data (live 2 + off))) live

def returned (live : Reg → UInt32) (data : RV32Memory.Bytes) (r : Reg) :=
  if r = 2 then live 2 + 80 else reloaded live data r

theorem run {fetch} (code : Code fetch) (allowed : Writable) (live : Reg → UInt32)
    (data : RV32Memory.Bytes) (access : Permits allowed (live 2) reloads) :
    RV32Memory.run fetch allowed 15 ⟨⟨0x60069e02,live⟩,data⟩ =
      some ⟨⟨RV32Word.load data (live 2+76) &&& 0xfffffffe,returned live data⟩,data⟩ := by
  obtain ⟨block,pop,ret⟩ := code
  have body := validate (regs := live) block access data
  change RV32Memory.run fetch allowed 13 _ = some ⟨⟨0x60069e1c,reloaded live data⟩,data⟩ at body
  rw [show 15 = 13+2 by decide, run_append body 2,reg_next _ pop,reg_next _ ret]
  have sp : reloaded live data 2 = live 2 := rfl
  have link : reloaded live data 1 = RV32Word.load data (live 2+76) := rfl
  simp [RV32Memory.run,execute,State.read,State.write,sp,link]
  funext r
  by_cases h : r=2 <;> simp [returned,h]

theorem restore {fetch} (code : Code fetch) (allowed : Writable) (live caller : Reg → UInt32)
    (data : RV32Memory.Bytes) (access : Permits allowed (live 2) reloads)
    (top : live 2 = LevelsFrame.sp caller) (intact : LevelsFrame.Intact caller data) :
    let out := returned live data
    RV32Memory.run fetch allowed 15 ⟨⟨0x60069e02,live⟩,data⟩ =
      some ⟨⟨caller 1 &&& 0xfffffffe,out⟩,data⟩ ∧ out 10 = live 10 ∧ out 2 = caller 2 ∧
      SpongeReturn.Restored out caller := by
  have ran := run code allowed live data access
  have link : RV32Word.load data (live 2+76) = caller 1 := top ▸ intact.1
  rw [link] at ran
  refine ⟨ran,rfl,?_,?_⟩
  · change live 2 + 80 = caller 2
    rw [top,LevelsFrame.sp,SpongeFrame.sp,UInt32.add_assoc,show (0xffffffb0 : UInt32) + 80 = 0 by decide,UInt32.add_zero]
  · unfold LevelsFrame.Intact SpongeFrame.Intact at intact
    change live 2 = SpongeFrame.sp caller at top
    rw [← top] at intact
    exact intact

end LeanKey.Machine.LevelsPop
#print axioms LeanKey.Machine.LevelsPop.run
#print axioms LeanKey.Machine.LevelsPop.restore
