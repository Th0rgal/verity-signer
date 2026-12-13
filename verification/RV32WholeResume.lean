import verification.RV32WholeCall

set_option autoImplicit false
namespace LeanKey.Machine.WholeResume
open LeanNative LeanNative.RV32Leaf LeanNative.RV32Memory

def RoundsCode (f : Fetch) : Prop :=
  fetchInst f 0x600657ae = some (.li 11 0) ∧
  fetchInst f 0x600657b0 = some (.auipc 1 0xffffd000) ∧
  fetchInst f 0x600657b4 = some (.jalr 1 1 0xfffffc9e)

def BackCode (f : Fetch) : Prop :=
  fetchInst f 0x600657b8 = some (.immediate 9 9 136) ∧
  fetchInst f 0x600657bc = some (.compact .add 19 0 10) ∧
  fetchInst f 0x600657be = some (.branch true 22 9 12) ∧
  fetchInst f 0x600657c2 = some (.immediate 10 8 0xffffff78) ∧
  fetchInst f 0x600657c6 = some (.branch true 23 8 0xffffffd0)

def FinalCode (f : Fetch) : Prop :=
  fetchInst f 0x600657ca = some (.li 13 1) ∧
  fetchInst f 0x600657cc = some (.compact .add 10 0 21) ∧
  fetchInst f 0x600657ce = some (.compact .add 11 0 22) ∧
  fetchInst f 0x600657d0 = some (.compact .add 12 0 20) ∧
  fetchInst f 0x600657d2 = some (.compact .add 14 0 9) ∧
  fetchInst f 0x600657d4 = some (.compact .add 15 0 19) ∧
  fetchInst f 0x600657d6 = some (.li 16 0) ∧
  fetchInst f 0x600657d8 = some (.auipc 1 0xfffff000) ∧
  fetchInst f 0x600657dc = some (.jalr 1 1 0xfffff916)

instance (f) : Decidable (RoundsCode f) := by unfold RoundsCode; infer_instance
instance (f) : Decidable (BackCode f) := by unfold BackCode; infer_instance
instance (f) : Decidable (FinalCode f) := by unfold FinalCode; infer_instance

def roundsRegs (live : Frame.Regs) (r : Reg) :=
  if r = 1 then 0x600657b8 else if r = 11 then 0 else live r

theorem roundsRun {f} (code : RoundsCode f) (allowed : Writable) (live : Frame.Regs) (data : RV32Memory.Bytes) :
    RV32Memory.run f allowed 3 ⟨⟨0x600657ae,live⟩,data⟩ = some ⟨⟨0x6006244e,roundsRegs live⟩,data⟩ := by
  obtain ⟨a,b,c⟩ := code
  apply lift_run
  rw [run_next a,run_next b,run_next c]
  simp [RV32Leaf.run,execute,State.read,State.write]
  funext r
  by_cases link : r = 1 <;> by_cases arg : r = 11 <;> simp_all [roundsRegs]

def offset (k : Fin 5) : UInt32 := 136 * k.val.toUInt32
def remaining (k : Fin 5) := 552 - offset k

def savedBase (live : Frame.Regs) (r : Reg) := if r = 19 then live 10 else live r
def backRegs (live : Frame.Regs) (r : Reg) :=
  if r = 10 then live 8 + 0xffffff78 else if r = 9 then live 9 + 136 else savedBase live r

structure Counter (k : Fin 5) (live : Frame.Regs) : Prop where
  rest : live 8 = remaining k
  pos : live 9 = offset k
  len : live 22 = 688
  threshold : live 23 = 135

theorem backRun {f} (code : BackCode f) (k : Fin 5) (live : Frame.Regs) (loop : Counter k live) :
    RV32Leaf.run f 5 ⟨0x600657b8,live⟩ =
      some ⟨if k.val < 4 then 0x60065796 else 0x600657ca,backRegs live⟩ := by
  obtain ⟨inc,save,guard,sub,test⟩ := code
  have within : ¬live 22 < live 9 + 136 := by
    rw [loop.len,loop.pos]; exact (by decide +kernel : ∀ j : Fin 5, ¬(688 : UInt32) < offset j + 136) k
  have repeatTest : live 23 < live 8 ↔ k.val < 4 := by
    rw [loop.threshold,loop.rest]; exact (by decide +kernel : ∀ j : Fin 5, 135 < remaining j ↔ j.val < 4) k
  rw [run_next inc,run_next save,run_next guard]
  simp [execute,State.read,State.write,Op.eval,within]
  rw [run_next sub,run_next test]
  simp [RV32Leaf.run,execute,State.read,State.write,repeatTest]
  constructor
  · by_cases h : k.val < 4 <;> simp [h]
  · funext r
    by_cases a : r=10
    · subst r; rfl
    by_cases b : r=9
    · subst r; rfl
    by_cases c : r=19
    · subst r; rfl
    simp [backRegs,savedBase,a,b,c]

theorem finalInvoke {f} (code : FinalCode f) (live : Frame.Regs) :
    ∃ last, RV32Leaf.run f 9 ⟨0x600657ca,live⟩ = some ⟨0x600640ee,last⟩ ∧
      last 1 = 0x600657e0 ∧ last 8 = live 8 ∧ last 9 = live 9 ∧ last 10 = live 21 ∧
      last 11 = live 22 ∧ last 12 = live 20 ∧ last 13 = 1 ∧ last 14 = live 9 ∧ last 15 = live 19 ∧
      last 16 = 0 ∧ Preserved live last := by
  obtain ⟨a,b,c,d,e,g,h,u,j⟩ := code
  rw [run_next a,run_next b,run_next c,run_next d,run_next e,run_next g,run_next h,run_next u,run_next j]
  simp [RV32Leaf.run,execute,State.read,State.write,Op.eval]
  provePreserved

private theorem backPreserved (live : Frame.Regs) : Preserved (savedBase live) (backRegs live) := by
  intro r h
  have bounds := (by decide +kernel : ∀ q : Reg, (q=2 ∨ q=3 ∨ q=4 ∨ 18 ≤ q ∧ q ≤ 27) → q ≠ 9 ∧ q ≠ 10) r h
  simp [backRegs,bounds.1,bounds.2]

/-- Assumptions on the actual state returned by roundsF. -/
structure Returned (k : Fin 5) (s : Machine) : Prop extends Counter k s.cpu.regs where
  pc : s.cpu.pc = 0x600657b8
  arena : s.cpu.regs 10 = Wipe.base
  tag : s.cpu.regs 20 = 1
  src : s.cpu.regs 21 = LeafFinal.src.off

structure AtXor (k : Fin 5) (before after : Machine) : Prop where
  pc : after.cpu.pc = 0x600640ee
  link : after.cpu.regs 1 = if k.val < 4 then 0x600657ae else 0x600657e0
  rest : after.cpu.regs 8 = if k.val < 4 then remaining k - 136 else remaining k
  index : after.cpu.regs 9 = offset k + 136
  src : after.cpu.regs 10 = LeafFinal.src.off
  len : after.cpu.regs 11 = 688
  tag : after.cpu.regs 12 = 1
  flag : after.cpu.regs 13 = if k.val < 4 then 0 else 1
  pos : after.cpu.regs 14 = offset k + 136
  arena : after.cpu.regs 15 = Wipe.base
  lane : after.cpu.regs 16 = 0
  kept : Preserved (savedBase before.cpu.regs) after.cpu.regs
  data : after.data = before.data

def steps (k : Fin 5) := if k.val < 4 then 15 else 14

theorem resume {f k s} (code : BackCode f) (again : WholeCall.Invoke f) (final : FinalCode f)
    (allowed : Writable) (returned : Returned k s) :
    ∃ after, RV32Memory.run f allowed (steps k) s = some after ∧ AtXor k s after := by
  obtain ⟨⟨p,l⟩,d⟩ := s
  obtain ⟨counter,rfl,arena,tag,src⟩ := returned
  change Counter k l at counter
  have back := backRun code k l counter
  by_cases more : k.val < 4
  · rw [ite_eq_left more] at back
    obtain ⟨r,ran,link,rest,idx,a,b,c,flag,pos,base,lane,kept⟩ := WholeCall.invoke again (backRegs l)
    refine ⟨⟨⟨0x600640ee,r⟩,d⟩,?_,rfl,?_,?_,?_,?_,?_,?_,?_,?_,?_,lane,(backPreserved l).trans kept,rfl⟩
    · rw [steps,ite_eq_left more]
      exact (RV32Memory.run_append (lift_run back allowed d) 10).trans (lift_run ran allowed d)
    all_goals dsimp only
    all_goals try rw [ite_eq_left more]
    · exact link
    · change r 8 = l 8 + 0xffffff78 at rest
      rw [rest,counter.rest,UInt32.sub_eq_add_neg]; rfl
    · exact idx.trans (congrArg (· + 136) counter.pos)
    · exact a.trans src
    · exact b.trans counter.len
    · exact c.trans tag
    · exact flag
    · exact pos.trans (congrArg (· + 136) counter.pos)
    · exact base.trans arena
  · rw [ite_eq_right more] at back
    obtain ⟨r,ran,link,rest,idx,a,b,c,flag,pos,base,lane,kept⟩ := finalInvoke final (backRegs l)
    refine ⟨⟨⟨0x600640ee,r⟩,d⟩,?_,rfl,?_,?_,?_,?_,?_,?_,?_,?_,?_,lane,(backPreserved l).trans kept,rfl⟩
    · rw [steps,ite_eq_right more]
      exact (RV32Memory.run_append (lift_run back allowed d) 9).trans (lift_run ran allowed d)
    all_goals dsimp only
    all_goals try rw [ite_eq_right more]
    · exact link
    · exact rest.trans counter.rest
    · exact idx.trans (congrArg (· + 136) counter.pos)
    · exact a.trans src
    · exact b.trans counter.len
    · exact c.trans tag
    · exact flag
    · exact pos.trans (congrArg (· + 136) counter.pos)
    · exact base.trans arena

theorem firstCounter {regs input s} (ready : WholeCall.Ready regs input s) : Counter 0 s.cpu.regs :=
  ⟨ready.remaining,ready.offset,ready.len,ready.threshold⟩

theorem nextCounter {k before after} (post : Returned k before) (entry : AtXor k before after)
    (more : k.val < 4) : Counter (k+1) after.cpu.regs := by
  obtain ⟨rest,pos⟩ := (by decide +kernel : ∀ j : Fin 5, j.val < 4 →
    remaining j - 136 = remaining (j+1) ∧ offset j + 136 = offset (j+1)) k more
  refine ⟨entry.rest.trans ((ite_eq_left more).trans rest),entry.index.trans pos,?_,?_⟩
  · exact (entry.kept 22 (.inr (.inr (.inr ⟨by decide,by decide⟩)))).trans post.len
  · exact (entry.kept 23 (.inr (.inr (.inr ⟨by decide,by decide⟩)))).trans post.threshold

theorem AtXor.stack {k before after} (entry : AtXor k before after) :
    after.cpu.regs 2 = before.cpu.regs 2 := entry.kept 2 (.inl rfl)

end LeanKey.Machine.WholeResume
#print axioms LeanKey.Machine.WholeResume.roundsRun
#print axioms LeanKey.Machine.WholeResume.backRun
#print axioms LeanKey.Machine.WholeResume.finalInvoke
#print axioms LeanKey.Machine.WholeResume.resume
#print axioms LeanKey.Machine.WholeResume.firstCounter
#print axioms LeanKey.Machine.WholeResume.nextCounter
#print axioms LeanKey.Machine.WholeResume.AtXor.stack
