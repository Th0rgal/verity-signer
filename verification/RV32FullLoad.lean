import verification.RV32CopyBlock

set_option autoImplicit false

namespace LeanKey.Machine.FullLoad

open LeanNative LeanNative.RV32Leaf LeanNative.RV32Memory

structure Site where
  pc : UInt32
  temp : Reg
  dst : Reg
  disp : UInt32
  short : Bool

def site : Fin 7 → Site
  | 0 => ⟨0x60064ad8, 24, 10, 8, false⟩
  | 1 => ⟨0x60064caa, 9, 10, 9, false⟩
  | 2 => ⟨0x60064b12, 24, 10, 10, false⟩
  | 3 => ⟨0x60064ce4, 9, 25, 11, true⟩
  | 4 => ⟨0x60064b4e, 9, 22, 12, false⟩
  | 5 => ⟨0x60064d1e, 9, 24, 13, true⟩
  | 6 => ⟨0x60064b8a, 9, 10, 14, false⟩

def addrPC (s : Site) := s.pc + 24 + (if s.short then 2 else 4)
def next (i : Fin 7) := addrPC (site i) + 8

def Code (fetch : Fetch) (i : Fin 7) : Prop :=
  let s := site i
  fetchInst fetch s.pc = some (.alu .add 10 8 21) ∧
  fetchInst fetch (s.pc + 4) = some (.compact .add s.temp 0 8) ∧
  fetchInst fetch (s.pc + 6) = some (.immediate 8 10 s.disp) ∧
  CopyBlock.Call fetch (s.pc + 10) ∧
  fetchInst fetch (s.pc + 22) = some (.cshift false 8 16) ∧
  fetchInst fetch (s.pc + 24) = some (.equality s.short false 8 0 (0x60064dd4 - (s.pc + 24))) ∧
  fetchInst fetch (addrPC s) = some (.alu .add 10 18 s.temp) ∧
  fetchInst fetch (addrPC s + 4) = none ∧ storeAt fetch (addrPC s + 4) = none ∧
  stackAt fetch (addrPC s + 4) = none ∧ loadAt fetch (addrPC s + 4) = some ⟨10, s.dst, s.disp⟩

instance (fetch i) : Decidable (Code fetch i) := by unfold Code; dsimp only; infer_instance

def address (i : Fin 7) (live : Reg → UInt32) := live 18 + live 8 + (site i).disp

def registers (i : Fin 7) (live : Reg → UInt32) (data : Bytes) (r : Reg) :=
  if r = (site i).dst then (data (address i live)).toUInt32
  else if r = 10 then live 18 + live 8 else if r = 8 then 0
  else if r = (site i).temp then live 8 else Wipe.called live ((site i).pc + 22) r

theorem run {fetch : Fetch} {i : Fin 7} (code : Code fetch i)
    (runtime : Loaded fetch Wipe.boxPC Wipe.boxBytes) (allowed : Writable)
    (live : Reg → UInt32) (data : Bytes)
    (high : (live 8 + live 21 + (site i).disp) >>> 16 = 0)
    (readable : allowed (address i live) = true) :
    RV32Memory.run fetch allowed 15 ⟨⟨(site i).pc, live⟩, data⟩ =
      some ⟨⟨next i, registers i live data⟩, data⟩ := by
  have layout : ∀ j : Fin 7, ((site j).temp = 9 ∨ (site j).temp = 24) ∧ (site j).dst ≠ 0 := by decide
  obtain ⟨tmp, nz⟩ := layout i
  obtain ⟨add, mv, off, call, shift, branch, ptr, nr, ns, nt, lb⟩ := code
  let prepared := fun r : Reg => if r = 8 then live 8 + live 21 + (site i).disp else
    if r = (site i).temp then live 8 else if r = 10 then live 8 + live 21 else live r
  have prep : RV32Leaf.run fetch 3 ⟨(site i).pc, live⟩ = some ⟨(site i).pc + 10, prepared⟩ := by
    rw [run_next add, run_next mv, run_next (inst := .immediate 8 10 (site i).disp) (by
      simpa [execute, UInt32.add_assoc] using off)]
    rcases tmp with h | h <;> simp [RV32Leaf.run, execute, Op.eval, State.read, State.write, h, UInt32.add_assoc]
    all_goals funext r
    all_goals by_cases a : r = 8 <;> by_cases b : r = (site i).temp <;> by_cases c : r = 10 <;>
      simp_all [prepared, UInt32.add_assoc]
  let called := Wipe.called prepared ((site i).pc + 22)
  let addressed := fun r : Reg => if r = 10 then live 18 + live 8 else if r = 8 then 0 else called r
  have tmpEq := tmp
  have guard : called 8 >>> UInt32.ofNat (16 : Fin 32).val = 0 := high
  have ptrRun : RV32Leaf.run fetch 3 ⟨(site i).pc + 22, called⟩ = some ⟨addrPC (site i) + 4, addressed⟩ := by
    rw [run_next (state := ⟨(site i).pc + 22, called⟩) shift, run_next (inst := .equality (site i).short false 8 0 (0x60064dd4 - ((site i).pc + 24))) (by
      simpa only [execute, UInt32.add_assoc, UInt32.reduceAdd] using branch)]
    simp [execute, State.read, State.write, guard, UInt32.add_assoc]
    rw [run_next (inst := .alu .add 10 18 (site i).temp) (by simpa only [addrPC, UInt32.add_assoc] using ptr)]
    rcases tmpEq with h | h <;> simp [RV32Leaf.run, execute, Op.eval, State.read, State.write,
      addrPC, called, prepared, Wipe.called, h, UInt32.add_assoc]
    all_goals funext r
    all_goals by_cases a : r = 10 <;> by_cases b : r = 8 <;> simp [addressed, called, prepared, Wipe.called, *]
  have load : RV32Memory.run fetch allowed 1 ⟨⟨addrPC (site i) + 4, addressed⟩, data⟩ =
      some ⟨⟨next i, registers i live data⟩, data⟩ := by
    rw [load_next (state := ⟨⟨addrPC (site i) + 4, addressed⟩, data⟩) (allowed := allowed) _ nr ns nt lb (by exact readable)]
    simp [RV32Memory.run, readByte, State.read, State.write, Load.address, addressed, next, UInt32.add_assoc]
    funext r
    by_cases out : r = (site i).dst
    · subst r; simp [registers, nz, address, UInt32.add_assoc]
    · rcases tmpEq with h | h <;> by_cases t : r = (site i).temp
      all_goals first
        | subst r; simp [registers, called, prepared, Wipe.called, h, address, UInt32.add_assoc]
        | simp (config := {contextual := true}) [registers, called, prepared, Wipe.called, out, t]
  have box := lift_run (BoxCall.call runtime call prepared) allowed data
  simp only [UInt32.add_assoc, UInt32.reduceAdd] at box
  have entered := (RV32Memory.run_append (lift_run prep allowed data) 8).trans box
  exact (RV32Memory.run_append ((RV32Memory.run_append entered 3).trans (lift_run ptrRun allowed data)) 1).trans load

end LeanKey.Machine.FullLoad

#print axioms LeanKey.Machine.FullLoad.Code
#print axioms LeanKey.Machine.FullLoad.run
