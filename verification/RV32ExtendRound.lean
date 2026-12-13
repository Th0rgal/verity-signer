import LeanNative.Semantics.RV32Memory

set_option autoImplicit false
set_option maxHeartbeats 350000
namespace LeanKey.Machine.ExtendRound
open LeanNative LeanNative.RV32Leaf LeanNative.RV32Memory

def addrPC (i : Fin 8) : UInt32 :=
  if i = 0 then 0x60071238 else 0x600716ea + (0x4ae * (i.val - 1)).toUInt32

def hashPC (i : Fin 8) : UInt32 := 0x600716d0 + (0x4ae * i.val).toUInt32

def addrLink (i : Fin 8) := addrPC i + 20
def hashLink (i : Fin 8) := hashPC i + 26

private def upper (pc target : UInt32) := (target - pc + 0x800) &&& 0xfffff000
private def lower (pc target : UInt32) := target - (pc + upper pc target)

def AddrCode (f : Fetch) (i : Fin 8) : Prop :=
  fetchInst f (addrPC i) = some (.li 11 2) ∧
  fetchInst f (addrPC i + 2) = some (.li 13 2) ∧
  fetchInst f (addrPC i + 4) = some (.li 15 (11+i.val.toUInt32)) ∧
  fetchInst f (addrPC i + 6) = some (.li 12 0) ∧
  fetchInst f (addrPC i + 8) = some (.li 14 0) ∧
  fetchInst f (addrPC i + 10) = some (.li 16 0) ∧
  fetchInst f (addrPC i + 12) = some (.auipc 1 (upper (addrPC i + 12) 0x60065a6c)) ∧
  fetchInst f (addrPC i + 16) = some (.jalr 1 1 (lower (addrPC i + 12) 0x60065a6c))

instance (f i) : Decidable (AddrCode f i) := by unfold AddrCode; infer_instance

def addrRegs (i : Fin 8) (live : Reg → UInt32) (r : Reg) :=
  if r = 1 then addrLink i else
  if r = 16 then 0 else
  if r = 14 then 0 else
  if r = 12 then 0 else
  if r = 15 then 11+i.val.toUInt32 else
  if r = 13 then 2 else
  if r = 11 then 2 else live r

private theorem consume {f : Fetch} {pc : UInt32} {inst : Inst} (live : Reg → UInt32)
    (fuel : Nat) (decoded : fetchInst f pc = some inst) :
    RV32Leaf.run f (fuel+1) ⟨pc, live⟩ = RV32Leaf.run f fuel (execute ⟨pc,live⟩ inst) :=
  run_next decoded

private theorem addrSteps {f : Fetch} {pc u v height: UInt32}
    (a : fetchInst f (pc) = some (.li 11 2))
    (b : fetchInst f (pc + 2) = some (.li 13 2))
    (c : fetchInst f (pc + 4) = some (.li 15 (height)))
    (d : fetchInst f (pc + 6) = some (.li 12 0))
    (e : fetchInst f (pc + 8) = some (.li 14 0))
    (g : fetchInst f (pc + 10) = some (.li 16 0))
    (h : fetchInst f (pc + 12) = some (.auipc 1 (u)))
    (j : fetchInst f (pc + 16) = some (.jalr 1 1 (v)))
    (target : (pc + (12 + u) + v) &&& 0xfffffffe = 0x60065a6c) (live : Reg → UInt32) :
    RV32Leaf.run f 8 ⟨pc,live⟩ = some ⟨0x60065a6c,fun r =>
  if r = 1 then pc + 20 else
  if r = 16 then 0 else
  if r = 14 then 0 else
  if r = 12 then 0 else
  if r = 15 then height else
  if r = 13 then 2 else
  if r = 11 then 2 else live r⟩ := by
  rw [consume _ _ a]
  dsimp only [execute,State.write]
  rw [consume _ _ b]
  dsimp only [execute,State.write,State.read]
  simp only [UInt32.add_assoc,UInt32.reduceAdd]
  rw [consume _ _ c]
  dsimp only [execute,State.write,State.read]
  simp only [UInt32.add_assoc,UInt32.reduceAdd]
  rw [consume _ _ d]
  dsimp only [execute,State.write,State.read]
  simp only [UInt32.add_assoc,UInt32.reduceAdd]
  rw [consume _ _ e]
  dsimp only [execute,State.write,State.read]
  simp only [UInt32.add_assoc,UInt32.reduceAdd]
  rw [consume _ _ g]
  dsimp only [execute,State.write,State.read]
  simp only [UInt32.add_assoc,UInt32.reduceAdd]
  rw [consume _ _ h]
  dsimp only [execute,State.write,State.read]
  simp only [UInt32.add_assoc,UInt32.reduceAdd]
  rw [consume _ _ j]
  simp [RV32Leaf.run,execute,State.read,State.write,UInt32.add_assoc] at target ⊢
  refine ⟨target,?_⟩
  funext r
  by_cases h1 : r = 1
  · subst r; rfl
  by_cases h16 : r = 16
  · subst r; rfl
  by_cases h14 : r = 14
  · subst r; rfl
  by_cases h12 : r = 12
  · subst r; rfl
  by_cases h15 : r = 15
  · subst r; rfl
  by_cases h13 : r = 13
  · subst r; rfl
  by_cases h11 : r = 11
  · subst r; rfl
  simp [h1,h16,h14,h12,h15,h13,h11]

theorem addrRun {f} {i : Fin 8} (code : AddrCode f i) (allowed : Writable)
    (live : Reg → UInt32) (data : Bytes) :
    RV32Memory.run f allowed 8 ⟨⟨addrPC i,live⟩,data⟩ =
      some ⟨⟨0x60065a6c,addrRegs i live⟩,data⟩ := by
  obtain ⟨a,b,c,d,e,g,h,j⟩ := code
  have target : (addrPC i + (12 + upper (addrPC i + 12) 0x60065a6c) + lower (addrPC i + 12) 0x60065a6c) &&& 0xfffffffe = 0x60065a6c :=
    (by decide +kernel : ∀ i : Fin 8, (addrPC i + (12 + upper (addrPC i + 12) 0x60065a6c) + lower (addrPC i + 12) 0x60065a6c) &&& 0xfffffffe = 0x60065a6c) i
  exact lift_run (addrSteps a b c d e g h j target live) allowed data


def HashCode (f : Fetch) (i : Fin 8) : Prop :=
  fetchInst f (hashPC i) = some (.li 10 1) ∧
  fetchInst f (hashPC i + 2) = some (.immediate 11 0 700) ∧
  fetchInst f (hashPC i + 6) = some (.immediate 12 0 76) ∧
  fetchInst f (hashPC i + 10) = some (.immediate 13 0 610) ∧
  fetchInst f (hashPC i + 14) = some (.li 14 18) ∧
  fetchInst f (hashPC i + 16) = some (.compact .add 15 0 8) ∧
  fetchInst f (hashPC i + 18) = some (.auipc 1 (upper (hashPC i + 18) 0x60064dd6)) ∧
  fetchInst f (hashPC i + 22) = some (.jalr 1 1 (lower (hashPC i + 18) 0x60064dd6))

instance (f i) : Decidable (HashCode f i) := by unfold HashCode; infer_instance

def hashRegs (i : Fin 8) (live : Reg → UInt32) (r : Reg) :=
  if r = 1 then hashLink i else
  if r = 15 then live 8 else
  if r = 14 then 18 else
  if r = 13 then 610 else
  if r = 12 then 76 else
  if r = 11 then 700 else
  if r = 10 then 1 else live r

private theorem hashSteps {f : Fetch} {pc u v : UInt32}
    (a : fetchInst f (pc) = some (.li 10 1))
    (b : fetchInst f (pc + 2) = some (.immediate 11 0 700))
    (c : fetchInst f (pc + 6) = some (.immediate 12 0 76))
    (d : fetchInst f (pc + 10) = some (.immediate 13 0 610))
    (e : fetchInst f (pc + 14) = some (.li 14 18))
    (g : fetchInst f (pc + 16) = some (.compact .add 15 0 8))
    (h : fetchInst f (pc + 18) = some (.auipc 1 (u)))
    (j : fetchInst f (pc + 22) = some (.jalr 1 1 (v)))
    (target : (pc + (18 + u) + v) &&& 0xfffffffe = 0x60064dd6) (live : Reg → UInt32) :
    RV32Leaf.run f 8 ⟨pc,live⟩ = some ⟨0x60064dd6,fun r =>
  if r = 1 then pc + 26 else
  if r = 15 then live 8 else
  if r = 14 then 18 else
  if r = 13 then 610 else
  if r = 12 then 76 else
  if r = 11 then 700 else
  if r = 10 then 1 else live r⟩ := by
  rw [consume _ _ a]
  dsimp only [execute,State.write]
  rw [consume _ _ b]
  dsimp only [execute,State.write,State.read]
  simp only [UInt32.add_assoc,UInt32.reduceAdd]
  rw [consume _ _ c]
  dsimp only [execute,State.write,State.read]
  simp only [UInt32.add_assoc,UInt32.reduceAdd]
  rw [consume _ _ d]
  dsimp only [execute,State.write,State.read]
  simp only [UInt32.add_assoc,UInt32.reduceAdd]
  rw [consume _ _ e]
  dsimp only [execute,State.write,State.read]
  simp only [UInt32.add_assoc,UInt32.reduceAdd]
  rw [consume _ _ g]
  dsimp only [execute,State.write,State.read]
  simp only [UInt32.add_assoc,UInt32.reduceAdd]
  rw [consume _ _ h]
  dsimp only [execute,State.write,State.read]
  simp only [UInt32.add_assoc,UInt32.reduceAdd]
  rw [consume _ _ j]
  simp [RV32Leaf.run,execute,State.read,State.write,Op.eval,UInt32.add_assoc] at target ⊢
  refine ⟨target,?_⟩
  funext r
  by_cases h1 : r = 1
  · subst r; rfl
  by_cases h15 : r = 15
  · subst r; rfl
  by_cases h14 : r = 14
  · subst r; rfl
  by_cases h13 : r = 13
  · subst r; rfl
  by_cases h12 : r = 12
  · subst r; rfl
  by_cases h11 : r = 11
  · subst r; rfl
  by_cases h10 : r = 10
  · subst r; rfl
  simp [h1,h15,h14,h13,h12,h11,h10]

theorem hashRun {f} {i : Fin 8} (code : HashCode f i) (allowed : Writable)
    (live : Reg → UInt32) (data : Bytes) :
    RV32Memory.run f allowed 8 ⟨⟨hashPC i,live⟩,data⟩ =
      some ⟨⟨0x60064dd6,hashRegs i live⟩,data⟩ := by
  obtain ⟨a,b,c,d,e,g,h,j⟩ := code
  have target : (hashPC i + (18 + upper (hashPC i + 18) 0x60064dd6) + lower (hashPC i + 18) 0x60064dd6) &&& 0xfffffffe = 0x60064dd6 :=
    (by decide +kernel : ∀ i : Fin 8, (hashPC i + (18 + upper (hashPC i + 18) 0x60064dd6) + lower (hashPC i + 18) 0x60064dd6) &&& 0xfffffffe = 0x60064dd6) i
  exact lift_run (hashSteps a b c d e g h j target live) allowed data

end LeanKey.Machine.ExtendRound
#print axioms LeanKey.Machine.ExtendRound.addrRun
#print axioms LeanKey.Machine.ExtendRound.hashRun
