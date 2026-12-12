import LeanNative.Semantics.RV32Memory
import verification.RV32Preserved
import Init.Data.UInt.Lemmas
import Lean.Elab.Tactic.Omega

set_option autoImplicit false

namespace LeanKey.Machine.Wipe

open LeanNative.RV32Leaf
open LeanNative.RV32Memory (Machine Bytes Writable put)
open LeanNative

def entry : UInt32 := 0x60074188
def boxPC : UInt32 := 0x60062444
def boxBytes : List UInt8 := [0x4d, 0x8d, 0x19, 0xe1, 0x05, 0x45, 0x82, 0x80, 0x00, 0x00]
def image : List UInt8 := [
  0x01, 0x45, 0x81, 0x45, 0x97, 0xe0, 0xfe, 0xff, 0xe7, 0x80, 0x80, 0x2b,
  0x37, 0x05, 0x00, 0x61, 0x93, 0x04, 0x05, 0x00, 0x63, 0x1e, 0x94, 0x08,
  0x23, 0x00, 0x05, 0x00, 0x13, 0x84, 0x14, 0x00, 0x41, 0x65, 0xaa, 0x94,
  0x01, 0x45, 0x81, 0x45, 0x97, 0xe0, 0xfe, 0xff, 0xe7, 0x80, 0x40, 0x29,
  0x23, 0x00, 0x04, 0x00, 0x05, 0x04, 0xe3, 0x17, 0x94, 0xfe, 0x01, 0x45,
  0x81, 0x45, 0x97, 0xe0, 0xfe, 0xff, 0xe7, 0x80, 0xe0, 0x27, 0x37, 0x05,
  0x00, 0x61, 0x13, 0x05, 0x05, 0x00, 0x85, 0x45, 0x23, 0x03, 0xb5, 0x28]

structure Code (fetch : Fetch) : Prop where
  body : Loaded fetch entry image
  runtime : Loaded fetch boxPC boxBytes

def called (regs : Reg → UInt32) (ret : UInt32) : Reg → UInt32 :=
  fun reg => if reg = 10 then 1 else if reg = 11 then 0 else if reg = 1 then ret else regs reg

local macro "consume " pc:num inst:term " using " bytes:ident : tactic =>
  `(tactic| (rw [run_next (inst := $inst) (by
               try simp [execute, State.read, State.write, Op.eval]
               change fetchInst _ $pc = _
               simp only [fetchInst, halfword, UInt32.reduceAdd, ($bytes)]; rfl)]))

local macro "proveCall " code:ident pc:num second:num upper:num link:num imm:num : tactic =>
  `(tactic| (obtain ⟨body, runtime⟩ := $code
             simp only [Loaded, image, entry, boxPC, boxBytes, UInt32.reduceAdd] at body runtime
             consume $pc (.li 10 0) using body
             consume $second (.li 11 0) using body
             consume $upper (.auipc 1 0xfffee000) using body
             consume $link (.jalr 1 1 $imm) using body
             consume 0x60062444 (.compact .or 10 10 11) using runtime
             consume 0x60062446 (.equality true false 10 0 6) using runtime
             consume 0x60062448 (.li 10 1) using runtime
             consume 0x6006244a (.jr 1) using runtime
             simp [run, execute, State.read, State.write, Op.eval]
             funext reg
             by_cases first : reg = 10
             · subst reg; rfl
             by_cases secondArg : reg = 11
             · subst reg; rfl
             by_cases linkReg : reg = 1
             · subst reg; rfl
             simp [called, first, secondArg, linkReg]))

set_option maxRecDepth 4096

theorem loop_call {fetch : Fetch} (code : Code fetch) (regs : Reg → UInt32) :
    run fetch 8 ⟨0x600741ac, regs⟩ = some ⟨0x600741b8, called regs 0x600741b8⟩ := by
  proveCall code 0x600741ac 0x600741ae 0x600741b0 0x600741b4 0x294

theorem first_call {fetch : Fetch} (code : Code fetch) (regs : Reg → UInt32) :
    run fetch 8 ⟨0x60074188, regs⟩ = some ⟨0x60074194, called regs 0x60074194⟩ := by
  proveCall code 0x60074188 0x6007418a 0x6007418c 0x60074190 0x2b8

theorem last_call {fetch : Fetch} (code : Code fetch) (regs : Reg → UInt32) :
    run fetch 8 ⟨0x600741c2, regs⟩ = some ⟨0x600741ce, called regs 0x600741ce⟩ := by
  proveCall code 0x600741c2 0x600741c4 0x600741c6 0x600741ca 0x27e

local macro "regAtPC " pc:num inst:term " using " bytes:ident : tactic =>
  `(tactic| (rw [RV32Memory.reg_next $inst (by
               try simp [execute, RV32Memory.write]
               change fetchInst _ $pc = _
               simp only [fetchInst, halfword, UInt32.reduceAdd, ($bytes)]; rfl)]))

local macro "storePC " pc:num inst:term " using " bytes:ident : tactic =>
  `(tactic| (rw [RV32Memory.store_next $inst]
             case notReg =>
               change fetchInst _ $pc = _
               simp only [fetchInst, halfword, UInt32.reduceAdd, ($bytes)]; rfl
             case decoded =>
               change RV32Memory.storeAt _ $pc = _
               simp only [RV32Memory.storeAt, halfword, UInt32.reduceAdd, ($bytes)]; rfl))

def bumped (regs : Reg → UInt32) (ret : UInt32) : Reg → UInt32 :=
  fun reg => if reg = 8 then regs 8 + 1 else called regs ret reg

private theorem bumped_preserved (regs : Reg → UInt32) (ret : UInt32) : Preserved regs (bumped regs ret) := by
  provePreserved

theorem iteration {fetch : Fetch} (code : Code fetch) (regs : Reg → UInt32)
    (data : Bytes) (allowed : Writable) (ok : allowed (regs 8) = true) :
    RV32Memory.run fetch allowed 11 ⟨⟨0x600741ac, regs⟩, data⟩ =
      some ⟨⟨if regs 8 + 1 = regs 9 then 0x600741c2 else 0x600741ac, bumped regs 0x600741b8⟩,
        put data (regs 8) 0⟩ := by
  rw [RV32Memory.run_append (RV32Memory.lift_run (loop_call code regs) allowed data) 3]
  have body := code.body
  simp only [Loaded, image, entry, UInt32.reduceAdd] at body
  storePC 0x600741b8 ⟨8, 0, 0⟩ using body
  case permitted => simp [RV32Memory.Store.address, State.read, called, ok]
  regAtPC 0x600741bc (.addi 8 1) using body
  regAtPC 0x600741be (.equality false false 8 9 0xffffffee) using body
  simp [RV32Memory.run, RV32Memory.write, RV32Memory.Store.address, execute,
    State.read, State.write, called]
  constructor
  · split <;> simp_all only [UInt32.reduceAdd]
  · funext reg
    by_cases same : reg = 8 <;> simp [same, bumped, called]

def base : UInt32 := 0x61000000
def limit : UInt32 := 0x61010000

def Permits (allowed : Writable) : Prop :=
  ∀ addr, base ≤ addr → addr < limit → allowed addr = true

local macro "bounds" : tactic =>
  `(tactic| (simp only [UInt32.le_iff_toNat_le, UInt32.lt_iff_toNat_lt,
              ← UInt32.toNat_inj] at *; omega))

def Iterates (fetch : Fetch) (pc exit ret : UInt32) : Prop :=
  ∀ (regs : Reg → UInt32) (data : Bytes) (allowed : Writable), allowed (regs 8) = true →
    RV32Memory.run fetch allowed 11 ⟨⟨pc, regs⟩, data⟩ =
      some ⟨⟨if regs 8 + 1 = regs 9 then exit else pc, bumped regs ret⟩, put data (regs 8) 0⟩

theorem loop {fetch : Fetch} {pc exit ret : UInt32} (step : Iterates fetch pc exit ret)
    (allowed : Writable) (permits : Permits allowed)
    (remaining : Nat) (regs : Reg → UInt32) (data : Bytes) (start : base ≤ regs 8)
    (stop : regs 9 = limit) (distance : (regs 8).toNat + (remaining + 1) = limit.toNat) :
    ∃ final, RV32Memory.run fetch allowed (11 * (remaining + 1)) ⟨⟨pc, regs⟩, data⟩ =
      some (⟨⟨exit, final⟩, fun addr =>
        if regs 8 ≤ addr ∧ addr < limit then 0 else data addr⟩ : Machine) ∧ Preserved regs final := by
  induction remaining generalizing regs data
  all_goals
    have inside : regs 8 < limit := by rw [UInt32.lt_iff_toNat_lt]; omega
    have next : (regs 8 + 1).toNat = (regs 8).toNat + 1 := by
      rw [UInt32.toNat_add, Nat.mod_eq_of_lt]
      · rfl
      · change (regs 8).toNat + 1 < 4294967296
        have bound : limit.toNat < 4294967296 := by decide
        omega
    have ran := step regs data allowed (permits _ start inside)
    rw [stop] at ran
  case zero =>
    have last : regs 8 + 1 = limit := by bounds
    rw [ite_eq_left last] at ran
    refine ⟨bumped regs ret, ?_, bumped_preserved regs ret⟩
    have exactRange : put data (regs 8) 0 = fun addr =>
        if regs 8 ≤ addr ∧ addr < limit then 0 else data addr := by
      funext addr
      unfold put
      by_cases below : addr < limit
      · simp only [below, and_true]
        split <;> split <;> first | rfl | bounds
      simp only [below, and_false, ↓reduceIte]
      split <;> first | rfl | bounds
    rw [exactRange] at ran
    exact ran
  case succ count ih =>
    have more : regs 8 + 1 ≠ limit := by intro same; rw [same] at next; omega
    rw [ite_eq_right more] at ran
    have bumped8 : bumped regs ret 8 = regs 8 + 1 := by rfl
    have bumped9 : bumped regs ret 9 = limit := stop
    obtain ⟨final, rest, kept⟩ := ih (bumped regs ret) (put data (regs 8) 0)
      (by rw [bumped8]; bounds) bumped9 (by rw [bumped8, next]; omega)
    refine ⟨final, ?_, (bumped_preserved regs ret).trans kept⟩
    rw [show 11 * (count + 1 + 1) = 11 + 11 * (count + 1) by omega,
      RV32Memory.run_append ran, rest]
    congr 2
    funext addr
    unfold put
    by_cases below : addr < limit
    · simp only [below, and_true]
      split <;> split <;> try split
      all_goals first | rfl | bounds
    simp only [below, and_false, ↓reduceIte]
    split <;> first | rfl | bounds

theorem begin_wipe {fetch : Fetch} (code : Code fetch) (allowed : Writable) (permits : Permits allowed)
    (regs : Reg → UInt32) (data : Bytes) (pointer : regs 8 = base) :
    ∃ next, RV32Memory.run fetch allowed 15 ⟨⟨entry, regs⟩, data⟩ =
      some (⟨⟨0x600741ac, next⟩, put data base 0⟩ : Machine) ∧ next 8 = base + 1 ∧ next 9 = limit ∧
      Preserved regs next := by
  unfold entry
  rw [RV32Memory.run_append (RV32Memory.lift_run (first_call code regs) allowed data) 7]
  have body := code.body
  simp only [Loaded, image, entry, UInt32.reduceAdd] at body
  regAtPC 0x60074194 (.immediate 10 0 0x61000000) using body
  regAtPC 0x60074198 (.immediate 9 10 0) using body
  regAtPC 0x6007419c (.equality false false 8 9 156) using body
  simp [execute, State.read, State.write, called, pointer, base]
  storePC 0x600741a0 ⟨10, 0, 0⟩ using body
  case permitted => exact permits base (by decide) (by decide)
  regAtPC 0x600741a4 (.immediate 8 9 1) using body
  regAtPC 0x600741a8 (.li 10 65536) using body
  regAtPC 0x600741aa (.compact .add 9 9 10) using body
  simp [RV32Memory.run, RV32Memory.write, RV32Memory.Store.address, execute,
    State.read, State.write, Op.eval, limit]
  provePreserved

theorem end_wipe {fetch : Fetch} (code : Code fetch) (allowed : Writable) (permits : Permits allowed)
    (regs : Reg → UInt32) (data : Bytes) :
    ∃ final, RV32Memory.run fetch allowed 12 ⟨⟨0x600741c2, regs⟩, data⟩ =
      some (⟨⟨0x600741dc, final⟩, put data (base + 646) 1⟩ : Machine) ∧ final 10 = base ∧ Preserved regs final := by
  rw [RV32Memory.run_append (RV32Memory.lift_run (last_call code regs) allowed data) 4]
  have body := code.body
  simp only [Loaded, image, entry, UInt32.reduceAdd] at body
  regAtPC 0x600741ce (.immediate 10 0 0x61000000) using body
  regAtPC 0x600741d2 (.immediate 10 10 0) using body
  regAtPC 0x600741d6 (.li 11 1) using body
  storePC 0x600741d8 ⟨10, 11, 646⟩ using body
  case permitted =>
    simp [RV32Memory.Store.address, execute, State.read, State.write]
    exact permits (base + 646) (by decide) (by decide)
  simp [RV32Memory.run, RV32Memory.write, RV32Memory.Store.address, execute,
    State.read, State.write, base]
  provePreserved

def refused (data : Bytes) (addr : UInt32) : UInt8 :=
  if addr = base + 646 then 1 else if base ≤ addr ∧ addr < limit then 0 else data addr

def cleared (data : Bytes) : Bytes := fun addr => if base ≤ addr ∧ addr < limit then 0 else data addr

theorem clear_tail {fetch : Fetch} {pc exit ret : UInt32} (step : Iterates fetch pc exit ret)
    (allowed : Writable) (permits : Permits allowed) (first : Reg → UInt32) (data : Bytes)
    (start : first 8 = base + 1) (stop : first 9 = limit) :
    ∃ last, RV32Memory.run fetch allowed (11 * (65534 + 1)) ⟨⟨pc, first⟩, put data base 0⟩ =
      some ⟨⟨exit, last⟩, cleared data⟩ ∧ Preserved first last := by
  obtain ⟨last, iterated, keptLoop⟩ := loop step allowed permits 65534 first (put data base 0)
    (by rw [start]; decide) stop (by rw [start]; decide)
  rw [start] at iterated
  have wiped : (fun addr => if base + 1 ≤ addr ∧ addr < limit then (0 : UInt8)
      else put data base 0 addr) = fun addr => if base ≤ addr ∧ addr < limit then 0 else data addr := by
    funext addr
    have next : (base + 1).toNat = base.toNat + 1 := by decide
    have inside : base < limit := by decide
    unfold put
    by_cases below : addr < limit
    · simp only [below, and_true]
      split <;> split <;> try split
      all_goals first | rfl | bounds
    simp only [below, and_false, ↓reduceIte]
    split <;> first | rfl | bounds
  rw [wiped] at iterated
  exact ⟨last, iterated, keptLoop⟩

theorem wipe {fetch : Fetch} (code : Code fetch) (allowed : Writable) (permits : Permits allowed)
    (regs : Reg → UInt32) (data : Bytes) (pointer : regs 8 = base) :
    ∃ final, RV32Memory.run fetch allowed 720912 ⟨⟨entry, regs⟩, data⟩ =
      some (⟨⟨0x600741dc, final⟩, refused data⟩ : Machine) ∧ final 10 = base ∧ Preserved regs final := by
  obtain ⟨first, began, start, stop, keptFirst⟩ := begin_wipe code allowed permits regs data pointer
  have step : Iterates fetch 0x600741ac 0x600741c2 0x600741b8 := iteration code
  obtain ⟨last, iterated, keptLoop⟩ := clear_tail step allowed permits first data start stop
  rw [RV32Memory.run_append began (11 * (65534 + 1) + 12), RV32Memory.run_append iterated 12]
  obtain ⟨final, ended, ret, keptEnd⟩ := end_wipe code allowed permits last _
  exact ⟨final, ended, ret, keptFirst.trans (keptLoop.trans keptEnd)⟩

end LeanKey.Machine.Wipe

#print axioms LeanKey.Machine.Wipe.loop_call
#print axioms LeanKey.Machine.Wipe.iteration
#print axioms LeanKey.Machine.Wipe.loop
#print axioms LeanKey.Machine.Wipe.clear_tail
#print axioms LeanKey.Machine.Wipe.wipe
