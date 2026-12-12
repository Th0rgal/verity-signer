import LeanNative.Semantics.RV32Memory
import verification.RV32Acknowledge
import verification.RV32Coherent
import verification.RV32Wipe

set_option autoImplicit false

namespace LeanKey.Machine.Frame

open LeanNative LeanNative.RV32Leaf
open LeanNative.RV32Memory (Writable wordAllowed stackExec StackOp)

def entry : UInt32 := 0x60074158
def header : List UInt8 := [0x41, 0x11, 0x06, 0xc6, 0x22, 0xc4, 0x26, 0xc2]
def restore : List UInt8 := [0xb2, 0x40, 0x22, 0x44, 0x92, 0x44, 0x41, 0x01]
def ret : List UInt8 := [0x82, 0x80]
def tailJump : List UInt8 := [0x17, 0x03, 0x00, 0x00, 0x67, 0x00, 0xc3, 0x86]
def finishPC : UInt32 := 0x60073a9c

structure Layout (fetch : Fetch) : Prop where
  prologue : Loaded fetch entry header
  gate : Loaded fetch Coherent.entry Coherent.image
  wipe : Wipe.Code fetch
  popReject : Loaded fetch 0x600741dc restore
  returnPC : Loaded fetch 0x600741e4 ret
  ack : Loaded fetch inlineEntry inlineBytes
  popAccept : Loaded fetch 0x60074228 restore
  jump : Loaded fetch 0x60074230 tailJump

abbrev Regs := Reg → UInt32

def sp (regs : Regs) := regs 2 + 0xfffffff0

def pushed (regs : Regs) : Regs := fun reg => if reg = 2 then sp regs else regs reg

def saved (regs : Regs) (data : RV32Memory.Bytes) : RV32Memory.Bytes :=
  let first := RV32Word.store data (sp regs + 12) (regs 1)
  let second := RV32Word.store first (sp regs + 8) (regs 8)
  RV32Word.store second (sp regs + 4) (regs 9)

def Accessible (allowed : Writable) (regs : Regs) : Prop :=
  wordAllowed allowed (sp regs + 12) = true ∧ wordAllowed allowed (sp regs + 8) = true ∧
    wordAllowed allowed (sp regs + 4) = true

def Intact (regs : Regs) (data : RV32Memory.Bytes) : Prop :=
  RV32Word.load data (sp regs + 12) = regs 1 ∧ RV32Word.load data (sp regs + 8) = regs 8 ∧
    RV32Word.load data (sp regs + 4) = regs 9

theorem saved_intact (regs : Regs) (data : RV32Memory.Bytes) : Intact regs (saved regs data) := by
  unfold Intact saved
  dsimp only
  refine ⟨?_, ?_, RV32Word.load_store ..⟩
  · refine Eq.trans ?_ (RV32Word.load_store data (sp regs + 12) _)
    apply RV32Word.load_congr <;> simp [RV32Word.store, UInt32.add_assoc]
  · refine Eq.trans ?_ (RV32Word.load_store (RV32Word.store data (sp regs + 12) (regs 1)) (sp regs + 8) _)
    apply RV32Word.load_congr <;> simp [RV32Word.store, UInt32.add_assoc]

local macro "stackInsn " op:term " with " bytes:ident " via " access:ident : tactic =>
  `(tactic| (rw [RV32Memory.stack_next $op]
             case notReg =>
               try simp [stackExec, execute, State.write]
               simp only [fetchInst, halfword, UInt32.reduceAdd,
                 UInt32.add_assoc, ($bytes)]; rfl
             case notByte =>
               try simp [stackExec, execute, State.write]
               simp only [RV32Memory.storeAt, halfword,
                 UInt32.reduceAdd, UInt32.add_assoc, ($bytes)]; rfl
             case decoded =>
               try simp [stackExec, execute, State.write]
               simp only [RV32Memory.stackAt, halfword,
                 UInt32.reduceAdd, UInt32.add_assoc, ($bytes)]; rfl
             case permitted =>
               simpa [stackExec, StackOp.address, execute, State.read, State.write, sp, *] using $access))

set_option maxRecDepth 4096

theorem enter {fetch : Fetch} (loaded : Loaded fetch entry header) (regs : Regs) (data : RV32Memory.Bytes)
    (allowed : Writable) (access : Accessible allowed regs) :
    RV32Memory.run fetch allowed 4 ⟨⟨entry, regs⟩, data⟩ =
      some ⟨⟨0x60074160, pushed regs⟩, saved regs data⟩ := by
  obtain ⟨ra, save0, save1⟩ := access
  simp only [Loaded, entry, header, UInt32.reduceAdd] at loaded
  unfold entry
  rw [RV32Memory.reg_next (.addi 2 0xfffffff0) (by
    change fetchInst fetch 0x60074158 = _
    simp only [fetchInst, halfword, UInt32.reduceAdd, loaded]
    exact (by decide +kernel : decode16 0x1141 = some (.addi 2 0xfffffff0)))]
  stackInsn ⟨true, 1, 12⟩ with loaded via ra
  stackInsn ⟨true, 8, 8⟩ with loaded via save0
  stackInsn ⟨true, 9, 4⟩ with loaded via save1
  simp [RV32Memory.run, stackExec, StackOp.address, execute, State.read, State.write, saved, sp]
  funext reg
  by_cases same : reg = 2 <;> simp [pushed, sp, same]

def restored (original current : Regs) : Regs := fun reg =>
  if reg = 2 ∨ reg = 1 ∨ reg = 8 ∨ reg = 9 then original reg else current reg

local macro "restoreStack " bytes:ident " via " access:ident " intact " intact:ident
    " spEq " same:ident : tactic =>
  `(tactic| (obtain ⟨ra, save0, save1⟩ := $access
             obtain ⟨link, old0, old1⟩ := $intact
             have body := $bytes
             simp only [Loaded, restore, UInt32.reduceAdd] at body
             stackInsn ⟨false, 1, 12⟩ with body via ra
             stackInsn ⟨false, 8, 8⟩ with body via save0
             stackInsn ⟨false, 9, 4⟩ with body via save1
             rw [RV32Memory.reg_next (.addi 2 16) (by
               simp [stackExec, State.write]
               simp only [fetchInst, halfword, UInt32.reduceAdd, body]; rfl)]
             simp [RV32Memory.run, stackExec, StackOp.address, execute, State.read, State.write,
               ($same), link, old0, old1]
             funext reg
             by_cases stack : reg = 2
             · simp [stack, restored, sp, UInt32.add_assoc]
             by_cases retReg : reg = 1
             · simp [retReg, restored]
             by_cases firstReg : reg = 8
             · simp [firstReg, restored]
             by_cases secondReg : reg = 9 <;> simp [restored, stack, retReg, firstReg, secondReg]))

theorem pop_refusal {fetch : Fetch} (loaded : Loaded fetch 0x600741dc restore)
    (original current : Regs) (data : RV32Memory.Bytes) (allowed : Writable) (access : Accessible allowed original)
    (slots : Intact original data) (same : current 2 = sp original) :
    RV32Memory.run fetch allowed 4 ⟨⟨0x600741dc, current⟩, data⟩ =
      some ⟨⟨0x600741e4, restored original current⟩, data⟩ := by
  restoreStack loaded via access intact slots spEq same

theorem pop_sign {fetch : Fetch} (loaded : Loaded fetch 0x60074228 restore)
    (original current : Regs) (data : RV32Memory.Bytes) (allowed : Writable) (access : Accessible allowed original)
    (slots : Intact original data) (same : current 2 = sp original) :
    RV32Memory.run fetch allowed 4 ⟨⟨0x60074228, current⟩, data⟩ =
      some ⟨⟨0x60074230, restored original current⟩, data⟩ := by
  restoreStack loaded via access intact slots spEq same

theorem return_link {fetch : Fetch} (loaded : Loaded fetch 0x600741e4 ret) (regs : Regs) :
    run fetch 1 ⟨0x600741e4, regs⟩ = some ⟨regs 1 &&& 0xfffffffe, regs⟩ := by
  simp only [Loaded, ret, UInt32.reduceAdd] at loaded
  rw [run_next (inst := .jr 1) (by
    change fetchInst fetch 0x600741e4 = _
    simp only [fetchInst, halfword, UInt32.reduceAdd, loaded]; rfl)]
  rfl

def tailRegs (regs : Regs) : Regs := fun reg => if reg = 6 then 0x60074230 else regs reg

theorem tail_call {fetch : Fetch} (loaded : Loaded fetch 0x60074230 tailJump) (regs : Regs) :
    run fetch 2 ⟨0x60074230, regs⟩ = some ⟨finishPC, tailRegs regs⟩ := by
  simp only [Loaded, tailJump, UInt32.reduceAdd] at loaded
  rw [run_next (inst := .auipc 6 0) (by
    change fetchInst fetch 0x60074230 = _
    simp only [fetchInst, halfword, UInt32.reduceAdd, loaded]; rfl)]
  rw [run_next (inst := .jalr 0 6 0xfffff86c) (by
    change fetchInst fetch 0x60074234 = _
    simp only [fetchInst, halfword, UInt32.reduceAdd, loaded]; rfl)]
  simp [run, execute, State.read, State.write, finishPC]
  funext reg
  by_cases temp : reg = 6 <;> simp [tailRegs, temp]

end LeanKey.Machine.Frame

#print axioms LeanKey.Machine.Frame.saved_intact
#print axioms LeanKey.Machine.Frame.enter
#print axioms LeanKey.Machine.Frame.pop_refusal
#print axioms LeanKey.Machine.Frame.pop_sign
#print axioms LeanKey.Machine.Frame.return_link
#print axioms LeanKey.Machine.Frame.tail_call
