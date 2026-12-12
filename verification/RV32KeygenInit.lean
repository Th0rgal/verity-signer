import verification.RV32BoxCall
import verification.RV32KeygenCall

set_option autoImplicit false

namespace LeanKey.Machine.KeygenInit

open LeanNative LeanNative.RV32Leaf

def entry : UInt32 := 0x6007083a
def target : UInt32 := 0x60065a6c
def image : List UInt8 := [
  0xaa, 0x84, 0x01, 0x45, 0x81, 0x45, 0x97, 0x20, 0xff, 0xff, 0xe7, 0x80, 0x40, 0xc0,
  0x37, 0x05, 0x00, 0x61, 0x13, 0x04, 0x05, 0x00, 0x63, 0x84, 0x84, 0x00, 0x6f, 0x30,
  0x40, 0x1b, 0x23, 0x03, 0x04, 0x28, 0xa5, 0x46, 0x22, 0x85, 0x81, 0x45, 0x01, 0x46,
  0x01, 0x47, 0x81, 0x47, 0x01, 0x48, 0x97, 0x50, 0xff, 0xff, 0xe7, 0x80, 0x20, 0x20]

def Args (regs : Frame.Regs) : Prop :=
  regs 1 = 0x60070872 ∧ regs 8 = Wipe.base ∧ regs 9 = Wipe.base ∧
  regs 10 = Wipe.base ∧ regs 11 = 0 ∧ regs 12 = 0 ∧ regs 13 = 9 ∧
  regs 14 = 0 ∧ regs 15 = 0 ∧ regs 16 = 0

local macro "consume " pc:num inst:term " using " bytes:ident : tactic =>
  `(tactic| (rw [run_next (inst := $inst) (by
               try simp [execute, State.read, State.write]
               change fetchInst _ $pc = _
               simp only [fetchInst, halfword, UInt32.reduceAdd, ($bytes)]; rfl)]))

set_option maxRecDepth 4096

theorem pointer {fetch : Fetch} (loaded : Loaded fetch entry image)
    (runtime : Loaded fetch Wipe.boxPC Wipe.boxBytes) (regs : Frame.Regs)
    (ptr : regs 10 = Wipe.base) :
    ∃ middle, run fetch 12 ⟨entry, regs⟩ = some ⟨0x60070858, middle⟩ ∧
      middle 8 = Wipe.base ∧ middle 9 = Wipe.base ∧ Preserved regs middle := by
  simp only [Loaded, image, entry, UInt32.reduceAdd] at loaded
  have code : BoxCall.Code fetch 0x6007083c 0xffff2000 0xfffffc04 := by
    unfold BoxCall.Code
    simp only [fetchInst, halfword, UInt32.reduceAdd, loaded]
    decide +kernel
  unfold entry
  consume 0x6007083a (.compact .add 9 0 10) using loaded
  simp only [execute, State.write, UInt32.reduceAdd]
  rw [run_append (BoxCall.call runtime code _) 3]
  consume 0x60070848 (.immediate 10 0 0x61000000) using loaded
  consume 0x6007084c (.immediate 8 10 0) using loaded
  consume 0x60070850 (.equality false true 9 8 8) using loaded
  simp [run, execute, Op.eval, State.read, State.write, Wipe.called, ptr, Wipe.base]
  provePreserved

theorem arguments {fetch : Fetch} (loaded : Loaded fetch entry image) (regs : Frame.Regs)
    (base : regs 8 = Wipe.base) (original : regs 9 = Wipe.base) :
    ∃ final, run fetch 9 ⟨0x6007085c, regs⟩ = some ⟨target, final⟩ ∧
      Args final ∧ Preserved regs final := by
  simp only [Loaded, image, entry, UInt32.reduceAdd] at loaded
  consume 0x6007085c (.li 13 9) using loaded
  consume 0x6007085e (.compact .add 10 0 8) using loaded
  consume 0x60070860 (.li 11 0) using loaded
  consume 0x60070862 (.li 12 0) using loaded
  consume 0x60070864 (.li 14 0) using loaded
  consume 0x60070866 (.li 15 0) using loaded
  consume 0x60070868 (.li 16 0) using loaded
  consume 0x6007086a (.auipc 1 0xffff5000) using loaded
  consume 0x6007086e (.jalr 1 1 0x202) using loaded
  simp [run, execute, Op.eval, State.read, State.write, Args, target, base, original]
  provePreserved

theorem init {fetch : Fetch} (loaded : Loaded fetch entry image)
    (runtime : Loaded fetch Wipe.boxPC Wipe.boxBytes) (regs : Frame.Regs)
    (ptr : regs 10 = Wipe.base) (data : RV32Memory.Bytes)
    (allowed : RV32Memory.Writable) (permits : Wipe.Permits allowed) :
    ∃ final, RV32Memory.run fetch allowed 22 ⟨⟨entry, regs⟩, data⟩ =
      some ⟨⟨target, final⟩, RV32Memory.put data (Wipe.base + 646) 0⟩ ∧
      Args final ∧ Preserved regs final := by
  obtain ⟨middle, first, base, original, stable⟩ := pointer loaded runtime regs ptr
  obtain ⟨final, last, args, kept⟩ := arguments loaded middle base original
  refine ⟨final, ?_, args, stable.trans kept⟩
  rw [RV32Memory.run_append (RV32Memory.lift_run first allowed data) 10]
  simp only [Loaded, image, entry, UInt32.reduceAdd] at loaded
  rw [RV32Memory.store_next ⟨8, 0, 646⟩]
  case notReg =>
    change fetchInst fetch 0x60070858 = _
    simp only [fetchInst, halfword, UInt32.reduceAdd, loaded]; rfl
  case decoded =>
    change RV32Memory.storeAt fetch 0x60070858 = _
    simp only [RV32Memory.storeAt, halfword, UInt32.reduceAdd, loaded]; rfl
  case permitted =>
    change allowed (middle 8 + 646) = true
    rw [base]; exact permits _ (by decide) (by decide)
  simp only [RV32Memory.write, RV32Memory.Store.address, State.read, base, UInt32.reduceAdd]
  exact RV32Memory.lift_run last allowed _

end LeanKey.Machine.KeygenInit

#print axioms LeanKey.Machine.KeygenInit.init
