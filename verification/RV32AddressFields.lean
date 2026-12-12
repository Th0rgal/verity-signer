import verification.RV32BoxCall

set_option autoImplicit false

namespace LeanKey.Machine.AddressFields

open LeanNative LeanNative.RV32Leaf
open RV32Memory (Bytes Writable put)

local macro "callAt " pc:num imm:num rest:num " using " fetch:ident bytes:ident runtime:ident : tactic =>
  `(tactic| (have code : BoxCall.Code $fetch $pc 0xffffc000 $imm := by
               unfold BoxCall.Code
               simp only [fetchInst, halfword, UInt32.reduceAdd, ($bytes)]
               decide +kernel
             try simp only [execute, RV32Memory.write, UInt32.reduceAdd]
             rw [RV32Memory.run_append (RV32Memory.lift_run (BoxCall.call $runtime code _) _ _) $rest]))

local macro "storeAt " pc:num src:num off:num " using " bytes:ident ptr:ident permits:ident : tactic =>
  `(tactic| (rw [RV32Memory.store_next ⟨8, $src, $off⟩]
             case notReg =>
               change fetchInst _ $pc = _
               simp only [fetchInst, halfword, UInt32.reduceAdd, ($bytes)]; rfl
             case decoded =>
               change RV32Memory.storeAt _ $pc = _
               simp only [RV32Memory.storeAt, halfword, UInt32.reduceAdd, ($bytes)]; rfl
             case permitted =>
               simp [RV32Memory.Store.address, RV32Memory.write, execute, State.read,
                 State.write, Wipe.called, ($ptr)]
               apply $permits <;> decide))

namespace Layer

def entry : UInt32 := 0x60065ce6
def image : List UInt8 := [
  0x23, 0x07, 0x54, 0x2d,
  0x01, 0x45, 0x81, 0x45, 0x97, 0xc0, 0xff, 0xff, 0xe7, 0x80, 0x60, 0x75,
  0x01, 0x45, 0x81, 0x45, 0x97, 0xc0, 0xff, 0xff, 0xe7, 0x80, 0xa0, 0x74,
  0x01, 0x45, 0x81, 0x45, 0x97, 0xc0, 0xff, 0xff, 0xe7, 0x80, 0xe0, 0x73,
  0x01, 0x45, 0x81, 0x45, 0x97, 0xc0, 0xff, 0xff, 0xe7, 0x80, 0x20, 0x73,
  0x01, 0x45, 0x81, 0x45, 0x97, 0xc0, 0xff, 0xff, 0xe7, 0x80, 0x60, 0x72]

theorem run {fetch : Fetch} (loaded : Loaded fetch entry image)
    (runtime : Loaded fetch Wipe.boxPC Wipe.boxBytes) (regs : Reg → UInt32)
    (data : Bytes) (allowed : Writable) (ptr : regs 8 = Wipe.base) (permits : Wipe.Permits allowed) :
    ∃ final, RV32Memory.run fetch allowed 41 ⟨⟨entry, regs⟩, data⟩ =
      some ⟨⟨0x60065d26, final⟩, put data (Wipe.base + 718) (regs 21).toUInt8⟩ ∧
      Preserved regs final ∧ final 8 = Wipe.base := by
  unfold entry at *
  simp only [Loaded, image, UInt32.reduceAdd] at loaded
  storeAt 0x60065ce6 21 718 using loaded ptr permits
  callAt 0x60065cea 0x756 32 using fetch loaded runtime
  callAt 0x60065cf6 0x74a 24 using fetch loaded runtime
  callAt 0x60065d02 0x73e 16 using fetch loaded runtime
  callAt 0x60065d0e 0x732 8 using fetch loaded runtime
  callAt 0x60065d1a 0x726 0 using fetch loaded runtime
  simp [RV32Memory.run, RV32Memory.Store.address, State.read, Wipe.called, ptr]
  provePreserved

end Layer

namespace Kind

def entry : UInt32 := 0x60065d72
def image : List UInt8 := [
  0x01, 0x45, 0x81, 0x45, 0x97, 0xc0, 0xff, 0xff, 0xe7, 0x80, 0xe0, 0x6c,
  0xa3, 0x0b, 0x34, 0x2d]

theorem run {fetch : Fetch} (loaded : Loaded fetch entry image)
    (runtime : Loaded fetch Wipe.boxPC Wipe.boxBytes) (regs : Reg → UInt32)
    (data : Bytes) (allowed : Writable) (ptr : regs 8 = Wipe.base) (permits : Wipe.Permits allowed) :
    ∃ final, RV32Memory.run fetch allowed 9 ⟨⟨entry, regs⟩, data⟩ =
      some ⟨⟨0x60065d82, final⟩, put data (Wipe.base + 727) (regs 19).toUInt8⟩ ∧
      Preserved regs final ∧ final 8 = Wipe.base := by
  unfold entry at *
  simp only [Loaded, image, UInt32.reduceAdd] at loaded
  callAt 0x60065d72 0x6ce 1 using fetch loaded runtime
  storeAt 0x60065d7e 19 727 using loaded ptr permits
  simp [RV32Memory.run, RV32Memory.write, RV32Memory.Store.address, State.read,
    Wipe.called, ptr]
  provePreserved

end Kind

end LeanKey.Machine.AddressFields

#print axioms LeanKey.Machine.AddressFields.Layer.run
#print axioms LeanKey.Machine.AddressFields.Kind.run
