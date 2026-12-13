import verification.RV32RhoFetch
import LeanNative.Semantics.RV32Block

set_option autoImplicit false

namespace LeanKey.Machine.ReadSlice

open LeanNative LeanNative.RV32Leaf LeanNative.RV32Memory LeanNative.RV32Block

inductive Event where
  | box
  | read (src dst : Reg) (off : UInt32)
  | assign (a : Assignment)

def atPC (fetch : Fetch) (pc : UInt32) : Event → Bool
  | .box => decide (CopyBlock.Call fetch pc)
  | .read src dst off => decide (RhoFetch.Code fetch pc src dst off none)
  | .assign a => matchesAt fetch pc a

def nextPC (pc : UInt32) : Event → UInt32
  | .box => pc + 12
  | .read .. => pc + 4
  | .assign a => pc + width a.action

def cost : Event → Nat
  | .box => 8
  | _ => 1

def applyOne (data : Bytes) (pc : UInt32) (live : Reg → UInt32) : Event → Reg → UInt32
  | .box => Wipe.called live (pc + 12)
  | .read src dst off => RhoFetch.regs live dst (data ((State.mk pc live).read src + off)).toUInt32
  | .assign a => update (fun off => RV32Word.load data (live 2 + off)) live a

def access (allowed : Writable) (pc : UInt32) (live : Reg → UInt32) : Event → Prop
  | .box => True
  | .read src _ off => allowed ((State.mk pc live).read src + off) = true
  | .assign a => Permits allowed (live 2) [a]

theorem one {fetch : Fetch} (runtime : Loaded fetch Wipe.boxPC Wipe.boxBytes) {pc : UInt32}
    {allowed : Writable} (data : Bytes) (live : Reg → UInt32) (event : Event)
    (code : atPC fetch pc event = true) (permit : access allowed pc live event) :
    RV32Memory.run fetch allowed (cost event) ⟨⟨pc, live⟩, data⟩ =
      some ⟨⟨nextPC pc event, applyOne data pc live event⟩, data⟩ := by
  cases event with
  | box =>
    have call : CopyBlock.Call fetch pc := of_decide_eq_true code
    exact lift_run (BoxCall.call runtime call live) allowed data
  | read src dst off =>
    exact RhoFetch.run (pc := pc) (src := src) (dst := dst) (off := off) (slot := none)
      (of_decide_eq_true code) allowed live data _ rfl permit trivial
  | assign a =>
    exact validate (regs := live) (block := [a]) (pc := pc) (by simpa [check, atPC] using code)
      permit data

def checked (fetch : Fetch) : UInt32 → List Event → Bool
  | _, [] => true
  | pc, event :: rest => atPC fetch pc event && checked fetch (nextPC pc event) rest

def permits (allowed : Writable) (data : Bytes) : UInt32 → (Reg → UInt32) → List Event → Prop
  | _, _, [] => True
  | pc, live, event :: rest => access allowed pc live event ∧
      permits allowed data (nextPC pc event) (applyOne data pc live event) rest

def steps : List Event → Nat
  | [] => 0
  | event :: rest => cost event + steps rest

def finish : UInt32 → List Event → UInt32
  | pc, [] => pc
  | pc, event :: rest => finish (nextPC pc event) rest

def result (data : Bytes) : UInt32 → (Reg → UInt32) → List Event → Reg → UInt32
  | _, live, [] => live
  | pc, live, event :: rest => result data (nextPC pc event) (applyOne data pc live event) rest

theorem run {fetch : Fetch} (runtime : Loaded fetch Wipe.boxPC Wipe.boxBytes) {pc : UInt32}
    {allowed : Writable} (data : Bytes) (live : Reg → UInt32) (events : List Event)
    (code : checked fetch pc events = true) (permit : permits allowed data pc live events) :
    RV32Memory.run fetch allowed (steps events) ⟨⟨pc, live⟩, data⟩ =
      some ⟨⟨finish pc events, result data pc live events⟩, data⟩ := by
  induction events generalizing pc live with
  | nil => rfl
  | cons event rest ih =>
    obtain ⟨head, tail⟩ := Bool.and_eq_true_iff.mp code
    rw [permits] at permit
    have first := one runtime data live event head permit.1
    exact (RV32Memory.run_append first (steps rest)).trans (ih _ tail permit.2)

end LeanKey.Machine.ReadSlice

#print axioms LeanKey.Machine.ReadSlice.one
#print axioms LeanKey.Machine.ReadSlice.run
