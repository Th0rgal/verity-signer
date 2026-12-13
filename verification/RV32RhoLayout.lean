import verification.RV32RhoFetch
import verification.RV32RhoAdjust

set_option autoImplicit false

namespace LeanKey.Machine.RhoLayout

open LeanNative LeanNative.RV32Leaf LeanNative.RV32Memory

def pc (n : Nat) : UInt32 :=
  0x60062f74 + (20 * (n - 1) + (if 8 < n then 8 else 0) + (if 23 < n then 2 else 0) +
    (if 48 < n then 8 else 0) + (if 64 < n then 2 else 0) - (if 24 < n then 2 else 0) -
    2 * (n - 30) - 2 * (min (n - 48) 2 + (n - 86))).toUInt32

def adjust : Nat → Option RhoAdjust.Kind
  | 8 => some .minus9
  | 23 => some .plus8
  | 48 => some .minus20
  | 64 => some .plus27
  | _ => none

def src (n : Nat) : Reg :=
  if n < 8 ∨ n = 64 ∨ n = 87 then 27 else if n = 23 ∨ n = 24 then 8 else 9

def dst : Nat → Reg
  | 48 => 20
  | 49 => 8
  | 86 => 9
  | 87 => 22
  | _ => 10

def off (n : Nat) : UInt32 :=
  if n < 8 then (8 + n).toUInt32 else if n < 48 then (40 * (n / 8) + n % 8).toUInt32
  else (16 + 40 * ((n - 48) / 8) + n % 8).toUInt32

def pos (n : Nat) : Nat :=
  if n = 24 then 180 else if n = 79 then 56 else if n = 80 then 60 else
  (if n < 24 then 368 else if n < 48 then 372 else 376) - 4 * n

def slot (n : Nat) : Option (UInt32 × Bool) :=
  if dst n = 10 then some ((pos n).toUInt32, decide (pos n < 256)) else none

def loadPC (n : Nat) := pc n + 12 + ((adjust n).map RhoAdjust.width).getD 0

def cost (n : Nat) := 8 + ((adjust n).map RhoAdjust.steps).getD 0 + RhoFetch.steps (slot n)

def AdjustCode (fetch : Fetch) (op : Option RhoAdjust.Kind) (addr : UInt32) : Prop :=
  match op with
  | none => True
  | some kind => RhoAdjust.Code fetch kind addr

instance (fetch : Fetch) (op : Option RhoAdjust.Kind) (addr : UInt32) :
    Decidable (AdjustCode fetch op addr) := by cases op <;> unfold AdjustCode <;> infer_instance

def Site (fetch : Fetch) (n : Nat) : Prop :=
  CopyBlock.Call fetch (pc n) ∧ AdjustCode fetch (adjust n) (pc n + 12) ∧
    RhoFetch.Code fetch (loadPC n) (src n) (dst n) (off n) (slot n)

instance (fetch : Fetch) (n : Nat) : Decidable (Site fetch n) := by unfold Site; infer_instance

def Code (fetch : Fetch) := ∀ i : Fin 87, Site fetch (i.val + 1)

theorem layout : ∀ i : Fin 87, let n := i.val + 1
    loadPC n + RhoFetch.width (slot n) = pc (n + 1) ∧
    (dst n = 10 → 36 ≤ pos n ∧ pos n ≤ 364 ∧ pos n = 4 * (pos n / 4)) := by decide +kernel

def prepared (op : Option RhoAdjust.Kind) (live : Reg → UInt32) :=
  match op with
  | none => live
  | some kind => RhoAdjust.regs kind live

def before (n : Nat) (live : Reg → UInt32) := prepared (adjust n) (Wipe.called live (pc n + 12))

theorem adjustRun {fetch : Fetch} {op : Option RhoAdjust.Kind} {addr : UInt32}
    (code : AdjustCode fetch op addr) (allowed : Writable) (live : Reg → UInt32) (data : Bytes) :
    RV32Memory.run fetch allowed ((op.map RhoAdjust.steps).getD 0) ⟨⟨addr, live⟩, data⟩ =
      some ⟨⟨addr + (op.map RhoAdjust.width).getD 0, prepared op live⟩, data⟩ := by
  cases op with
  | none => simp [RV32Memory.run, prepared]
  | some kind => exact RhoAdjust.run (kind := kind) code allowed live data

theorem one {fetch : Fetch} (code : Code fetch) (runtime : Loaded fetch Wipe.boxPC Wipe.boxBytes)
    (allowed : Writable) (live : Reg → UInt32) (data : Bytes) (i : Fin 87) (addr : UInt32)
    (address : (State.mk (loadPC (i.val + 1)) (before (i.val + 1) live)).read (src (i.val + 1)) +
      off (i.val + 1) = addr) (readable : allowed addr = true)
    (access : RhoFetch.Access allowed (before (i.val + 1) live 2) (slot (i.val + 1))) :
    let n := i.val + 1
    let regs := before n live
    RV32Memory.run fetch allowed (cost n) ⟨⟨pc n, live⟩, data⟩ =
      some ⟨⟨pc (n + 1), RhoFetch.regs regs (dst n) (data addr).toUInt32⟩,
        RhoFetch.saved data (regs 2) (data addr).toUInt32 (slot n)⟩ := by
  obtain ⟨call, changeBase, load⟩ := code i
  have ran := lift_run (BoxCall.call runtime call live) allowed data
  have changed := (RV32Memory.run_append ran _).trans (adjustRun changeBase allowed _ data)
  have read := RhoFetch.run load allowed _ data addr address readable access
  rw [(layout i).1] at read
  exact (RV32Memory.run_append changed _).trans read

end LeanKey.Machine.RhoLayout

#print axioms LeanKey.Machine.RhoLayout.layout
#print axioms LeanKey.Machine.RhoLayout.adjustRun
#print axioms LeanKey.Machine.RhoLayout.one
