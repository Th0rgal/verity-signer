import verification.RV32WotsPutEnds
import verification.RV32AddressEntry

set_option autoImplicit false
set_option maxRecDepth 3500
namespace LeanKey.Machine.WotsPut
open LeanNative LeanNative.RV32Leaf LeanNative.RV32Memory LeanKey.Fast

def slot (i : Fin 36) : UInt32 := 3240 + 18 * i.val.toUInt32
abbrev top : UInt32 := 0x611fff00
def Slots (data : RV32Memory.Bytes) := ∀ j : Fin 13, RV32Word.load data (top + (68-4*j.val.toUInt32)) = 0

def Code (f : Fetch) : Prop :=
  FirstCode f ∧ (∀ j, Block f j) ∧ fetchInst f 0x60066b0c = some (.immediate 9 0 Wipe.base) ∧
  (∀ j, RegCode f j) ∧ fetchInst f 0x60066de6 = some (.jump (0x60066718-0x60066de6))
instance (f) : Decidable (Code f) := by unfold Code; infer_instance

private def Piece (f : Fetch) (n : UInt32) (start stop : UInt32) (fuel : Nat) :=
  ∀ (live : Frame.Regs) (data : RV32Memory.Bytes),
    (n=0 → live 10 = live 18) → live 2 = top → Slots data → (∀ j, live (guardReg j) = 0) →
    Frame.sampleRam (live 18 + (740+n)) = true → Frame.sampleRam (live 26 + (n-8)) = true →
    ∃ r, RV32Memory.run f Frame.sampleRam fuel ⟨⟨start,live⟩,data⟩ =
      some ⟨⟨stop,r⟩,put data (live 26 + (n-8)) (data (live 18 + (740+n)))⟩ ∧ Kept live r ∧ (n ≠ 0 → r 9 = live 9)

private theorem firstPiece {f} (c : Code f) (rt : Loaded f Wipe.boxPC Wipe.boxBytes) :
    Piece f 0 0x60066ab4 0x60066ada 20 :=
  by
    intro l d ret _ _ _ rd wr
    obtain ⟨r,ran,kept⟩ := firstRun c.1 rt _ l d (ret rfl) rd wr
    exact ⟨r,ran,kept,fun h => False.elim (h rfl)⟩

private theorem keptLoaded (l : Frame.Regs) (p : UInt32) (b : UInt8) : Kept l (loaded l p b) := by
  intro r hr h8 _ h10 h11
  have h1 : r ≠ 1 := fun e => (by decide : ¬ (2 : Reg) ≤ 1) (e ▸ hr)
  simp [loaded,Wipe.called,h1,h8,h10,h11]

private theorem spillPiece {f} (c : Code f) (rt : Loaded f Wipe.boxPC Wipe.boxBytes) (j : Fin 13) :
    Piece f (1+j.val.toUInt32) (pc j) (pc j+28+2+(if j.val=0 then 16 else 12)+4) 20 := by
  intro l d _ sp slots _ rd wr
  obtain ⟨src,dst,acc⟩ := (by decide +kernel : ∀ k : Fin 13, 740+(1+k.val.toUInt32) = 741+k.val.toUInt32 ∧
    1+k.val.toUInt32-8 = k.val.toUInt32-7 ∧ wordAllowed Frame.sampleRam (top+(68-4*k.val.toUInt32)) = true) j
  rw [src] at rd
  rw [dst] at wr
  rw [src,dst]
  refine ⟨_,blockRun (c.2.1 j) rt _ l d rd (sp ▸ acc) (sp ▸ slots j) wr,?_,fun _ => rfl⟩
  intro r hr h8 h9 h10 h11
  rw [cleared,ite_eq_right h10]
  exact keptLoaded _ _ _ r hr h8 h9 h10 h11

private theorem regPiece {f} (c : Code f) (rt : Loaded f Wipe.boxPC Wipe.boxBytes) (j : Fin 4) :
    Piece f (14+j.val.toUInt32) (regPC j) (regPC j+(if j=3 then 32 else 42)+4) 19 := by
  intro l d _ _ _ zero rd wr
  obtain ⟨src,dst⟩ := (by decide +kernel : ∀ k : Fin 4, 740+(14+k.val.toUInt32) = 754+k.val.toUInt32 ∧
    14+k.val.toUInt32-8 = 6+k.val.toUInt32) j
  rw [src] at rd
  rw [dst] at wr
  rw [src,dst]
  exact ⟨_,regRun (c.2.2.2.1 j) rt _ l d (zero j) rd wr,keptLoaded _ _ _,fun _ => rfl⟩

private structure Prefix (f : Fetch) (i : Fin 36) (initial : Machine) (buf : Buf)
    (n : UInt32) (stop : UInt32) (fuel : Nat) (track : Bool) : Prop where
  reached : ∃ live data b, RV32Memory.run f Frame.sampleRam fuel initial = some ⟨⟨stop,live⟩,data⟩ ∧
    Kept initial.cpu.regs live ∧ Frame.Represents data b ∧
    copyLoop b 740 (slot i) 18 n = copyLoop buf 740 (slot i) 18 0 ∧
    (∀ addr, Wipe.limit ≤ addr → data addr = initial.data addr) ∧ (n=0 → live 10 = live 18) ∧ (track = true → live 9 = Wipe.base)

private structure Inputs (i : Fin 36) (s : Machine) : Prop where
  sp : s.cpu.regs 2 = top
  base : s.cpu.regs 18 = Wipe.base
  ptr : s.cpu.regs 26 = Wipe.base + slot i + 8
  slots : Slots s.data
  guards : ∀ j, s.cpu.regs (guardReg j) = 0

private theorem arenaLayout (i : Fin 36) (n : UInt32) (active : n < 18) : let dst := slot i + n
      (740+n).toNat < arena ∧ dst.toNat < arena ∧ Wipe.base + slot i + 8 + (n-8) = Wipe.base + dst ∧
      Frame.sampleRam (Wipe.base+(740+n)) = true ∧ Frame.sampleRam (Wipe.base+dst) = true ∧
      Wipe.base+dst < Wipe.limit ∧ n+1 ≠ 0 := by
    let j : Fin 18 := ⟨n.toNat,active⟩
    rw [show n = j.val.toUInt32 from UInt32.ofNat_toNat.symm]
    generalize j = k
    revert i k
    decide +kernel

private theorem advance {f i s buf n start before stop fuel track} (pre : Prefix f i s buf n start before track)
    (args : Inputs i s) (active : n < 18) (tracked : track = true → n ≠ 0) (piece : Piece f n start stop fuel) :
    Prefix f i s buf (n+1) stop (before+fuel) track := by
  obtain ⟨⟨l,d,b,ran,kept,rep,cont,above,ret,nine⟩⟩ := pre
  have sp := (kept 2 (by decide) (by decide) (by decide) (by decide) (by decide)).trans args.sp
  have base := (kept 18 (by decide) (by decide) (by decide) (by decide) (by decide)).trans args.base
  have ptr := (kept 26 (by decide) (by decide) (by decide) (by decide) (by decide)).trans args.ptr
  have slots : Slots d := by
    intro j
    rw [← args.slots j]
    obtain ⟨a,b,c,e⟩ := (by decide +kernel : ∀ k : Fin 13, let p := top+(68-4*k.val.toUInt32)
      Wipe.limit ≤ p ∧ Wipe.limit ≤ p+1 ∧ Wipe.limit ≤ p+2 ∧ Wipe.limit ≤ p+3) j
    apply RV32Word.load_congr <;> apply above <;> assumption
  have guards : ∀ j, l (guardReg j) = 0 := by
    intro j
    obtain ⟨a,b,c,d,e⟩ := (by decide +kernel : ∀ k : Fin 4, let r := guardReg k
      2 ≤ r ∧ r ≠ 8 ∧ r ≠ 9 ∧ r ≠ 10 ∧ r ≠ 11) j
    exact (kept _ a b c d e).trans (args.guards j)
  obtain ⟨rs,ds,addr,rd,wr,lt,more⟩ := arenaLayout i n active
  obtain ⟨last,step,same,keep9⟩ := piece l d ret sp slots guards (base ▸ rd) (by rw [ptr,addr]; exact wr)
  have byte := rep _ rs
  rw [UInt32.ofNat_toNat, ← _root_.Spec.Fast.load_at _ _ rs] at byte
  rw [base,ptr,addr,byte] at step
  refine ⟨⟨_,_,_,(RV32Memory.run_append ran fuel).trans step,?_,Frame.store_byte rep _ _ ds,?_,?_,fun h => False.elim (more h),fun t => (keep9 (tracked t)).trans (nine t)⟩⟩
  · intro r hr h8 h9 h10 h11
    exact (same r hr h8 h9 h10 h11).trans (kept r hr h8 h9 h10 h11)
  · rw [copyLoop,dite_eq_left active] at cont; exact cont
  · intro a ha
    exact (ite_eq_right (Ne.symm (UInt32.ne_of_lt (UInt32.lt_of_lt_of_le lt ha)))).trans (above a ha)

private theorem skip {f i s buf n start before stop track} {op : Inst}
    (pre : Prefix f i s buf n start before track) (positive : n ≠ 0) (code : fetchInst f start = some op)
    (effect : ∀ l, (execute ⟨start,l⟩ op).pc = stop ∧ Kept l (execute ⟨start,l⟩ op).regs ∧ ((track=true → l 9 = Wipe.base) → (execute ⟨start,l⟩ op).regs 9 = Wipe.base)) :
    Prefix f i s buf n stop (before+1) true := by
  obtain ⟨⟨l,d,b,ran,kept,rep,cont,above,_,nine⟩⟩ := pre
  obtain ⟨pc',same,h9⟩ := effect l
  refine ⟨⟨_,d,b,?_,?_,rep,cont,above,fun h => False.elim (positive h),fun _ => h9 nine⟩⟩
  · rw [RV32Memory.run_append ran 1, reg_next _ code]
    exact congrArg (fun p => some (Machine.mk ⟨p,_⟩ d)) pc'
  · intro r hr h8 h9 h10 h11
    exact (same r hr h8 h9 h10 h11).trans (kept r hr h8 h9 h10 h11)

private theorem setBase (l : Frame.Regs) :
    let out := execute ⟨0x60066b0c,l⟩ (.immediate 9 0 Wipe.base)
    out.pc = 0x60066b10 ∧ Kept l out.regs ∧ ((false=true → l 9 = Wipe.base) → out.regs 9 = Wipe.base) := by
  refine ⟨show (0x60066b0c : UInt32)+4 = 0x60066b10 by decide,?_,?_⟩
  · intro r _ _ h9 _ _
    simp [execute,State.write,h9]
  · intro _
    simp [execute,State.write,State.read]

private theorem head {f i s buf} (code : Code f) (runtime : Loaded f Wipe.boxPC Wipe.boxBytes)
    (args : Inputs i s) (start : Prefix f i s buf 0 0x60066ab4 0 false) : Prefix f i s buf 2 0x60066b10 41 true := by
  have p1 : Prefix f i s buf 1 0x60066ada 20 false := advance start args (by decide) (by decide) (firstPiece code runtime)
  have spill := spillPiece code runtime
  have p2 : Prefix f i s buf 2 0x60066b0c 40 false := advance p1 args (by decide) (by decide) (spill 0)
  have loadBase := skip (op := .immediate 9 0 Wipe.base) p2 (by decide) code.2.2.1 setBase
  exact loadBase

private theorem group3 {f i s buf} (code : Code f) (runtime : Loaded f Wipe.boxPC Wipe.boxBytes)
    (args : Inputs i s) (loadBase : Prefix f i s buf 2 0x60066b10 41 true) : Prefix f i s buf 6 0x60066bc8 121 true := by
  have spill := spillPiece code runtime
  have p3 : Prefix f i s buf 3 0x60066b3e 61 true := advance loadBase args (by decide) (by decide) (spill 1)
  have p4 : Prefix f i s buf 4 0x60066b6c 81 true := advance p3 args (by decide) (by decide) (spill 2)
  have p5 : Prefix f i s buf 5 0x60066b9a 101 true := advance p4 args (by decide) (by decide) (spill 3)
  have p6 : Prefix f i s buf 6 0x60066bc8 121 true := advance p5 args (by decide) (by decide) (spill 4)
  exact p6

private theorem group7 {f i s buf} (code : Code f) (runtime : Loaded f Wipe.boxPC Wipe.boxBytes)
    (args : Inputs i s) (p6 : Prefix f i s buf 6 0x60066bc8 121 true) : Prefix f i s buf 10 0x60066c80 201 true := by
  have spill := spillPiece code runtime
  have p7 : Prefix f i s buf 7 0x60066bf6 141 true := advance p6 args (by decide) (by decide) (spill 5)
  have p8 : Prefix f i s buf 8 0x60066c24 161 true := advance p7 args (by decide) (by decide) (spill 6)
  have p9 : Prefix f i s buf 9 0x60066c52 181 true := advance p8 args (by decide) (by decide) (spill 7)
  have p10 : Prefix f i s buf 10 0x60066c80 201 true := advance p9 args (by decide) (by decide) (spill 8)
  exact p10

private theorem group11 {f i s buf} (code : Code f) (runtime : Loaded f Wipe.boxPC Wipe.boxBytes)
    (args : Inputs i s) (p10 : Prefix f i s buf 10 0x60066c80 201 true) : Prefix f i s buf 14 0x60066d38 281 true := by
  have spill := spillPiece code runtime
  have p11 : Prefix f i s buf 11 0x60066cae 221 true := advance p10 args (by decide) (by decide) (spill 9)
  have p12 : Prefix f i s buf 12 0x60066cdc 241 true := advance p11 args (by decide) (by decide) (spill 10)
  have p13 : Prefix f i s buf 13 0x60066d0a 261 true := advance p12 args (by decide) (by decide) (spill 11)
  have p14 : Prefix f i s buf 14 0x60066d38 281 true := advance p13 args (by decide) (by decide) (spill 12)
  exact p14

private theorem group15 {f i s buf} (code : Code f) (runtime : Loaded f Wipe.boxPC Wipe.boxBytes)
    (args : Inputs i s) (p14 : Prefix f i s buf 14 0x60066d38 281 true) : Prefix f i s buf 18 0x60066de6 357 true := by
  have reg := regPiece code runtime
  have p15 : Prefix f i s buf 15 0x60066d66 300 true := advance p14 args (by decide) (by decide) (reg 0)
  have p16 : Prefix f i s buf 16 0x60066d94 319 true := advance p15 args (by decide) (by decide) (reg 1)
  have p17 : Prefix f i s buf 17 0x60066dc2 338 true := advance p16 args (by decide) (by decide) (reg 2)
  have p18 : Prefix f i s buf 18 0x60066de6 357 true := advance p17 args (by decide) (by decide) (reg 3)
  exact p18

theorem run {f} (code : Code f) (runtime : Loaded f Wipe.boxPC Wipe.boxBytes)
    (i : Fin 36) (live : Frame.Regs) (data : RV32Memory.Bytes) (buf : Buf) (rep : Frame.Represents data buf)
    (ret : live 10 = live 18) (sp : live 2 = top) (base : live 18 = Wipe.base)
    (ptr : live 26 = Wipe.base + slot i + 8) (slots : Slots data)
    (guards : ∀ j, live (guardReg j) = 0) :
    ∃ r mem, RV32Memory.run f Frame.sampleRam 358 ⟨⟨0x60066ab4,live⟩,data⟩ = some ⟨⟨0x60066718,r⟩,mem⟩ ∧
      Kept live r ∧ r 9 = Wipe.base ∧ Frame.Represents mem (copyLoop buf 740 (slot i) 18 0) ∧
      ∀ addr, Wipe.limit ≤ addr → mem addr = data addr := by
  let s : Machine := ⟨⟨0x60066ab4,live⟩,data⟩
  have args : Inputs i s := ⟨sp,base,ptr,slots,guards⟩
  have start : Prefix f i s buf 0 0x60066ab4 0 false :=
    ⟨⟨live,data,buf,rfl,fun _ _ _ _ _ _ => rfl,rep,rfl,fun _ _ => rfl,fun _ => ret, by simp⟩⟩
  have loadBase := head code runtime args start
  have p6 := group3 code runtime args loadBase
  have p10 := group7 code runtime args p6
  have p14 := group11 code runtime args p10
  have p18 := group15 code runtime args p14
  have jumpPC : (0x60066de6 : UInt32) + (0x60066718-0x60066de6) = 0x60066718 := by decide
  have finish : Prefix f i s buf 18 0x60066718 358 true :=
    skip (op := .jump (0x60066718-0x60066de6)) p18 (by decide) code.2.2.2.2 (fun _ => ⟨jumpPC,fun _ _ _ _ _ _ => rfl,fun h => h rfl⟩)
  obtain ⟨⟨r,mem,b,ran,kept,represented,cont,above,_,base9⟩⟩ := finish
  rw [copyLoop,dite_eq_right (by decide)] at cont
  exact ⟨r,mem,ran,kept,base9 rfl,cont ▸ represented,above⟩

end LeanKey.Machine.WotsPut
#print axioms LeanKey.Machine.WotsPut.run
