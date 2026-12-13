import verification.RV32FullBounds
import verification.RV32FullPack

set_option autoImplicit false
namespace LeanKey.Machine.FullLast
open LeanNative LeanNative.RV32Leaf LeanNative.RV32Memory LeanNative.RV32Block LeanKey.Fast

def fourth : List Assignment :=
  [⟨22,.reload 120⟩, ⟨8,.binary true .add 0 9⟩, ⟨10,.addWord 23 12⟩]

def later (disp : UInt32) : List Assignment :=
  [⟨8,.binary true .add 0 9⟩, ⟨10,.addWord 23 disp⟩, ⟨11,.reload 120⟩]

def Code (f : Fetch) : Prop :=
  FullLoad.Code f 3 ∧ check f 0x60064d06 fourth = true ∧
  fetchInst f 0x60064d0e = some (.branch true 10 22 (0x60064b4e-0x60064d0e)) ∧
  FullLoad.Code f 4 ∧ check f 0x60064b72 (later 13) = true ∧
  fetchInst f 0x60064b7a = some (.branch true 10 11 (0x60064d1e-0x60064b7a)) ∧
  FullLoad.Code f 5 ∧ check f 0x60064d40 (later 14) = true ∧
  fetchInst f 0x60064d48 = some (.branch true 10 11 (0x60064b8a-0x60064d48)) ∧
  FullLoad.Code f 6 ∧ fetchInst f 0x60064bae = some (.jump (0x60064d4e-0x60064bae))

instance (f) : Decidable (Code f) := by unfold Code; infer_instance

structure Live (block : Fin 5) (lane : UInt32) (l : Frame.Regs) : Prop where
  sp : l 2 = FullEntry.top
  zero : l 8 = 0
  pos : l 23 = FullEntry.position block lane
  src : l 21 = LeafFinal.src.off + FullEntry.position block lane
  ptr : l 18 = Wipe.base + (LeafFinal.src.off + FullEntry.position block lane)

def Slots (d : RV32Memory.Bytes) := RV32Word.load d (FullEntry.top+120) = LeafFinal.src.len

def prepare (ops : List Assignment) (l : Frame.Regs) (d : RV32Memory.Bytes) :=
  ops.foldl (update (FullPack.word l d)) l

def result (l : Frame.Regs) (d : RV32Memory.Bytes) :=
  let a := FullLoad.registers 3 l d
  let b := FullLoad.registers 4 (prepare fourth a d) d
  let c := FullLoad.registers 5 (prepare (later 13) b d) d
  FullLoad.registers 6 (prepare (later 14) c d) d

private theorem taken {f pc dst delta r} (code : fetchInst f pc = some (.branch true 10 r delta))
    (target : pc+delta = dst) (l : Frame.Regs) (d : RV32Memory.Bytes) (nz : r ≠ 0) (lt : l 10 < l r) :
    RV32Memory.run f LeafSeed.inner 1 ⟨⟨pc,l⟩,d⟩ = some ⟨⟨dst,l⟩,d⟩ := by
  rw [reg_next _ code]
  have less : (State.mk pc l).read 10 < (State.mk pc l).read r := by
    change l 10 < (if r=0 then 0 else l r)
    rw [ite_eq_right nz]; exact lt
  have test := decide_eq_true less
  simp only [RV32Memory.run,execute,test,show (true == true) = true by rfl,↓reduceIte,target]

theorem run {f block lane l d buf} (code : Code f) (runtime : Loaded f Wipe.boxPC Wipe.boxBytes)
    (active : lane < 17) (live : Live block lane l) (slots : Slots d) (rep : Frame.Represents d buf) :
    let out := result l d
    RV32Memory.run f LeafSeed.inner 73 ⟨⟨0x60064ce4,l⟩,d⟩ = some ⟨⟨0x60064d4e,out⟩,d⟩ ∧
      FullPack.Live out (FullBounds.byte block lane buf) ∧ out 2 = l 2 ∧ out 18 = l 18 ∧
      out 19 = l 19 ∧ out 20 = l 20 ∧ out 21 = l 21 ∧ out 23 = l 23 ∧ out 26 = l 26 ∧ out 27 = l 27 := by
  obtain ⟨c3,p4,g4,c4,p5,g5,c5,p6,g6,c6,jump⟩ := code
  have access : wordAllowed LeafSeed.inner (l 2+120) = true := by rw [live.sp]; decide
  have len : FullPack.word l d 120 = LeafFinal.src.len := by
    unfold FullPack.word; rw [live.sp]; exact slots
  have bound (i : Fin 8) : l 23 + (8+i.val.toUInt32) < FullPack.word l d 120 := by
    rw [live.pos,len]; exact FullBounds.inside block active i
  let a := FullLoad.registers 3 l d
  let p := prepare fourth a d
  let b := FullLoad.registers 4 p d
  let q := prepare (later 13) b d
  let c := FullLoad.registers 5 q d
  let t := prepare (later 14) c d
  obtain ⟨s3,v3⟩ := FullBounds.read c3 runtime active rep l live.zero live.src live.ptr
  have i4 := validate (regs := a) p4 (by exact ⟨access,trivial,trivial,trivial⟩) d
  change RV32Memory.run f LeafSeed.inner 3 _ = some ⟨⟨0x60064d0e,p⟩,d⟩ at i4
  have j4 := taken g4 (dst := 0x60064b4e) (by decide) p d (by decide) (bound 4)
  have pzero : p 8 = 0 := by change 0 + l 8 = 0; rw [live.zero]; rfl
  obtain ⟨s4,v4⟩ := FullBounds.read c4 runtime active rep p pzero live.src live.ptr
  have i5 := validate (regs := b) p5 (by exact ⟨trivial,trivial,access,trivial⟩) d
  change RV32Memory.run f LeafSeed.inner 3 _ = some ⟨⟨0x60064b7a,q⟩,d⟩ at i5
  have j5 := taken g5 (dst := 0x60064d1e) (by decide) q d (by decide) (bound 5)
  have qzero : q 8 = 0 := by change 0 + p 8 = 0; rw [pzero]; rfl
  obtain ⟨s5,v5⟩ := FullBounds.read c5 runtime active rep q qzero live.src live.ptr
  have i6 := validate (regs := c) p6 (by exact ⟨trivial,trivial,access,trivial⟩) d
  change RV32Memory.run f LeafSeed.inner 3 _ = some ⟨⟨0x60064d48,t⟩,d⟩ at i6
  have j6 := taken g6 (dst := 0x60064b8a) (by decide) t d (by decide) (bound 6)
  have tzero : t 8 = 0 := by change 0 + q 8 = 0; rw [qzero]; rfl
  obtain ⟨s6,v6⟩ := FullBounds.read c6 runtime active rep t tzero live.src live.ptr
  have done_ : RV32Memory.run f LeafSeed.inner 1 ⟨⟨0x60064bae,result l d⟩,d⟩ =
      some ⟨⟨0x60064d4e,result l d⟩,d⟩ := by
    rw [reg_next _ jump]; simp [RV32Memory.run,execute]
  refine ⟨?_,⟨v3,v4,v5,v6⟩,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
  exact (run_append s3 _).trans ((run_append i4 _).trans ((run_append j4 _).trans
    ((run_append s4 _).trans ((run_append i5 _).trans ((run_append j5 _).trans
    ((run_append s5 _).trans ((run_append i6 _).trans ((run_append j6 _).trans ((run_append s6 _).trans done_)))))))))

end LeanKey.Machine.FullLast
#print axioms LeanKey.Machine.FullLast.run
