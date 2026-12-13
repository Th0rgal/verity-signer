import verification.RV32LoopXorValue
import verification.RV32CopyBlock

set_option autoImplicit false
set_option maxRecDepth 3000
namespace LeanKey.Machine.FullPack
open LeanNative LeanNative.RV32Leaf LeanNative.RV32Memory LeanNative.RV32Block LeanKey.Fast

def packing : List Assignment :=
  [⟨11,.reload 68⟩, ⟨11,.shift true 8⟩, ⟨12,.reload 72⟩, ⟨11,.binary true .or 11 12⟩,
   ⟨12,.reload 64⟩, ⟨12,.shift true 16⟩, ⟨25,.shift true 24⟩, ⟨12,.binary false .or 25 12⟩,
   ⟨25,.binary false .or 12 11⟩, ⟨24,.shift true 8⟩, ⟨11,.binary false .or 24 22⟩,
   ⟨10,.shift true 16⟩, ⟨23,.addi 15⟩, ⟨8,.binary false .or 10 11⟩, ⟨10,.reload 120⟩]

def addressOps : List Assignment :=
  [⟨24,.binary true .add 0 26⟩, ⟨22,.binary true .add 0 27⟩, ⟨23,.binary true .add 0 20⟩,
   ⟨9,.reload 76⟩, ⟨10,.binary false .add 9 21⟩, ⟨20,.addWord 10 15⟩]

def restores : List Assignment := [⟨27,.reload 112⟩, ⟨20,.reload 108⟩]

def Code (f : Fetch) : Prop :=
  check f 0x60064d4e packing = true ∧ fetchInst f 0x60064d74 = some (.branch false 23 10 48) ∧
  check f 0x60064d78 addressOps = true ∧ CopyBlock.Call f 0x60064d88 ∧
  fetchInst f 0x60064d94 = some (.srli 10 20 16) ∧ fetchInst f 0x60064d98 = some (.equality true false 10 0 60) ∧
  fetchInst f 0x60064d9a = some (.alu .add 10 18 9) ∧ fetchInst f 0x60064d9e = none ∧
  storeAt f 0x60064d9e = none ∧ stackAt f 0x60064d9e = none ∧ loadAt f 0x60064d9e = some ⟨10,10,15⟩ ∧
  fetchInst f 0x60064da2 = some (.jump 10) ∧ check f 0x60064dac restores = true ∧
  fetchInst f 0x60064db0 = some (.jump (0x6006485c-0x60064db0))

instance (f) : Decidable (Code f) := by unfold Code; infer_instance

def word (l : Frame.Regs) (d : RV32Memory.Bytes) (off : UInt32) := RV32Word.load d (l 2 + off)
def address (l : Frame.Regs) (d : RV32Memory.Bytes) := l 18 + word l d 76 + 15
def blockRegs (ops : List Assignment) (w : UInt32 → UInt32) (l : Frame.Regs) := ops.foldl (update w) l

def result (l : Frame.Regs) (d : RV32Memory.Bytes) :=
  let w := word l d
  let args := blockRegs addressOps w (blockRegs packing w l)
  let loaded := fun r => if r = 10 then (d (address l d)).toUInt32 else Wipe.called args 0x60064d94 r
  blockRegs restores w loaded

def Access (allowed : Writable) (top : UInt32) : Prop :=
  ∀ off ∈ ([64,68,72,76,108,112,120] : List UInt32), wordAllowed allowed (top+off) = true

private theorem jumpRun {f pc off dst} (jump : fetchInst f pc = some (.jump off)) (target : pc+off = dst)
    (allowed : Writable) (r : Frame.Regs) (d : RV32Memory.Bytes) :
    RV32Memory.run f allowed 1 ⟨⟨pc,r⟩,d⟩ = some ⟨⟨dst,r⟩,d⟩ := by
  rw [reg_next _ jump]; simp [RV32Memory.run,execute,target]

theorem run {f} (code : Code f) (runtime : Loaded f Wipe.boxPC Wipe.boxBytes)
    (allowed : Writable) (l : Frame.Regs) (d : RV32Memory.Bytes) (access : Access allowed (l 2))
    (inside : l 23 + 15 < word l d 120) (bound : word l d 76 + l 21 + 15 < 65536)
    (readable : allowed (address l d) = true) :
    RV32Memory.run f allowed 38 ⟨⟨0x60064d4e,l⟩,d⟩ = some ⟨⟨0x6006485c,result l d⟩,d⟩ := by
  obtain ⟨pack,guard,prep,box,shift,trap,add,nr,ns,nt,lb,jump,restore,back⟩ := code
  have a64 := access 64 (.head _)
  have a68 := access 68 (.tail _ (.head _))
  have a72 := access 72 (.tail _ (.tail _ (.head _)))
  have a76 := access 76 (.tail _ (.tail _ (.tail _ (.head _))))
  have a108 := access 108 (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))
  have a112 := access 112 (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))
  have a120 := access 120 (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))
  let w := word l d
  let p := blockRegs packing w l
  let a := blockRegs addressOps w p
  let post := Wipe.called a 0x60064d94
  let ldRegs : Frame.Regs := fun r => if r=10 then (d (address l d)).toUInt32 else post r
  have s1 := validate (regs := l) pack (by
    simp only [packing,Permits,true_and,and_true]; exact ⟨a68,a72,a64,a120⟩) d
  change RV32Memory.run f allowed 15 _ = some ⟨⟨0x60064d74,p⟩,d⟩ at s1
  have pass : RV32Memory.run f allowed 1 ⟨⟨0x60064d74,p⟩,d⟩ = some ⟨⟨0x60064d78,p⟩,d⟩ := by
    have cmp : p 23 < p 10 := inside
    rw [reg_next _ guard]; simp [RV32Memory.run,execute,State.read,cmp]
  have s2 := validate (regs := p) prep (by
    simp only [addressOps,Permits,true_and,and_true]; exact a76) d
  change RV32Memory.run f allowed 6 _ = some ⟨⟨0x60064d88,a⟩,d⟩ at s2
  have call := lift_run (BoxCall.call runtime box a) allowed d
  have hi : post 20 >>> 16 = 0 := by
    apply UInt32.toNat_inj.mp
    rw [UInt32.toNat_shiftRight,Nat.shiftRight_eq_div_pow]
    exact Nat.div_eq_of_lt (UInt32.lt_iff_toNat_lt.mp bound)
  have read : RV32Memory.run f allowed 5 ⟨⟨0x60064d94,post⟩,d⟩ = some ⟨⟨0x60064dac,ldRegs⟩,d⟩ := by
    rw [reg_next _ shift,reg_next _ trap]
    simp [execute,State.read,State.write,hi]
    rw [reg_next _ add,load_next _ nr ns nt lb (by exact readable),reg_next _ jump]
    simp [RV32Memory.run,execute,Op.eval,State.read,State.write,readByte,Load.address]
    funext r
    by_cases h : r=10
    · subst r; rfl
    simp [ldRegs,h]
  have s3 := validate (regs := ldRegs) restore (by
    simp only [restores,Permits,and_true]; exact ⟨a112,a108⟩) d
  change RV32Memory.run f allowed 2 _ = some ⟨⟨0x60064db0,result l d⟩,d⟩ at s3
  have endJump : RV32Memory.run f allowed 1 ⟨⟨0x60064db0,result l d⟩,d⟩ =
      some ⟨⟨0x6006485c,result l d⟩,d⟩ := jumpRun back (by decide) allowed _ d
  exact (run_append s1 _).trans ((run_append pass _).trans ((run_append s2 _).trans
    ((run_append call _).trans ((run_append read _).trans ((run_append s3 _).trans endJump)))))

structure Live (l : Frame.Regs) (b : Fin 8 → UInt8) : Prop where
  b3 : l 25 = (b 3).toUInt32
  b4 : l 22 = (b 4).toUInt32
  b5 : l 24 = (b 5).toUInt32
  b6 : l 10 = (b 6).toUInt32

structure Slots (w : UInt32 → UInt32) (b : Fin 8 → UInt8) : Prop where
  b0 : w 72 = (b 0).toUInt32
  b1 : w 68 = (b 1).toUInt32
  b2 : w 64 = (b 2).toUInt32

theorem joined {l d b} (live : Live l b) (slots : Slots (word l d) b) (last : d (address l d) = b 7) :
    LoopXorValue.joined (result l d) = LanePack.pack (b 0).toUInt32 (b 1).toUInt32 (b 2).toUInt32
      (b 3).toUInt32 (b 4).toUInt32 (b 5).toUInt32 (b 6).toUInt32 (b 7).toUInt32 := by
  change LaneXor.pair (((l 25 <<< 24 ||| word l d 64 <<< 16) ||| (word l d 68 <<< 8 ||| word l d 72)))
    ((l 10 <<< 16 ||| (l 24 <<< 8 ||| l 22)) ||| (d (address l d)).toUInt32 <<< 24) = _
  rw [live.b3,live.b4,live.b5,live.b6,slots.b0,slots.b1,slots.b2,last,← PackWords.join]
  simp only [LaneXor.pair,UInt32.or_comm (b 0).toUInt32,UInt32.or_comm (b 4).toUInt32,
    UInt32.or_comm ((b 2).toUInt32 <<< 16)]

theorem stateBytes {l d buf lane} (state : LoopXorValue.StateBytes
    (fun r => if r=23 then l 20 else if r=22 then l 27 else if r=24 then l 26 else l r)
    (word l d) buf lane) :
    LoopXorValue.StateBytes (result l d) (word (result l d) d) buf lane := by
  obtain ⟨s0,s1,s2,s3,s4,s5,s6,s7⟩ := state
  refine ⟨?_,?_,?_,s3,s4,s5,s6,s7⟩
  · change 0 + l 20 = _; rw [UInt32.zero_add]; exact s0
  · change 0 + l 27 = _; rw [UInt32.zero_add]; exact s1
  · change 0 + l 26 = _; rw [UInt32.zero_add]; exact s2

theorem after (l : Frame.Regs) (d : RV32Memory.Bytes) :
    let r := result l d
    r 2 = l 2 ∧ r 18 = l 18 ∧ r 19 = l 19 ∧ r 21 = l 21 ∧ r 9 = word l d 76 ∧
    r 20 = word l d 108 ∧ r 27 = word l d 112 ∧ r 26 = l 26 ∧ r 23 = l 20 ∧ r 22 = l 27 ∧
    r 24 = l 26 ∧ r 10 = (d (address l d)).toUInt32 := by
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,UInt32.zero_add _,UInt32.zero_add _,UInt32.zero_add _,rfl⟩

end LeanKey.Machine.FullPack
#print axioms LeanKey.Machine.FullPack.run
#print axioms LeanKey.Machine.FullPack.joined
#print axioms LeanKey.Machine.FullPack.stateBytes
#print axioms LeanKey.Machine.FullPack.after
