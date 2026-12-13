import verification.RV32FullBlocks
import verification.RV32EightBytes

set_option autoImplicit false
namespace LeanKey.Machine.ResidualTail
open LeanNative LeanNative.RV32Leaf LeanNative.RV32Memory LeanKey.Fast

abbrev top := FullEntry.top
def byte (buf : Buf) (n : UInt32) := (inB buf LeafFinal.src 1 true 680 n).toUInt32
abbrev word (d : RV32Memory.Bytes) (n : UInt32) := RV32Word.load d (top+n)

def Code (f : Fetch) : Prop :=
  SixthGate.Code f ∧ SixthLoad.Code f ∧ SixthRead.Restore f ∧ SeventhGate.Code f ∧
  SeventhLoad.Code f ∧ EighthGate.Code f ∧ EighthLoad.Code f
instance (f) : Decidable (Code f) := by unfold Code SixthRead.Restore; infer_instance

structure Live (buf : Buf) (l : Frame.Regs) : Prop where
  sp : l 2 = top
  src : l 21 = LeafFinal.src.off
  len : l 22 = LeafFinal.src.len
  b0 : l 24 = byte buf 0
  b3 : l 8 = byte buf 3
  b4 : l 20 = byte buf 4

structure Slots (buf : Buf) (d : RV32Memory.Bytes) : Prop where
  offset : word d 116 = 680
  len : word d 120 = LeafFinal.src.len
  five : word d 108 = 5
  six : word d 104 = 6
  seven : word d 112 = 7
  b1 : word d 8 = byte buf 1
  b2 : word d 12 = byte buf 2

def saved (l : Frame.Regs) (d : RV32Memory.Bytes) :=
  RV32Word.store (RV32Word.store d (top+20) (l 21)) (top+4) (l 20)

def result (l : Frame.Regs) (d : RV32Memory.Bytes) :=
  EightBytes.result (SixthRead.result l d) (SixthGate.saved l d)

abbrev Apart (slot off : UInt32) := ∀ i j : Fin 4, XorFrame.byteOffset slot i ≠ XorFrame.byteOffset off j

theorem keepWord (l : Frame.Regs) (d : RV32Memory.Bytes) (slot : UInt32)
    (four : Apart slot 4) (twenty : Apart slot 20) : word (saved l d) slot = word d slot := by
  unfold word saved
  rw [XorFrame.load_other _ _ _ _ _ four,XorFrame.load_other _ _ _ _ _ twenty]

theorem keepValues {l : Frame.Regs} {d : RV32Memory.Bytes} {buf : Buf}
    (values : LanePack.Values d top buf 0) : LanePack.Values (saved l d) top buf 0 := by
  simpa (disch := decide +kernel) only [LanePack.Values,saved,XorFrame.load_other] using values

structure Output (buf : Buf) (l r : Frame.Regs) (d : RV32Memory.Bytes) : Prop where
  rep : Frame.Represents d buf
  b0 : r 21 = byte buf 0
  b1 : word d 8 = byte buf 1
  b2 : word d 12 = byte buf 2
  b3 : r 8 = byte buf 3
  b4 : word d 4 = byte buf 4
  b5 : r 9 = byte buf 5
  b6 : r 16 = byte buf 6
  b7 : r 10 = byte buf 7
  sp : r 2 = top
  source : word d 20 = LeafFinal.src.off
  idx5 : r 19 = 685
  idx6 : r 24 = 686
  idx7 : r 20 = 687
  r22 : r 22 = l 27
  r25 : r 25 = l 26
  r18 : r 18 = l 18
  r23 : r 23 = l 23
  r26 : r 26 = l 26
  r27 : r 27 = l 27

theorem run {f l d buf} (code : Code f) (runtime : Loaded f Wipe.boxPC Wipe.boxBytes)
    (live : Live buf l) (slots : Slots buf d) (rep : Frame.Represents d buf) :
    RV32Memory.run f LeafSeed.inner 80 ⟨⟨0x600642ba,l⟩,d⟩ =
      some ⟨⟨0x60064494,result l d⟩,saved l d⟩ ∧ Output buf l (result l d) (saved l d) := by
  obtain ⟨g6,c6,p6,g7,c7,g8,c8⟩ := code
  let a := SixthRead.result l d
  let m := SixthGate.saved l d
  let n := SeventhGate.saved a m
  let b := SeventhGate.registers a m
  let c := SeventhLoad.registers b n
  let e := EighthGate.registers c n
  have spA : a 2 = top := live.sp
  have spB : b 2 = top := live.sp
  have spC : c 2 = top := live.sp
  have spE : e 2 = top := live.sp
  have mem : n = saved l d := by
    change RV32Word.store (RV32Word.store d (l 2+20) (l 21)) (l 2+4) (l 20) = _
    rw [live.sp]; rfl
  have mword (s : UInt32) (apart : Apart s 20) : word m s = word d s := by
    unfold word m SixthGate.saved
    rw [live.sp,XorFrame.load_other _ _ _ _ _ apart]
  obtain ⟨sixth,same,v5,off⟩ := SixthRead.refines ⟨g6,c6,p6⟩ runtime LeafSeed.region.1 l
    (by rw [live.sp]; unfold SixthGate.Access; decide +kernel) (live.sp ▸ FullEntry.apart)
    rep LeafFinal.src live.src live.len (by
      rw [live.sp]; change word d 108 + word d 116 < _
      rw [slots.five,slots.offset]; decide)
  change a 25 = RV32Word.load d (l 2+116) at off
  rw [live.sp] at off
  change a 25 = word d 116 at off
  rw [slots.offset] at off
  have repr : Frame.Represents n buf := by
    intro pos fits
    rw [show n = RV32Word.store m (top+4) (a 20) by unfold n SeventhGate.saved; rw [spA],
      LaneSweep.unchanged FullEntry.apart (by decide) (Frame.arena_bound pos fits)]
    exact same pos fits
  have source : word n 20 = LeafFinal.src.off := by
    rw [mem]; unfold word saved
    rw [XorFrame.load_other _ _ _ _ _ (by decide +kernel),RV32Word.load_store,live.src]
  have idx6 : b 24 = 686 := by
    change RV32Word.load m (a 2+104) + a 25 = _
    rw [spA]; change word m 104 + a 25 = _
    rw [mword _ (by decide +kernel),slots.six,off]; rfl
  have size : RV32Word.load m (a 2+120) = LeafFinal.src.len := by
    rw [spA]; exact (mword _ (by decide +kernel)).trans slots.len
  have gate7 := SeventhGate.run g7 LeafSeed.inner a m (by rw [spA]; unfold SeventhGate.Access; decide +kernel)
  have inside7 : b 24 < RV32Word.load m (a 2+120) := by rw [idx6,size]; decide
  change RV32Word.load m (a 2+104) + a 25 < _ at inside7
  rw [ite_eq_left inside7] at gate7
  have add7 : RV32Word.load n (b 2+20) + b 24 = 686 + LeafFinal.src.off := by
    rw [spB]; change word n 20 + b 24 = _
    rw [source,idx6]; rfl
  obtain ⟨_,bound7,can7,val7⟩ := RegionValue.read LeafSeed.region.1 repr LeafFinal.src rfl
    (by decide : (686 : UInt32) < LeafFinal.src.len)
  have read7 := SeventhLoad.run c7 runtime b n LeafSeed.inner (by rw [spB]; decide +kernel)
    (by rw [add7]; exact bound7) (by rw [add7]; exact can7)
  have idx7 : e 20 = 687 := by
    change RV32Word.load n (c 2+116) + RV32Word.load n (c 2+112) = _
    rw [spC,mem]; change word (saved l d) 116 + word (saved l d) 112 = _
    rw [keepWord _ _ 116 (by decide +kernel) (by decide +kernel),
      keepWord _ _ 112 (by decide +kernel) (by decide +kernel),slots.offset,slots.seven]; rfl
  have size' : RV32Word.load n (c 2+120) = LeafFinal.src.len := by
    rw [spC,mem]; exact (keepWord _ _ 120 (by decide +kernel) (by decide +kernel)).trans slots.len
  have gate8 := EighthGate.run g8 LeafSeed.inner c n (by rw [spC]; unfold EighthGate.Access; decide +kernel)
  have inside8 : e 20 < RV32Word.load n (c 2+120) := by rw [idx7,size']; decide
  change RV32Word.load n (c 2+116) + RV32Word.load n (c 2+112) < _ at inside8
  rw [ite_eq_left inside8] at gate8
  have add8 : RV32Word.load n (e 2+20) + e 20 = 687 + LeafFinal.src.off := by
    rw [spE]; change word n 20 + e 20 = _
    rw [source,idx7]; rfl
  obtain ⟨_,bound8,can8,val8⟩ := RegionValue.read LeafSeed.region.1 repr LeafFinal.src rfl
    (by decide : (687 : UInt32) < LeafFinal.src.len)
  have read8 := EighthLoad.run c8 runtime e n LeafSeed.inner (by rw [spE]; decide +kernel)
    (by rw [add8]; exact bound8) (by rw [add8]; exact can8)
  refine ⟨?_,mem ▸ repr,live.b0,?_,?_,live.b3,?_,?_,?_,?_,live.sp,mem ▸ source,?_,idx6,idx7,rfl,rfl,rfl,rfl,rfl,rfl⟩
  · rw [← mem]
    exact (run_append sixth _).trans ((run_append gate7 _).trans ((run_append read7 _).trans ((run_append gate8 _).trans read8)))
  · exact (keepWord _ _ _ (by decide +kernel) (by decide +kernel)).trans slots.b1
  · exact (keepWord _ _ _ (by decide +kernel) (by decide +kernel)).trans slots.b2
  · unfold word saved; rw [RV32Word.load_store,live.b4]
  · change a 9 = _
    change a 9 = (rdz buf LeafFinal.src (RV32Word.load d (l 2+108) + RV32Word.load d (l 2+116))).toUInt32 at v5
    rw [live.sp] at v5
    change a 9 = (rdz buf LeafFinal.src (word d 108 + word d 116)).toUInt32 at v5
    rw [slots.five,slots.offset] at v5
    simpa [byte,inB,LeafFinal.src] using v5
  · change (n (Wipe.base + (RV32Word.load n (b 2+20) + b 24))).toUInt32 = _
    rw [add7,val7]; simp [byte,inB,LeafFinal.src]
  · change (n (Wipe.base + (RV32Word.load n (e 2+20) + e 20))).toUInt32 = _
    rw [add8,val8]; simp [byte,inB,LeafFinal.src]
  · change RV32Word.load d (l 2+108) + RV32Word.load d (l 2+116) = _
    rw [live.sp]; change word d 108 + word d 116 = _
    rw [slots.five,slots.offset]; rfl

end LeanKey.Machine.ResidualTail
#print axioms LeanKey.Machine.ResidualTail.keepWord
#print axioms LeanKey.Machine.ResidualTail.keepValues
#print axioms LeanKey.Machine.ResidualTail.run
