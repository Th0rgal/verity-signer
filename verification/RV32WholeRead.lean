import verification.RV32RegionValue
import verification.RV32WholeCall

set_option autoImplicit false

namespace LeanKey.Machine.WholeRead

open LeanNative LeanNative.RV32Leaf LeanNative.RV32Memory LeanKey.Fast

def pc (idx : Fin 8) : UInt32 :=
  [0x600642d0, 0x60064560, 0x60064308, 0x6006459a, 0x60064342, 0x600645d6, 0x6006460a, 0x6006465c][idx.val]'(by simp)

def src (idx : Fin 8) : Reg := [27, 8, 8, 8, 9, 9, 8, 18][idx.val]'(by simp)
def dst (idx : Fin 8) : Reg := [27, 22, 26, 25, 20, 9, 10, 10][idx.val]'(by simp)

def Code (fetch : Fetch) (idx : Fin 8) := RegionRead.Compact fetch (pc idx) (src idx) (dst idx)

instance (fetch idx) : Decidable (Code fetch idx) := by unfold Code; infer_instance

def offset (block : Fin 5) : UInt32 := 136 * block.val.toUInt32

theorem inside : ∀ block : Fin 5, ∀ idx : Fin 8, offset block + idx.val.toUInt32 < LeafFinal.src.len := by
  decide +kernel

theorem read {fetch : Fetch} {idx : Fin 8} (code : Code fetch idx)
    (runtime : Loaded fetch Wipe.boxPC Wipe.boxBytes) {allowed : Writable} (permits : Wipe.Permits allowed)
    (live : Frame.Regs) {data : RV32Memory.Bytes} {input : Buf} (rep : Frame.Represents data input)
    (block : Fin 5) (region : live 21 = LeafFinal.src.off) (index : live (src idx) = offset block + idx.val.toUInt32) :
    let last := RegionRead.result live data (pc idx + 14) (src idx) (src idx) (dst idx)
    RV32Memory.run fetch allowed 15 ⟨⟨pc idx, live⟩, data⟩ = some ⟨⟨pc idx + 36, last⟩, data⟩ ∧
      last (dst idx) = (inB input LeafFinal.src 1 false (offset block) idx.val.toUInt32).toUInt32 := by
  obtain ⟨_, bound, access, value⟩ := RegionValue.read permits rep LeafFinal.src region
    (show live (src idx) < LeafFinal.src.len by rw [index]; exact inside block idx)
  refine ⟨RegionRead.compactRun code runtime live data allowed bound access, ?_⟩
  simp [RegionRead.result, value, inB, ← index]

end LeanKey.Machine.WholeRead

#print axioms LeanKey.Machine.WholeRead.inside
#print axioms LeanKey.Machine.WholeRead.read
