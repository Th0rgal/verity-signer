import verification.RV32WriteLane

set_option autoImplicit false

namespace LeanKey.Machine.LaneResume

open LeanNative LeanKey.Fast LeanKey.Upstream _root_.Spec.Fast

def snapshot (data : RV32Memory.Bytes) : Buf :=
  ⟨⟨(List.ofFn (fun index : Fin arena => data (Wipe.base + UInt32.ofNat index.val))).toArray⟩,
    by simp only [ByteArray.size, List.size_toArray, List.length_ofFn]⟩

theorem recover {data : RV32Memory.Bytes} {input : Buf} (rep : Frame.Represents data input) :
    snapshot data = input := by
  obtain ⟨bytes, size⟩ := input
  have same : (snapshot data).data = bytes := by
    apply ByteArray.ext
    apply Array.ext
    · simpa only [snapshot, List.size_toArray, List.length_ofFn, ByteArray.size] using size.symm
    intro index left right
    have small : index < arena := by
      simpa only [snapshot, List.size_toArray, List.length_ofFn] using left
    simp only [snapshot, List.getElem_toArray, List.getElem_ofFn]
    rw [rep index small]
    simp [at_, Array.getD, show index < bytes.size from right]
  subst bytes
  rfl

def afterSqueeze (hashed : Buf) :=
  let leaves := leavesF hashed 2 0 28648 1024 0
  let root := levelsF leaves 2 0 28648 1024 10 0
  extendRoot (shakeAt (copy (address root 2 0 8 0 0 0) 400 740 32) 700 72 3900 144) 0

def afterPermute (permuted : Buf) := afterSqueeze (squeezeF KeygenSponge.dst permuted 0 0 (by decide))

def afterAbsorb (mixed : Buf) := afterPermute (permute mixed)

def resume (current : Buf) := afterAbsorb (xorLanes KeygenSponge.src 31 true 0 current 1)

theorem keygen {regs : Frame.Regs} {input : Buf}
    {final : RV32Memory.Machine} (stored : WriteLane.Stored .shake regs KeygenSponge.dst (KeygenSponge.prepared input) final) :
    resume (snapshot final.data) = keygenF input := by
  rw [recover stored.2.1, KeygenSponge.source, sponge,
    ShortAbsorb.source _ _ _ (by decide), xorLanes, dite_eq_left (by decide)]
  rfl

open OracleComp OracleSpec leanSphincs.Model

theorem signing (oracle : QueryImpl RandomPermutationOracles Id)
    (forward : ∀ state, oracle (.inr (.forward state)) = leanSphincs.Keccak.keccakF1600 state)
    {regs : Frame.Regs} {input : Buf} {final : RV32Memory.Machine}
    (stored : WriteLane.Stored .shake regs KeygenSponge.dst (KeygenSponge.prepared input) final) :
    signedBytes (signF (resume (snapshot final.data))) = simulateQ oracle (do
      let keys ← leanSphincs.Spec.keygen (bytesAt input 400 32) 10
      leanSphincs.Spec.sign keys.2 (bytesAt input 500 36)) := by
  rw [keygen stored, keyed_sign_upstream oracle forward]

end LeanKey.Machine.LaneResume

#print axioms LeanKey.Machine.LaneResume.recover
#print axioms LeanKey.Machine.LaneResume.keygen
#print axioms LeanKey.Machine.LaneResume.signing
