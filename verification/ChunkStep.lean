module

public import Batteries.Data.List.Basic
import all Batteries.Data.List.Basic

namespace LeanKey.Upstream

private theorem collect (width : Nat) (positive : 0 < width) (rest : List UInt8)
    (pending : Array UInt8) (done : Array (List UInt8)) (bound : pending.size ≤ width) :
    List.toChunks.go width rest pending done = done.toList ++
      (pending.toList ++ rest.take (width - pending.size)) ::
      (rest.drop (width - pending.size)).toChunks width := by
  induction rest generalizing pending done with
  | nil =>
    cases width with
    | zero => contradiction
    | succ width => simp [List.toChunks.go, List.toChunks]
  | cons byte rest previous =>
    rw [List.toChunks.go]
    split
    · rename_i full
      have size := eq_of_beq full
      rw [previous _ _ (by simp; omega), size, Nat.sub_self, List.take_zero,
        List.drop_zero, List.append_nil, Array.toList_push, List.append_assoc]
      cases width with
      | zero => contradiction
      | succ width =>
        change _ = done.toList ++ pending.toList :: List.toChunks.go (width + 1) rest #[byte] #[]
        rw [previous _ _ (by simp)]
        simp
    · rename_i partialSize
      have small : pending.size < width := Nat.lt_of_le_of_ne bound (fun same => partialSize (by simp [same]))
      rw [previous _ _ (by rw [Array.size_push]; omega), Array.size_push,
        show width - pending.size = width - (pending.size + 1) + 1 by omega]
      simp [List.append_assoc]

public theorem chunk_step (width : Nat) (positive : 0 < width) (byte : UInt8) (rest : List UInt8) :
    (byte :: rest).toChunks width = (byte :: rest).take width ::
      ((byte :: rest).drop width).toChunks width := by
  cases width with
  | zero => contradiction
  | succ width =>
    change List.toChunks.go (width + 1) rest #[byte] #[] = _
    rw [collect _ positive _ _ _ (by simp)]
    simp

end LeanKey.Upstream

#print axioms LeanKey.Upstream.chunk_step
