import Spec.Fast.Address
import LeanKey.Fast.Signer

namespace Spec.Fast

open LeanKey.Fast

theorem context_writes (s : Buf) : Writes s (contextF s) 536 42 LeanKey.FRAME := by
  have first := put32_writes s 536 0x00286c65 (by decide)
  have tag := first.append (put32_writes _ 540 0x616e5350 (by decide)) rfl
  have name := tag.append (put32_writes _ 544 0x48494e43 (by decide)) rfl
  have node := name.append (put32_writes _ 548 0x533a6e31 (by decide)) rfl
  have bottom := node.append (put32_writes _ 552 0x383a6835 (by decide)) rfl
  have middle := bottom.append (put32_writes _ 556 0x2e352e31 (by decide)) rfl
  have top := middle.append (put32_writes _ 560 0x383a6b31 (by decide)) rfl
  have fors := top.append (put32_writes _ 564 0x36613130 (by decide)) rfl
  have radix := fors.append (put32_writes _ 568 0x77313676 (by decide)) rfl
  have sum := radix.append (put32_writes _ 572 0x33365433 (by decide)) rfl
  have tens := sum.append (store_writes _ 576 0x34 (by decide)) rfl
  have done := tens.append (store_writes _ 577 0x30 (by decide)) rfl
  exact done.recode (by decide +kernel)

theorem Writes.extend {s mid off len data} (first : Writes s mid off len data)
    (src dst count : UInt32) (next : dst.toNat = off + len) (low : 400 ≤ src.toNat)
    (earlier : src.toNat + count.toNat ≤ off) (fits : dst.toNat + count.toNat ≤ arena) :
    Writes s (copy mid src dst count) off (len + count.toNat) (data ++ bytesAt s src.toNat count.toNat) := by
  have last := copy_spec mid src dst count (by omega) fits (.inl (by omega))
  rw [first.out.bytesAt low (.inl earlier)] at last
  exact first.append last next

theorem randomizer_input (s : Buf) :
    let staged := copy (copy (contextF s) 450 700 32) 432 732 18
    Writes (contextF s) (copy (copy staged 536 750 42) 500 792 36) 700 128
      (bytesAt s 450 32 ++ bytesAt s 432 18 ++ LeanKey.FRAME ++ bytesAt s 500 36) := by
  have first := copy_spec (contextF s) 450 700 32 (by decide) (by decide) (by decide)
  have key := first.extend 432 732 18 rfl (by decide) (by decide) (by decide)
  have framed := key.extend 536 750 42 rfl (by decide) (by decide) (by decide)
  have result := framed.extend 500 792 36 rfl (by decide) (by decide) (by decide)
  have frame := context_writes s
  simp only [UInt32.reduceToNat, frame.bytes] at result
  rw [frame.out.bytesAt (o' := 450) (l' := 32) (by decide) (.inl (by decide)),
    frame.out.bytesAt (o' := 432) (l' := 18) (by decide) (.inl (by decide)),
    frame.out.bytesAt (o' := 500) (l' := 36) (by decide) (.inl (by decide))] at result
  exact result

end Spec.Fast
