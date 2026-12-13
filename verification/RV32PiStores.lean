import verification.RV32ThetaStores

set_option autoImplicit false

namespace LeanKey.Machine.PiStores

open LeanNative LeanNative.RV32Leaf LeanNative.RV32Memory

def Code (fetch : Fetch) : Prop :=
  fetchInst fetch 0x60062ea4 = none ∧ storeAt fetch 0x60062ea4 = some ⟨24, 12, 200⟩ ∧
  ThetaStores.Pair fetch 0x60062ea8 201 19 ∧
  ThetaStores.Pair fetch 0x60062eb8 202 9 ∧
  ThetaStores.Pair fetch 0x60062ec8 203 27 ∧
  ThetaStores.Pair fetch 0x60062ed8 204 8 ∧
  ThetaStores.Pair fetch 0x60062ee8 205 23 ∧
  ThetaStores.Pair fetch 0x60062ef8 206 22 ∧
  ThetaStores.Pair fetch 0x60062f08 207 20

instance (fetch : Fetch) : Decidable (Code fetch) := by unfold Code; infer_instance

def Access (allowed : Writable) (base : UInt32) : Prop :=
  ∀ i : Fin 8, allowed (base + (200 + i.val.toUInt32)) = true

def saved (regs : Reg → UInt32) (data : Bytes) : Bytes :=
  let base := regs 24
  let data := put data (base + 200) (regs 12).toUInt8
  let data := put data (base + 201) (regs 19).toUInt8
  let data := put data (base + 202) (regs 9).toUInt8
  let data := put data (base + 203) (regs 27).toUInt8
  let data := put data (base + 204) (regs 8).toUInt8
  let data := put data (base + 205) (regs 23).toUInt8
  let data := put data (base + 206) (regs 22).toUInt8
  put data (base + 207) (regs 20).toUInt8

private theorem next {fetch : Fetch} {pc offset : UInt32} {src : Reg}
    (code : ThetaStores.Pair fetch pc offset src) (runtime : Loaded fetch Wipe.boxPC Wipe.boxBytes)
    (allowed : Writable) (live : Reg → UInt32) (data : Bytes)
    (access : allowed (live 24 + offset) = true) (source : src ≠ 0 ∧ src ≠ 1 ∧ src ≠ 10 ∧ src ≠ 11)
    (fuel : Nat) :
    RV32Memory.run fetch allowed (9 + fuel) ⟨⟨pc, live⟩, data⟩ =
      RV32Memory.run fetch allowed fuel ⟨⟨pc + 16, Wipe.called live (pc + 12)⟩,
        put data (live 24 + offset) (live src).toUInt8⟩ := by
  obtain ⟨call, nr, store⟩ := code
  obtain ⟨nz, link, a0, a1⟩ := source
  refine RV32Memory.run_append (first := 9) ?_ fuel
  refine (run_append (lift_run (BoxCall.call runtime call live) allowed data) 1).trans ?_
  refine (store_next (state := ⟨⟨pc + 12, Wipe.called live (pc + 12)⟩, data⟩)
    (fuel := 0) (allowed := allowed) ⟨24, src, offset⟩ nr store access).trans ?_
  simp [RV32Memory.run, write, Store.address, State.read, Wipe.called, nz, link, a0, a1,
    UInt32.add_assoc]

private theorem recalled (live : Reg → UInt32) (a b : UInt32) :
    Wipe.called (Wipe.called live a) b = Wipe.called live b := by
  funext r
  simp [Wipe.called]
  split <;> simp_all

theorem run {fetch : Fetch} (code : Code fetch) (runtime : Loaded fetch Wipe.boxPC Wipe.boxBytes)
    (allowed : Writable) (regs : Reg → UInt32) (data : Bytes) (access : Access allowed (regs 24)) :
    RV32Memory.run fetch allowed 64 ⟨⟨0x60062ea4, regs⟩, data⟩ =
      some ⟨⟨0x60062f18, Wipe.called regs 0x60062f14⟩, saved regs data⟩ := by
  obtain ⟨nr, store, p1, p2, p3, p4, p5, p6, p7⟩ := code
  rw [store_next _ nr store (access 0)]
  simp only [write, UInt32.reduceAdd]
  rw [next p1 runtime allowed regs _ (access 1) (by decide) 54]
  simp only [UInt32.reduceAdd]
  rw [next p2 runtime allowed (Wipe.called regs 0x60062eb4) _ (access 2) (by decide) 45, recalled]
  simp only [UInt32.reduceAdd]
  rw [next p3 runtime allowed (Wipe.called regs 0x60062ec4) _ (access 3) (by decide) 36, recalled]
  simp only [UInt32.reduceAdd]
  rw [next p4 runtime allowed (Wipe.called regs 0x60062ed4) _ (access 4) (by decide) 27, recalled]
  simp only [UInt32.reduceAdd]
  rw [next p5 runtime allowed (Wipe.called regs 0x60062ee4) _ (access 5) (by decide) 18, recalled]
  simp only [UInt32.reduceAdd]
  rw [next p6 runtime allowed (Wipe.called regs 0x60062ef4) _ (access 6) (by decide) 9, recalled]
  simp only [UInt32.reduceAdd]
  rw [next p7 runtime allowed (Wipe.called regs 0x60062f04) _ (access 7) (by decide) 0, recalled]
  rfl

end LeanKey.Machine.PiStores

#print axioms LeanKey.Machine.PiStores.run
