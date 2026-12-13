import verification.RV32ChainResume

set_option autoImplicit false

namespace LeanKey.Machine.WotsBackHead

open LeanNative LeanNative.RV32Leaf LeanNative.RV32Memory LeanKey.Fast

def Code (fetch : Fetch) : Prop :=
  fetchInst fetch 0x6006646e = some (.compact .add 9 0 10) ∧ CopyBlock.Call fetch 0x60066470 ∧
  fetchInst fetch 0x6006647c = some (.equality false false 9 18 0x96c) ∧
  fetchInst fetch 0x60066480 = none ∧ storeAt fetch 0x60066480 = none ∧
  stackAt fetch 0x60066480 = none ∧ loadAt fetch 0x60066480 = some ⟨18, 8, 740⟩ ∧
  fetchInst fetch 0x60066484 = none ∧ storeAt fetch 0x60066484 = none ∧
  stackAt fetch 0x60066484 = some ⟨false, 10, 60⟩ ∧
  fetchInst fetch 0x60066486 = some (.immediate 9 10 1193) ∧ CopyBlock.Call fetch 0x6006648a ∧
  fetchInst fetch 0x60066496 = none ∧ storeAt fetch 0x60066496 = some ⟨9, 8, 0⟩

instance (fetch : Fetch) : Decidable (Code fetch) := by unfold Code; infer_instance

def registers (live : Frame.Regs) (byte : UInt8) (reg : Reg) :=
  if reg = 9 then Wipe.base + 3240 else WotsLoad.result live 0x60066496 byte reg

theorem run {fetch : Fetch} (code : Code fetch) (runtime : Loaded fetch Wipe.boxPC Wipe.boxBytes)
    (live : Frame.Regs) (data : RV32Memory.Bytes) (base : live 18 = Wipe.base)
    (ptr : live 10 = Wipe.base) (top : live 2 = 0x611fff00)
    (dest : RV32Word.load data (0x611fff00 + 60) = Wipe.base + 2047) :
    let byte := data (Wipe.base + 740)
    RV32Memory.run fetch Frame.sampleRam 22 ⟨⟨0x6006646e, live⟩, data⟩ =
      some ⟨⟨0x6006649a, registers live byte⟩, RV32Memory.put data (Wipe.base + 3240) byte⟩ := by
  obtain ⟨mv, call, branch, nr, ns, nt, lb, nr', ns', lw, add, call', nr'', sb⟩ := code
  rw [reg_next _ mv]
  change RV32Memory.run fetch Frame.sampleRam (8 + 13) ⟨⟨0x60066470, _⟩, _⟩ = _
  rw [RV32Memory.run_append (lift_run (BoxCall.call runtime call _) Frame.sampleRam _) 13,
    reg_next _ branch]
  simp [execute, State.read, State.write, Wipe.called, Op.eval, ptr, base]
  rw [load_next _ nr ns nt lb (by change Frame.sampleRam (live 18 + 740) = true; rw [base]; decide),
    stack_next _ nr' ns' lw (by change wordAllowed Frame.sampleRam (live 2 + 60) = true; rw [top]; decide), reg_next _ add]
  change RV32Memory.run fetch Frame.sampleRam (8 + 1) ⟨⟨0x6006648a, _⟩, _⟩ = _
  rw [RV32Memory.run_append (lift_run (BoxCall.call runtime call' _) Frame.sampleRam _) 1]
  have slot : RV32Word.load data 0x611fff3c = Wipe.base + 2047 := dest
  rw [store_next _ nr'' sb (by
    simp [Store.address, State.read, State.write, stackExec, StackOp.address,
      Wipe.called, readByte, top, slot]; decide)]
  simp [RV32Memory.run, RV32Memory.write, Store.address, State.read, State.write,
    stackExec, StackOp.address, Wipe.called, readByte, Load.address, top, slot, base]
  refine ⟨?_, rfl⟩
  funext reg
  by_cases tmp : reg = 9
  · subst reg; rfl
  by_cases value : reg = 8
  · subst reg; rfl
  by_cases arg : reg = 10
  · subst reg; rfl
  simp (config := { contextual := true }) [registers, WotsLoad.result, Wipe.called, tmp, value, arg]

theorem saved {before after : RV32Memory.Bytes} (prior : WotsSpills.Saved before 9)
    (same : ∀ addr, 0x611fff00 ≤ addr → after addr = before addr) : WotsSpills.Saved after 9 := by
  intro pos bound
  rw [← prior pos bound]
  have fits : ∀ pos : Fin 12, ∀ offset : Fin 4,
      0x611fff00 ≤ 0x611fff00 + WotsSpills.offset pos + offset.val.toUInt32 := by decide +kernel
  apply RV32Word.load_congr <;> apply same
  · simpa only [show (0 : Fin 4).val.toUInt32 = 0 by rfl, UInt32.add_zero] using fits pos 0
  all_goals first | exact fits pos 1 | exact fits pos 2 | exact fits pos 3

def Ready (regs : Frame.Regs) (input : Buf) (origin : Machine) (final : Machine) :=
  final.cpu.pc = 0x6006649a ∧ final.cpu.regs 2 = 0x611fff00 ∧ final.cpu.regs 18 = Wipe.base ∧
  final.cpu.regs 20 = 0 ∧ final.cpu.regs 23 = Wipe.base + 3257 ∧ WotsWindow.Pointers final.cpu.regs 7 ∧
  WotsSpills.Saved final.data 9 ∧ Frame.Represents final.data (LaneResume.snapshot final.data) ∧
  wotsChains (copyLoop (LaneResume.snapshot final.data) 740 3240 18 1) false 1 = wotsChains input false 0 ∧
  ∃ prior, WotsEntry.Ready regs input origin prior ∧ ∀ addr, 0x611fff48 ≤ addr → final.data addr = prior.data addr

theorem advance {fetch : Fetch} (code : Code fetch) (runtime : Loaded fetch Wipe.boxPC Wipe.boxBytes)
    {regs : Frame.Regs} {origin : Machine} {mid : Machine} {input : Buf} (returned : ChainResume.Returned regs input origin mid) :
    ∃ final, RV32Memory.run fetch Frame.sampleRam 22 mid = some final ∧ Ready regs input origin final := by
  obtain ⟨pc, ptr, top, rep, source, caller, entered, abi, above⟩ := returned
  obtain ⟨_, _, _, _, _, _, _, _, base, index, last, pointers, _, _, start, window, high⟩ := entered
  obtain ⟨_, _, _, _, _, slots, _, _, prior, ready, intact⟩ := window
  have same (addr : UInt32) (large : 0x611fff00 ≤ addr) : mid.data addr = start.data addr :=
    (above addr large).trans (high addr (UInt32.le_trans (by decide) large))
  have savedWords := saved slots same
  obtain ⟨_, _, _, r18, r19, r20, r21, r22, r23, r24, r25, r26, r27⟩ := abi
  have step := run code runtime mid.cpu.regs mid.data (r18.trans base) ptr top (savedWords 2 (by decide))
  have byte : mid.data (Wipe.base + 740) = load (LaneResume.snapshot mid.data) 740 := by
    rw [_root_.Spec.Fast.load_at _ _ (by decide)]; exact rep 740 (by decide)
  dsimp only at step
  rw [← pc, byte] at step
  have stored := Frame.store_byte rep 3240 (load (LaneResume.snapshot mid.data) 740) (by decide)
  have stable (addr : UInt32) (large : 0x611fff00 ≤ addr) :
      RV32Memory.put mid.data (Wipe.base + 3240) (load (LaneResume.snapshot mid.data) 740) addr = start.data addr := by
    rw [RV32Memory.put, ite_eq_right (Ne.symm (UInt32.ne_of_lt (UInt32.lt_of_lt_of_le (by decide) large))), same addr large]
  refine ⟨_, step, rfl, top, r18.trans base, r20.trans index, r23.trans last, ?_, saved slots stable,
    ?_, ?_, prior, ready, ?_⟩
  · intro pos bound
    have kept : ∀ idx : Fin 7, registers mid.cpu.regs (load (LaneResume.snapshot mid.data) 740)
        (WotsPointers.pointer idx) = caller.cpu.regs (WotsPointers.pointer idx) := by
      exact fun idx => (show ∀ idx : Fin 7, WotsPointers.pointer idx = 21 ∨ WotsPointers.pointer idx = 22 ∨
        WotsPointers.pointer idx = 24 ∨ WotsPointers.pointer idx = 25 ∨ WotsPointers.pointer idx = 26 ∨
        WotsPointers.pointer idx = 27 ∨ WotsPointers.pointer idx = 19 by decide +kernel) idx |>.elim
          (fun h => by rw [h]; exact r21) (fun h => by
            rcases h with h | h | h | h | h | h <;> rw [h]
            · exact r22
            · exact r24
            · exact r25
            · exact r26
            · exact r27
            · exact r19)
    exact (kept pos).trans (pointers pos bound)
  · rw [LaneResume.recover stored]; exact stored
  · rw [LaneResume.recover stored]
    rw [copy, ite_eq_left (by decide), copyLoop, dite_eq_left (by decide)] at source
    exact source
  · intro addr large; exact (stable addr (UInt32.le_trans (by decide) large)).trans (intact addr large)

end LeanKey.Machine.WotsBackHead

#print axioms LeanKey.Machine.WotsBackHead.run
#print axioms LeanKey.Machine.WotsBackHead.saved
#print axioms LeanKey.Machine.WotsBackHead.advance
