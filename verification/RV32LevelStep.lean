import verification.RV32LevelSlots

set_option autoImplicit false

namespace LeanKey.Machine.LevelStep

open LeanNative LeanNative.RV32Leaf LeanNative.RV32Memory LeanKey.Fast LevelRange LevelSlots LevelsEntry

structure Code (fetch : Fetch) : Prop where
  call : LevelsAddressCall.Code fetch
  address : Address.Code fetch
  setup : ParentSetup.Code fetch
  parents : ParentBody.Code fetch
  back : LevelsBack.Code fetch

def input (level : Fin 11) (buf : Buf) := address buf 2 0 2 0 (level.val.toUInt32 + 1) 0

def result (level : Fin 11) (buf : Buf) := parentsF (input level buf) (base level) (count level) 0

def pc (level : Fin 11) : UInt32 := if level.val.toUInt32 = 10 then 0x60069b90 else 0x60069624

structure Ready (caller : Frame.Regs) (level : Fin 11) (buf : Buf) (mid : Machine) : Prop where
  position : mid.cpu.pc = pc level
  live : Live level mid.cpu.regs
  saved : Saved caller mid.data
  rep : Frame.Represents mid.data buf

theorem head {fetch : Fetch} (code : Code fetch) {caller : Frame.Regs} {level : Fin 11}
    (active : level.val < 10) {buf : Buf} {mid : Machine} (ready : Ready caller level buf mid) :
    ∃ final, RV32Memory.run fetch Frame.sampleRam 588 mid = some final ∧
      final.cpu.pc = 0x60069686 ∧ final.cpu.regs 8 = Wipe.base ∧ ParentBody.Live level 0 final.cpu.regs ∧
      Frame.Represents final.data (input level buf) ∧ Saved caller final.data ∧
      RV32Word.load final.data (top + 20) = width level ∧
      RV32Word.load final.data (top + 24) = (level + 1).val.toUInt32 ∧ KeygenKeep.Above mid.data final.data := by
  obtain ⟨entry, live, saved, rep⟩ := ready
  have branch : ∀ lev : Fin 11, lev.val < 10 → pc lev = 0x60069624 := by decide +kernel
  rw [branch level active] at entry
  have start := LevelsAddressCall.run code.call Frame.sampleRam mid.cpu.regs mid.data
    (by rw [live.stack]; unfold LevelsAddressCall.Access; decide)
  rw [← entry] at start
  obtain ⟨last, data, called, abi, output, high⟩ := LevelsInvoke.run code.address mid.cpu.regs mid.data buf
    level.val.toUInt32 live.stack live.arena live.index saved.layer saved.tree rep
  obtain ⟨stack, size, ptr, context⟩ := LevelSlots.setup live abi
  have setup := ParentSetup.run code.setup Frame.sampleRam last data (by rw [stack]; decide)
    (by rw [size]; exact (UInt32.ne_of_lt (step level active).1).symm)
  have kept : Saved caller data := by
    apply Saved.keep _ high
    unfold LevelsAddressCall.saved
    rw [live.stack]; exact saved.store _ 24 (.inr rfl)
  have slot := word (before := LevelsAddressCall.saved mid.cpu.regs mid.data) (after := data) high
    (top + 24) (by decide)
  rw [LevelsAddressCall.saved, live.stack, RV32Word.load_store, live.index, (step level active).2.2.2.2.1] at slot
  have through := (RV32Memory.run_append start 564).trans called
  refine ⟨_, (RV32Memory.run_append through 13).trans setup, rfl, ptr, context, ?_, ?_, ?_, ?_, ?_⟩
  all_goals dsimp only [ParentSetup.saved]; rw [stack]
  · exact spill output _
  · exact kept.store _ 20 (.inl rfl)
  · rw [RV32Word.load_store, size]
  · rw [XorFrame.load_other _ _ _ _ _ (by decide +kernel), slot]
  · refine KeygenKeep.Above.trans ?_ (aboveStore _ _ 20 (.inl rfl))
    refine KeygenKeep.Above.trans ?_ (above high)
    unfold LevelsAddressCall.saved
    rw [live.stack]; exact aboveStore _ _ 24 (.inr rfl)

theorem advance {level : Fin 11} (active : level.val < 10) {regs : Frame.Regs}
    (ptr : regs 8 = Wipe.base) (context : ParentBody.Live level (count level) regs)
    (slots : UInt32 → UInt32) (prior : slots 20 = width level) (slot : slots 24 = (level + 1).val.toUInt32) :
    Live (level + 1) (LevelsBack.registers regs slots) := by
  obtain ⟨_, size, root, _⟩ := step level active
  refine ⟨context.stack, ptr, context.ptr, slot, context.guard, context.width.trans size, ?_,
    context.bias, context.flag, context.limit⟩
  change regs 23 + slots 20 * 18 = _
  rw [context.root, prior, UInt32.mul_comm, root]

theorem resume {fetch : Fetch} (code : LevelsBack.Code fetch) {caller : Frame.Regs} {level : Fin 11}
    (active : level.val < 10) {buf : Buf} {out : Machine} (returned : out.cpu.pc = 0x60069612)
    (ptr : out.cpu.regs 8 = Wipe.base) (context : ParentBody.Live level (count level) out.cpu.regs)
    (output : Frame.Represents out.data buf) (kept : Saved caller out.data)
    (prior : RV32Word.load out.data (top + 20) = width level)
    (slot : RV32Word.load out.data (top + 24) = (level + 1).val.toUInt32) :
    ∃ final, RV32Memory.run fetch Frame.sampleRam 7 out = some final ∧ Ready caller (level + 1) buf final ∧
      final.data = out.data := by
  have back := LevelsBack.run code Frame.sampleRam out.cpu.regs out.data
    (by rw [context.stack]; decide) (by rw [context.stack]; decide) (by rw [context.stack]; decide)
  dsimp only at back
  rw [← returned, context.stack] at back
  refine ⟨_, back, ⟨?_, advance active ptr context (fun off => RV32Word.load out.data (top + off)) prior slot,
    kept, output⟩, rfl⟩
  simp only [pc, slot, kept.height]

theorem run {fetch rom : Fetch} (code : Code fetch) (short : ParentHash.Short fetch rom)
    (protectedBytes : ∀ addr, rom addr ≠ none → Frame.sampleRam addr = false)
    {caller : Frame.Regs} {level : Fin 11} (active : level.val < 10) {buf : Buf} {mid : Machine}
    (ready : Ready caller level buf mid) :
    ∃ steps final, mappedRun fetch rom Frame.sampleRam steps mid = some final ∧
      Ready caller (level + 1) (result level buf) final ∧ KeygenKeep.Above mid.data final.data := by
  obtain ⟨first, start, entry, arena, live, rep, saved, old, inc, initial⟩ := head code active ready
  have pos := (step level active).1
  obtain ⟨cost, out, body, returned, ptr, context, output, high⟩ := ParentLoop.run code.parents short
    protectedBytes active pos entry arena live rep
  have kept := saved.keep high
  have slot := (word high (top + 24) (by decide)).trans inc
  have prior := (word high (top + 20) (by decide)).trans old
  obtain ⟨final, back, ready', same⟩ := resume code.back active returned ptr context output kept prior slot
  have through := (mapped_append (lift_mapped start rom) cost).trans body
  exact ⟨_, final, (mapped_append through 7).trans (lift_mapped back rom), ready',
    by rw [same]; exact initial.trans (above high)⟩

end LeanKey.Machine.LevelStep

#print axioms LeanKey.Machine.LevelStep.head
#print axioms LeanKey.Machine.LevelStep.run
