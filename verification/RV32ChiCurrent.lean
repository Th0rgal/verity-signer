import verification.RV32ChiLow
import verification.RV32ChiHigh
import verification.RV32ChiValue
import verification.RV32ChiCurrentCode

set_option autoImplicit false

namespace LeanKey.Machine.ChiCurrent

open LeanNative LeanNative.RV32Leaf ReadSlice ThetaValue ThetaParity

theorem lowAccess {allowed : RV32Memory.Writable} (live : Reg → UInt32) (data : RV32Memory.Bytes)
    (addr : UInt32) (ptr : live 19 = addr + 7)
    (all : ∀ i : Fin 8, allowed (addr + i.val.toUInt32) = true) :
    permits allowed data 0x60063c38 live ChiLow.events := by
  simp [ChiLow.events, permits, access, applyOne, RV32Block.Permits,
    State.read, Wipe.called, RhoFetch.regs, ptr, UInt32.add_assoc]
  exact ⟨by simpa using all 0, all 1, all 2, all 3, all 4, all 5, all 6⟩

theorem highAccess {allowed : RV32Memory.Writable} (live : Reg → UInt32) (data : RV32Memory.Bytes)
    (last : allowed (live 19) = true) : permits allowed data 0x60063cc8 live ChiHigh.events := by
  simp [ChiHigh.events, permits, access, RV32Block.Permits, State.read, last]

theorem computed (live : Reg → UInt32) (data spilled : RV32Memory.Bytes) (off : UInt32)
    (ptr : live 19 = Wipe.base + off + 7) (last : spilled (live 19) = data (live 19)) :
    let first := ChiLow.registers live data
    let final := ChiHigh.registers first spilled
    first 10 = limb (bytes data) off ∧ final 10 = limb (bytes data) (off + 4) ∧
    first 2 = live 2 ∧ first 19 = live 19 ∧ final 2 = live 2 ∧ final 9 = live 9 ∧
    final 19 = live 19 ∧ final 23 = live 23 ∧ final 24 = live 24 ∧ final 25 = live 25 := by
  simp [ChiLow.registers, ChiHigh.registers, ChiLow.events, ChiHigh.events, ReadSlice.result,
    applyOne, RV32Block.update, RV32Block.value, State.read, Wipe.called, RhoFetch.regs, Op.eval, last]
  have swap (left right rest : UInt32) : left ||| (right ||| rest) = right ||| (left ||| rest) := by
    rw [← UInt32.or_assoc, UInt32.or_comm left right, UInt32.or_assoc]
  simp (config := { ground := true }) only [ptr, limb, bytes, PackedWord.low, UInt32.add_assoc,
    UInt32.add_zero, UInt32.or_assoc, swap, UInt32.or_comm, and_self]

open RoundsStack

theorem spill {fetch : Fetch} {pc off : UInt32} (code : ChiIndex.StackWord fetch pc true 10 off)
    {allowed : RV32Memory.Writable} (live : Reg → UInt32) (data : RV32Memory.Bytes)
    (access : RV32Memory.wordAllowed allowed (live 2 + off) = true) :
    RV32Memory.run fetch allowed 1 ⟨⟨pc, live⟩, data⟩ = some ⟨⟨pc + 4, live⟩,
      RV32Word.store data (live 2 + off) (live 10)⟩ := by
  obtain ⟨nr, ns, nt, nl, sw⟩ := code
  rw [RV32Memory.word_next _ nr ns nt nl sw (by exact access)]
  rfl

def saved (data : RV32Memory.Bytes) (top off : UInt32) :=
  RV32Word.store (RV32Word.store data (top + 360) (limb (bytes data) off)) (top + 356)
    (limb (bytes data) (off + 4))

theorem run {fetch : Fetch} (low : ChiLow.Code fetch) (high : ChiHigh.Code fetch) (stores : Code fetch)
    (runtime : Loaded fetch Wipe.boxPC Wipe.boxBytes) {allowed : RV32Memory.Writable}
    (arena : Wipe.Permits allowed) {regs : Frame.Regs} (stack : Stack allowed regs)
    (live : Frame.Regs) (data : RV32Memory.Bytes) (top : live 2 = sp regs) (off : UInt32)
    (ptr : live 19 = Wipe.base + off + 7)
    (fits : ∀ i : Fin 8, Wipe.base ≤ Wipe.base + off + i.val.toUInt32 ∧
      Wipe.base + off + i.val.toUInt32 < Wipe.limit) :
    ∃ final : Frame.Regs, RV32Memory.run fetch allowed 86 ⟨⟨0x60063c38, live⟩, data⟩ =
      some ⟨⟨0x60063ce0, final⟩, saved data (sp regs) off⟩ ∧ final 2 = sp regs ∧ final 9 = live 9 ∧
        final 19 = live 19 ∧ final 23 = live 23 ∧ final 24 = live 24 ∧ final 25 = live 25 := by
  have permitted := fun i => arena _ (fits i).1 (fits i).2
  have first := ChiLow.run low runtime live data (lowAccess _ _ _ ptr permitted)
  let mid := ChiLow.registers live data
  let spilled := RV32Word.store data (sp regs + 360) (mid 10)
  have last : spilled (live 19) = data (live 19) := by
    rw [ptr]; exact unchanged stack.apart (by decide) (fits 7).2 _ _
  obtain ⟨lo, hi, midTop, addr, finalTop, kept⟩ := computed live data spilled off ptr last
  have spEq : mid 2 = sp regs := midTop.trans top
  have saveLow := spill stores.1 mid data (allowed := allowed) (by rw [spEq]; exact stack.words 90)
  rw [spEq] at saveLow
  have second := ChiHigh.run high runtime mid spilled (allowed := allowed)
    (highAccess _ _ (by change allowed (ChiLow.registers live data 19) = true; rw [addr, ptr]; exact permitted 7))
  let final := ChiHigh.registers mid spilled
  have finalEq : final 2 = sp regs := finalTop.trans top
  have saveHigh := spill stores.2.1 final spilled (allowed := allowed) (by rw [finalEq]; exact stack.words 89)
  rw [finalEq] at saveHigh
  have start := (RV32Memory.run_append first 1).trans saveLow
  have both := (RV32Memory.run_append start 7).trans second
  refine ⟨final, (RV32Memory.run_append both 1).trans (saveHigh.trans ?_), finalEq, kept⟩
  have stored : spilled = RV32Word.store data (sp regs + 360) (limb (bytes data) off) := by
    exact congrArg (RV32Word.store data (sp regs + 360)) lo
  rw [show final 10 = _ from hi, stored]
  rfl

end LeanKey.Machine.ChiCurrent

#print axioms LeanKey.Machine.ChiCurrent.lowAccess
#print axioms LeanKey.Machine.ChiCurrent.highAccess
#print axioms LeanKey.Machine.ChiCurrent.computed
#print axioms LeanKey.Machine.ChiCurrent.spill
#print axioms LeanKey.Machine.ChiCurrent.run
