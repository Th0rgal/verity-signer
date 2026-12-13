import verification.RV32LeafIndex
import verification.RV32LeavesPop

set_option autoImplicit false

namespace LeanKey.Machine.LeavesLoop

open LeanNative LeanNative.RV32Leaf LeanNative.RV32Memory LeanKey.Fast LeafIndex

def Body (fetch rom : Fetch) :=
  ∀ {index : UInt32} {buf : Buf} {mid : Machine}, index < 1024 → Ready index buf mid →
    ∃ steps final, mappedRun fetch rom Frame.sampleRam steps mid = some final ∧
      final.cpu.pc = 0x6006a814 ∧ final.cpu.regs 10 = Wipe.base ∧ Live index final.cpu.regs ∧
      Frame.Represents final.data (wotsPkF buf 2 0 index (offset index)) ∧ Above mid.data final.data

structure Exit (initial : Machine) (output : Buf) (final : Machine) : Prop where
  pc : final.cpu.pc = 0x6006a81c
  ptr : final.cpu.regs 10 = Wipe.base
  stack : final.cpu.regs 2 = 0x611fff80
  rep : Frame.Represents final.data output
  same : Above initial.data final.data

theorem run {fetch rom : Fetch} (code : LeavesBack.Code fetch) (body : Body fetch rom)
    {index : UInt32} {buf : Buf} {mid : Machine} (active : index < 1024) (ready : Ready index buf mid) :
    ∃ steps final, mappedRun fetch rom Frame.sampleRam steps mid = some final ∧
      Exit mid (leavesF buf 2 0 28648 1024 index) final := by
  obtain ⟨steps, last, ran, pc, ptr, live, rep, same⟩ := body active ready
  have back := LeavesBack.run code Frame.sampleRam last.cpu.regs last.data
  rw [← pc, LeavesBack.target, live.count, live.leaf] at back
  have through := (mapped_append ran 3).trans (lift_mapped back rom)
  have inc : (index + 1).toNat = index.toNat + 1 := by
    rw [UInt32.toNat_add]; change (index.toNat + 1) % 4294967296 = _
    change index.toNat < 1024 at active
    exact Nat.mod_eq_of_lt (by omega)
  rw [leavesF, dite_eq_left active]
  by_cases done : 1024 = index + 1
  · rw [ite_eq_left done] at through
    rw [leavesF, dite_eq_right (by rw [← done]; decide)]
    exact ⟨_, _, through, rfl, ptr, live.stack, rep, same⟩
  · rw [ite_eq_right done] at through
    have more : index + 1 < 1024 := by
      change index.toNat < 1024 at active
      rw [← UInt32.toNat_inj] at done
      change 1024 ≠ (index + 1).toNat at done
      change (index + 1).toNat < 1024; omega
    let next : Machine := ⟨⟨0x60069e92, LeavesBack.registers last.cpu.regs⟩, last.data⟩
    have resumed : Ready (index + 1) (wotsPkF buf 2 0 index (offset index)) next :=
      ⟨rfl, ptr, LeafIndex.next live, rep, (slot same).trans ready.slot⟩
    obtain ⟨cost, final, rest, exit⟩ := run code body more resumed
    exact ⟨_, final, (mapped_append through cost).trans rest, exit.pc, exit.ptr, exit.stack, exit.rep,
      same.trans exit.same⟩
termination_by 1024 - index.toNat
decreasing_by change index.toNat < 1024 at active; omega

theorem intact {caller : Frame.Regs} {before after : RV32Memory.Bytes}
    (top : LeavesFrame.sp caller = 0x611fff80) (saved : LeavesFrame.Intact caller before)
    (same : Above before after) : LeavesFrame.Intact caller after := by
  have word (off : UInt32) (bounds : ∀ i : Fin 4, 0x611fff80 ≤ 0x611fff80 + off + i.val.toUInt32) :
      RV32Word.load after (0x611fff80 + off) = RV32Word.load before (0x611fff80 + off) := by
    apply RV32Word.load_congr
    · exact same _ (by simpa only [show (0 : Fin 4).val.toUInt32 = 0 from rfl, UInt32.add_zero] using bounds 0)
    · exact same _ (bounds 1)
    · exact same _ (bounds 2)
    · exact same _ (bounds 3)
  simpa (disch := decide +kernel) only [LeavesFrame.Intact, top, word] using saved

end LeanKey.Machine.LeavesLoop

#print axioms LeanKey.Machine.LeavesLoop.run
#print axioms LeanKey.Machine.LeavesLoop.intact
