import verification.RV32FullBlock

set_option autoImplicit false

namespace LeanKey.Machine.FullBlocks

open LeanNative LeanNative.RV32Leaf LeanNative.RV32Memory LeanKey.Fast

structure Code (fetch rom : Fetch) : Prop where
  block : FullBlock.Code fetch
  call : WholeResume.RoundsCode fetch
  rounds : SqueezeRestart.Code fetch rom
  back : WholeResume.BackCode fetch
  again : WholeCall.Invoke fetch
  final : WholeResume.FinalCode fetch

structure Partial (buf : Buf) (mid : Machine) : Prop where
  pc : mid.cpu.pc = 0x600640ee
  stack : mid.cpu.regs 2 = 0x611fff30
  args : mid.cpu.regs 1 = 0x600657e0 ∧ mid.cpu.regs 10 = LeafFinal.src.off ∧
    mid.cpu.regs 11 = LeafFinal.src.len ∧ mid.cpu.regs 12 = 1 ∧ mid.cpu.regs 13 = 1 ∧
    mid.cpu.regs 14 = 680 ∧ mid.cpu.regs 15 = Wipe.base ∧ mid.cpu.regs 16 = 0
  rep : Frame.Represents mid.data buf

structure PartialAt (region : Region) (buf : Buf) (mid : Machine) : Prop extends Partial buf mid where
  dst : mid.cpu.regs 18 = region.off
  len : mid.cpu.regs 24 = region.len

theorem next {region : Region} {block : Fin 5} {buf : Buf} {before after : Machine}
    (done : FullBlock.Permuted region block buf before) (entry : WholeResume.AtXor block before after) :
    let updated := permute (FullBlock.mixed block buf)
    if block.val < 4 then FullBlock.Ready region (block + 1) updated after else PartialAt region updated after := by
  have dst := (entry.kept 18 (by decide)).trans done.dst
  have len := (entry.kept 24 (by decide)).trans done.len
  have rep := done.rep
  rw [← entry.data] at rep
  dsimp only
  split
  · rename_i more
    have pos := (by decide +kernel : ∀ num : Fin 5, num.val < 4 →
      WholeResume.offset num + 136 = WholeRead.offset (num + 1)) block more
    exact ⟨entry.pc, ⟨entry.link.trans (ite_eq_left more), entry.src, entry.len, entry.tag,
      entry.flag.trans (ite_eq_left more), entry.pos.trans pos, entry.arena, entry.lane⟩,
      entry.stack.trans done.stack, rep, WholeResume.nextCounter done.returned entry more,
      (entry.kept 20 (by decide)).trans done.returned.tag, (entry.kept 21 (by decide)).trans done.returned.src,
      dst, len⟩
  · rename_i last
    have pos := (by decide +kernel : ∀ num : Fin 5, ¬ num.val < 4 → WholeResume.offset num + 136 = 680) block last
    exact ⟨⟨entry.pc, entry.stack.trans done.stack, ⟨entry.link.trans (ite_eq_right last), entry.src,
      entry.len, entry.tag, entry.flag.trans (ite_eq_right last), entry.pos.trans pos, entry.arena, entry.lane⟩,
      rep⟩, dst, len⟩

def tailHash (buf : Buf) := permute (xorLanes LeafFinal.src 1 true 680 buf 0)

theorem run {fetch rom : Fetch} (code : Code fetch rom) (space : FullBlock.Space rom)
    {region : Region} {block : Fin 5} {buf : Buf} {origin : Machine} (ready : FullBlock.Ready region block buf origin) :
    ∃ steps final tail, mappedRun fetch rom LeafSeed.inner steps origin = some final ∧ PartialAt region tail final ∧
      tailHash tail = absorbF LeafFinal.src 1 buf (WholeRead.offset block) := by
  obtain ⟨steps, mid, body, done⟩ := FullBlock.advance code.block code.call code.rounds space ready
  obtain ⟨after, resume, entry⟩ := WholeResume.resume code.back code.again code.final LeafSeed.inner done.returned
  have ran := (mapped_append body _).trans (lift_mapped resume rom)
  have branch := next done entry
  have full := (by decide +kernel : ∀ num : Fin 5, WholeRead.offset num ≤ LeafFinal.src.len ∧
    136 ≤ LeafFinal.src.len - WholeRead.offset num) block
  rw [absorbF, dite_eq_left full]
  by_cases more : block.val < 4
  · rw [ite_eq_left more] at branch
    have smaller : 5 - (block + 1).val < 5 - block.val := (by decide : ∀ num : Fin 5,
      num.val < 4 → 5 - (num + 1).val < 5 - num.val) block more
    obtain ⟨cost, final, tail, rest, partialCall, eq⟩ := run code space branch
    have pos := (by decide +kernel : ∀ num : Fin 5, num.val < 4 →
      WholeRead.offset num + 136 = WholeRead.offset (num + 1)) block more
    rw [pos]
    exact ⟨_, final, tail, (mapped_append ran cost).trans rest, partialCall, eq⟩
  · rw [ite_eq_right more] at branch
    have pos := (by decide +kernel : ∀ num : Fin 5, ¬ num.val < 4 → WholeRead.offset num + 136 = 680) block more
    rw [pos, absorbF, dite_eq_right (by decide)]
    exact ⟨_, after, _, ran, branch, rfl⟩
termination_by 5 - block.val
decreasing_by exact smaller

def Reached (region : Region) (caller : Machine) (final : Machine) :=
  ∃ tail, LeafRequest.Entered region caller ∧ PartialAt region tail final ∧
    tailHash tail = absorbF LeafFinal.src 1 (zeroF (LaneResume.snapshot caller.data) 0) 0 ∧
    ∀ addr, LeafSeed.inner addr = false → final.data addr = SpongeClear.cleared caller.cpu.regs caller.data addr

theorem first {fetch rom : Fetch} (code : Code fetch rom) (space : FullBlock.Space rom)
    {region caller origin} (ready : LeafRequest.Ready region caller origin) :
    ∃ steps final, mappedRun fetch rom LeafSeed.inner steps origin = some final ∧ Reached region caller final := by
  obtain ⟨steps, final, tail, ran, args, eq⟩ := run code space (region := region) (block := 0) (origin := origin)
    ⟨ready.pc, ready.args, ready.stack, ready.rep, ⟨ready.remaining,ready.offset,ready.len,ready.threshold⟩, ready.tag, ready.src, ready.dst, ready.output⟩
  refine ⟨steps, final, ran, tail, ready.entry, args, eq, ?_⟩
  intro addr outside
  rw [mappedRun_frame ran addr outside, ready.memory]

end LeanKey.Machine.FullBlocks

#print axioms LeanKey.Machine.FullBlocks.next
#print axioms LeanKey.Machine.FullBlocks.run
#print axioms LeanKey.Machine.FullBlocks.first
