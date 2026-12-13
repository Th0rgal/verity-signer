import verification.RV32WholeHead

set_option autoImplicit false

namespace LeanKey.Machine.WholeEarly

open LeanNative LeanNative.RV32Leaf LeanNative.RV32Memory LeanKey.Fast

structure Live (block : Fin 5) (top : UInt32) (live : Frame.Regs) : Prop where
  stack : live 2 = top
  region : live 21 = LeafFinal.src.off
  len : live 22 = LeafFinal.src.len
  offset : live 25 = WholeRead.offset block
  one : live 18 = 1
  two : live 26 = 2
  three : live 20 = 3
  four : live 23 = 4

structure Slots (allowed : Writable) (top : UInt32) (block : Fin 5) (data : RV32Memory.Bytes) : Prop where
  offset : RV32Word.load data (top + 116) = WholeRead.offset block
  len : RV32Word.load data (top + 120) = LeafFinal.src.len
  read116 : wordAllowed allowed (top + 116) = true
  read120 : wordAllowed allowed (top + 120) = true

private def Reload (fetch : Fetch) (pc : UInt32) (r : Reg) (off : UInt32) :=
  fetchInst fetch pc = none ∧ storeAt fetch pc = none ∧ stackAt fetch pc = some ⟨false, r, off⟩

def Code (fetch : Fetch) : Prop :=
  fetchInst fetch 0x600642f4 = some (.alu .add 8 18 25) ∧
  fetchInst fetch 0x600642f8 = some (.branch true 8 22 0x268) ∧ WholeRead.Code fetch 1 ∧
  fetchInst fetch 0x60064584 = some (.alu .add 8 26 25) ∧ Reload fetch 0x60064588 10 120 ∧
  fetchInst fetch 0x6006458a = some (.branch true 8 10 (0x60064308 - 0x6006458a)) ∧ WholeRead.Code fetch 2 ∧
  fetchInst fetch 0x6006432c = some (.alu .add 8 20 25) ∧ Reload fetch 0x60064330 10 120 ∧
  fetchInst fetch 0x60064332 = some (.branch true 8 10 0x268) ∧ WholeRead.Code fetch 3 ∧
  Reload fetch 0x600645be 9 116 ∧ fetchInst fetch 0x600645c0 = some (.compact .add 9 9 23) ∧
  Reload fetch 0x600645c2 10 120 ∧ fetchInst fetch 0x600645c4 = some (.branch true 9 10 (0x60064342 - 0x600645c4)) ∧
  WholeRead.Code fetch 4 ∧ fetchInst fetch 0x60064366 = some (.jump 0x264)

instance (fetch) : Decidable (Code fetch) := by unfold Code Reload; infer_instance

def byte (buf : Buf) (block : Fin 5) (n : UInt32) :=
  (inB buf LeafFinal.src 1 false (WholeRead.offset block) n).toUInt32

structure Ready (block : Fin 5) (top : UInt32) (buf : Buf) (before after : Frame.Regs) : Prop where
  stack : after 2 = top
  region : after 21 = LeafFinal.src.off
  byte0 : after 27 = before 27
  byte1 : after 22 = byte buf block 1
  byte2 : after 26 = byte buf block 2
  byte3 : after 25 = byte buf block 3
  byte4 : after 20 = byte buf block 4

private def set (live : Frame.Regs) (dst : Reg) (v : UInt32) (r : Reg) :=
  if r = dst then v else live r

private def gateRegs (live : Frame.Regs) (block : Fin 5) (idx : Fin 8) :=
  let src := WholeRead.src idx
  let next := set live src (WholeRead.offset block + idx.val.toUInt32)
  if idx = 1 then next else set next 10 LeafFinal.src.len

private def result (live : Frame.Regs) (data : RV32Memory.Bytes) (block : Fin 5) (idx : Fin 8) :=
  RegionRead.result (gateRegs live block idx) data (WholeRead.pc idx + 14)
    (WholeRead.src idx) (WholeRead.src idx) (WholeRead.dst idx)

attribute [-instance] instLawfulBCmpCompare_mathlib in
private theorem gate1 {fetch : Fetch} (i0 : fetchInst fetch 0x600642f4 = some (.alu .add 8 18 25))
    (i1 : fetchInst fetch 0x600642f8 = some (.branch true 8 22 0x268))
    {block : Fin 5} {live : Frame.Regs} {allowed : Writable} {data : RV32Memory.Bytes}
    (len : live 22 = LeafFinal.src.len)
    (offset : live 25 = WholeRead.offset block) (part : live 18 = 1) :
    RV32Memory.run fetch allowed 2 ⟨⟨0x600642f4, live⟩, data⟩ =
      some ⟨⟨WholeRead.pc 1, gateRegs live block 1⟩, data⟩ := by
  have inside : WholeRead.offset block + 1 < LeafFinal.src.len := WholeRead.inside block 1
  rw [reg_next _ i0,
    reg_next _ i1]
  simp [RV32Memory.run, execute, Op.eval, State.read, State.write, len, offset, UInt32.add_comm (1 : UInt32), part, inside]
  refine ⟨rfl, ?_⟩
  funext r
  by_cases a : r = 8 <;> simp [gateRegs, WholeRead.src, set, *]

attribute [-instance] instLawfulBCmpCompare_mathlib in
private theorem gate2 {fetch : Fetch} (i0 : fetchInst fetch 0x60064584 = some (.alu .add 8 26 25))
    (i1 : Reload fetch 0x60064588 10 120)
    (i2 : fetchInst fetch 0x6006458a = some (.branch true 8 10 (0x60064308 - 0x6006458a)))
    {block : Fin 5} {live : Frame.Regs} {allowed : Writable} {data : RV32Memory.Bytes}
    {top : UInt32} (sp : live 2 = top) (slots : Slots allowed top block data)
    (offset : live 25 = WholeRead.offset block) (part : live 26 = 2) :
    RV32Memory.run fetch allowed 3 ⟨⟨0x60064584, live⟩, data⟩ =
      some ⟨⟨WholeRead.pc 2, gateRegs live block 2⟩, data⟩ := by
  have inside : WholeRead.offset block + 2 < LeafFinal.src.len := WholeRead.inside block 2
  rw [reg_next _ i0,
    stack_next _ i1.1 i1.2.1 i1.2.2 (by change wordAllowed allowed (live 2 + 120) = true; rw [sp]; exact slots.read120),
    reg_next _ i2]
  simp [RV32Memory.run, execute, Op.eval, State.read, State.write, stackExec, StackOp.address, sp, slots.len, offset, UInt32.add_comm (2 : UInt32), part, inside]
  refine ⟨rfl, ?_⟩
  funext r
  by_cases a : r = 8 <;> by_cases b : r = 10 <;> simp [gateRegs, WholeRead.src, set, *]

attribute [-instance] instLawfulBCmpCompare_mathlib in
private theorem gate3 {fetch : Fetch} (i0 : fetchInst fetch 0x6006432c = some (.alu .add 8 20 25))
    (i1 : Reload fetch 0x60064330 10 120)
    (i2 : fetchInst fetch 0x60064332 = some (.branch true 8 10 0x268))
    {block : Fin 5} {live : Frame.Regs} {allowed : Writable} {data : RV32Memory.Bytes}
    {top : UInt32} (sp : live 2 = top) (slots : Slots allowed top block data)
    (offset : live 25 = WholeRead.offset block) (part : live 20 = 3) :
    RV32Memory.run fetch allowed 3 ⟨⟨0x6006432c, live⟩, data⟩ =
      some ⟨⟨WholeRead.pc 3, gateRegs live block 3⟩, data⟩ := by
  have inside : WholeRead.offset block + 3 < LeafFinal.src.len := WholeRead.inside block 3
  rw [reg_next _ i0,
    stack_next _ i1.1 i1.2.1 i1.2.2 (by change wordAllowed allowed (live 2 + 120) = true; rw [sp]; exact slots.read120),
    reg_next _ i2]
  simp [RV32Memory.run, execute, Op.eval, State.read, State.write, stackExec, StackOp.address, sp, slots.len, offset, UInt32.add_comm (3 : UInt32), part, inside]
  refine ⟨rfl, ?_⟩
  funext r
  by_cases a : r = 8 <;> by_cases b : r = 10 <;> simp [gateRegs, WholeRead.src, set, *]

attribute [-instance] instLawfulBCmpCompare_mathlib in
private theorem gate4 {fetch : Fetch} (i0 : Reload fetch 0x600645be 9 116)
    (i1 : fetchInst fetch 0x600645c0 = some (.compact .add 9 9 23))
    (i2 : Reload fetch 0x600645c2 10 120)
    (i3 : fetchInst fetch 0x600645c4 = some (.branch true 9 10 (0x60064342 - 0x600645c4)))
    {block : Fin 5} {live : Frame.Regs} {allowed : Writable} {data : RV32Memory.Bytes}
    {top : UInt32} (sp : live 2 = top) (slots : Slots allowed top block data)
    (part : live 23 = 4) :
    RV32Memory.run fetch allowed 4 ⟨⟨0x600645be, live⟩, data⟩ =
      some ⟨⟨WholeRead.pc 4, gateRegs live block 4⟩, data⟩ := by
  have inside : WholeRead.offset block + 4 < LeafFinal.src.len := WholeRead.inside block 4
  rw [stack_next _ i0.1 i0.2.1 i0.2.2 (by change wordAllowed allowed (live 2 + 116) = true; rw [sp]; exact slots.read116),
    reg_next _ i1,
    stack_next _ i2.1 i2.2.1 i2.2.2 (by change wordAllowed allowed (live 2 + 120) = true; rw [sp]; exact slots.read120),
    reg_next _ i3]
  simp [RV32Memory.run, execute, Op.eval, State.read, State.write, stackExec, StackOp.address, sp, slots.len, slots.offset, part, inside]
  refine ⟨rfl, ?_⟩
  funext r
  by_cases a : r = 9 <;> by_cases b : r = 10 <;> simp [gateRegs, WholeRead.src, set, *]

private theorem read {fetch : Fetch} {idx : Fin 8} (code : WholeRead.Code fetch idx)
    (runtime : Loaded fetch Wipe.boxPC Wipe.boxBytes) {allowed : Writable} (permits : Wipe.Permits allowed)
    (live : Frame.Regs) {data : RV32Memory.Bytes} {buf : Buf} (rep : Frame.Represents data buf)
    (block : Fin 5) (region : gateRegs live block idx 21 = LeafFinal.src.off)
    (pos : gateRegs live block idx (WholeRead.src idx) = WholeRead.offset block + idx.val.toUInt32) :
    RV32Memory.run fetch allowed 15 ⟨⟨WholeRead.pc idx, gateRegs live block idx⟩, data⟩ =
      some ⟨⟨WholeRead.pc idx + 36, result live data block idx⟩, data⟩ ∧
    result live data block idx (WholeRead.dst idx) = byte buf block idx.val.toUInt32 :=
  WholeRead.read code runtime permits _ rep block region pos

theorem run {fetch : Fetch} (code : Code fetch) (runtime : Loaded fetch Wipe.boxPC Wipe.boxBytes)
    {allowed : Writable} (permits : Wipe.Permits allowed) {block : Fin 5} {top : UInt32}
    {live : Frame.Regs} {data : RV32Memory.Bytes} {buf : Buf} (start : Live block top live)
    (slots : Slots allowed top block data) (rep : Frame.Represents data buf) :
    ∃ last, RV32Memory.run fetch allowed 73 ⟨⟨0x600642f4, live⟩, data⟩ =
      some ⟨⟨0x600645ca, last⟩, data⟩ ∧ Ready block top buf live last := by
  obtain ⟨a, b, l1, c, d, e, l2, f, g, h, l3, i, j, k, m, l4, jump⟩ := code
  have g1 := gate1 a b start.len start.offset start.one (allowed := allowed) (data := data)
  obtain ⟨r1, v1⟩ := read l1 runtime permits live rep block start.region rfl
  let s1 := result live data block 1
  have g2 := gate2 c d e (live := s1) start.stack slots start.offset start.two
  obtain ⟨r2, v2⟩ := read l2 runtime permits s1 rep block start.region rfl
  let s2 := result s1 data block 2
  have g3 := gate3 f g h (live := s2) start.stack slots start.offset start.three
  obtain ⟨r3, v3⟩ := read l3 runtime permits s2 rep block start.region rfl
  let s3 := result s2 data block 3
  have g4 := gate4 i j k m (live := s3) start.stack slots start.four
  obtain ⟨r4, v4⟩ := read l4 runtime permits s3 rep block start.region rfl
  let last := result s3 data block 4
  have leave : RV32Memory.run fetch allowed 1 ⟨⟨0x60064366, last⟩, data⟩ =
      some ⟨⟨0x600645ca, last⟩, data⟩ := by rw [reg_next _ jump]; rfl
  have p1 := (RV32Memory.run_append g1 15).trans r1
  have p2 := (RV32Memory.run_append g2 15).trans r2
  have p3 := (RV32Memory.run_append g3 15).trans r3
  have p4 := (RV32Memory.run_append g4 15).trans r4
  have half := (RV32Memory.run_append p1 18).trans p2
  have third := (RV32Memory.run_append half 18).trans p3
  have fourth := (RV32Memory.run_append third 19).trans p4
  exact ⟨last, (RV32Memory.run_append fourth 1).trans leave, start.stack, start.region, rfl, v1, v2, v3, v4⟩

end LeanKey.Machine.WholeEarly

#print axioms LeanKey.Machine.WholeEarly.Code
#print axioms LeanKey.Machine.WholeEarly.run
