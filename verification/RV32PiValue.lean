import verification.RV32PiBlock
import verification.RV32PiInputs
import verification.RV32ThetaParity

set_option autoImplicit false

namespace LeanKey.Machine.PiValue

open LeanNative LeanNative.RV32Leaf LeanNative.RV32Block PiBlock ThetaValue

def column (bytes : UInt32 → UInt8) (off : UInt32) := parity bytes off ^^^ limb bytes (off + 160)

def low (bytes : UInt32 → UInt8) := limb bytes 8 ^^^ column bytes 0 ^^^
  ((column bytes 16 <<< 1) ||| (column bytes 20 >>> 31))

def high (bytes : UInt32 → UInt8) := limb bytes 12 ^^^ column bytes 4 ^^^
  ((column bytes 16 >>> 31) ||| (column bytes 20 <<< 1))

def Output (live initial : Frame.Regs) (bytes : UInt32 → UInt8) :=
  live 2 = initial 2 ∧ live 24 = initial 24 ∧ live 27 = initial 27 ∧
    live 13 = (initial 27 <<< 26) >>> 31 ∧ live 10 = high bytes ∧
    live 11 = low bytes ∧ live 12 = high bytes

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem compute (regs : Frame.Regs) (word : UInt32 → UInt32) (bytes : UInt32 → UInt8)
    (inputs : PiInputs.Inputs regs word bytes) : Output (block.foldl (update word) regs) regs bytes := by
  obtain ⟨read, b16, b17, b182, b183⟩ := inputs
  simp [Output, block, part0, part1, part2, part3, part4, part5, part6, part7, part8,
    update, value, Op.eval, b16, b17, b182, b183]
  have swap (left right rest : UInt32) : left ||| (right ||| rest) = right ||| (left ||| rest) := by
    rw [← UInt32.or_assoc, UInt32.or_comm left right, UInt32.or_assoc]
  have flip (left right rest : UInt32) : left ^^^ (right ^^^ rest) = right ^^^ (left ^^^ rest) := by
    rw [← UInt32.xor_assoc, UInt32.xor_comm left right, UInt32.xor_assoc]
  have w36 : word 36 = (bytes 181).toUInt32 := read 36 (by decide)
  have w40 : word 40 = (bytes 180).toUInt32 := read 40 (by decide)
  have w44 : word 44 = (bytes 179).toUInt32 := read 44 (by decide)
  have w48 : word 48 = (bytes 178).toUInt32 := read 48 (by decide)
  have w52 : word 52 = (bytes 177).toUInt32 := read 52 (by decide)
  have w56 : word 56 = (bytes 143).toUInt32 := read 56 (by decide)
  have w60 : word 60 = (bytes 176).toUInt32 := read 60 (by decide)
  have w64 : word 64 = (bytes 142).toUInt32 := read 64 (by decide)
  have w68 : word 68 = (bytes 141).toUInt32 := read 68 (by decide)
  have w72 : word 72 = (bytes 140).toUInt32 := read 72 (by decide)
  have w76 : word 76 = (bytes 139).toUInt32 := read 76 (by decide)
  have w80 : word 80 = (bytes 138).toUInt32 := read 80 (by decide)
  have w84 : word 84 = (bytes 137).toUInt32 := read 84 (by decide)
  have w88 : word 88 = (bytes 136).toUInt32 := read 88 (by decide)
  have w92 : word 92 = (bytes 103).toUInt32 := read 92 (by decide)
  have w96 : word 96 = (bytes 102).toUInt32 := read 96 (by decide)
  have w100 : word 100 = (bytes 101).toUInt32 := read 100 (by decide)
  have w104 : word 104 = (bytes 100).toUInt32 := read 104 (by decide)
  have w108 : word 108 = (bytes 99).toUInt32 := read 108 (by decide)
  have w112 : word 112 = (bytes 98).toUInt32 := read 112 (by decide)
  have w116 : word 116 = (bytes 97).toUInt32 := read 116 (by decide)
  have w120 : word 120 = (bytes 96).toUInt32 := read 120 (by decide)
  have w124 : word 124 = (bytes 63).toUInt32 := read 124 (by decide)
  have w128 : word 128 = (bytes 62).toUInt32 := read 128 (by decide)
  have w132 : word 132 = (bytes 61).toUInt32 := read 132 (by decide)
  have w136 : word 136 = (bytes 60).toUInt32 := read 136 (by decide)
  have w140 : word 140 = (bytes 59).toUInt32 := read 140 (by decide)
  have w144 : word 144 = (bytes 58).toUInt32 := read 144 (by decide)
  have w148 : word 148 = (bytes 57).toUInt32 := read 148 (by decide)
  have w152 : word 152 = (bytes 56).toUInt32 := read 152 (by decide)
  have w156 : word 156 = (bytes 23).toUInt32 := read 156 (by decide)
  have w160 : word 160 = (bytes 22).toUInt32 := read 160 (by decide)
  have w164 : word 164 = (bytes 21).toUInt32 := read 164 (by decide)
  have w168 : word 168 = (bytes 20).toUInt32 := read 168 (by decide)
  have w172 : word 172 = (bytes 19).toUInt32 := read 172 (by decide)
  have w176 : word 176 = (bytes 18).toUInt32 := read 176 (by decide)
  have w180 : word 180 = (bytes 80).toUInt32 := read 180 (by decide)
  have w184 : word 184 = (bytes 167).toUInt32 := read 184 (by decide)
  have w188 : word 188 = (bytes 166).toUInt32 := read 188 (by decide)
  have w192 : word 192 = (bytes 165).toUInt32 := read 192 (by decide)
  have w196 : word 196 = (bytes 164).toUInt32 := read 196 (by decide)
  have w200 : word 200 = (bytes 163).toUInt32 := read 200 (by decide)
  have w204 : word 204 = (bytes 162).toUInt32 := read 204 (by decide)
  have w208 : word 208 = (bytes 161).toUInt32 := read 208 (by decide)
  have w212 : word 212 = (bytes 160).toUInt32 := read 212 (by decide)
  have w216 : word 216 = (bytes 127).toUInt32 := read 216 (by decide)
  have w220 : word 220 = (bytes 126).toUInt32 := read 220 (by decide)
  have w224 : word 224 = (bytes 125).toUInt32 := read 224 (by decide)
  have w228 : word 228 = (bytes 124).toUInt32 := read 228 (by decide)
  have w232 : word 232 = (bytes 123).toUInt32 := read 232 (by decide)
  have w236 : word 236 = (bytes 122).toUInt32 := read 236 (by decide)
  have w240 : word 240 = (bytes 121).toUInt32 := read 240 (by decide)
  have w244 : word 244 = (bytes 120).toUInt32 := read 244 (by decide)
  have w248 : word 248 = (bytes 87).toUInt32 := read 248 (by decide)
  have w252 : word 252 = (bytes 86).toUInt32 := read 252 (by decide)
  have w256 : word 256 = (bytes 85).toUInt32 := read 256 (by decide)
  have w260 : word 260 = (bytes 84).toUInt32 := read 260 (by decide)
  have w264 : word 264 = (bytes 83).toUInt32 := read 264 (by decide)
  have w268 : word 268 = (bytes 82).toUInt32 := read 268 (by decide)
  have w272 : word 272 = (bytes 81).toUInt32 := read 272 (by decide)
  have w276 : word 276 = (bytes 47).toUInt32 := read 276 (by decide)
  have w280 : word 280 = (bytes 46).toUInt32 := read 280 (by decide)
  have w284 : word 284 = (bytes 45).toUInt32 := read 284 (by decide)
  have w288 : word 288 = (bytes 44).toUInt32 := read 288 (by decide)
  have w292 : word 292 = (bytes 43).toUInt32 := read 292 (by decide)
  have w296 : word 296 = (bytes 42).toUInt32 := read 296 (by decide)
  have w300 : word 300 = (bytes 41).toUInt32 := read 300 (by decide)
  have w304 : word 304 = (bytes 40).toUInt32 := read 304 (by decide)
  have w308 : word 308 = (bytes 7).toUInt32 := read 308 (by decide)
  have w312 : word 312 = (bytes 6).toUInt32 := read 312 (by decide)
  have w316 : word 316 = (bytes 5).toUInt32 := read 316 (by decide)
  have w320 : word 320 = (bytes 4).toUInt32 := read 320 (by decide)
  have w324 : word 324 = (bytes 3).toUInt32 := read 324 (by decide)
  have w328 : word 328 = (bytes 2).toUInt32 := read 328 (by decide)
  have w332 : word 332 = (bytes 1).toUInt32 := read 332 (by decide)
  have w336 : word 336 = (bytes 0).toUInt32 := read 336 (by decide)
  have w340 : word 340 = (bytes 15).toUInt32 := read 340 (by decide)
  have w344 : word 344 = (bytes 14).toUInt32 := read 344 (by decide)
  have w348 : word 348 = (bytes 13).toUInt32 := read 348 (by decide)
  have w352 : word 352 = (bytes 12).toUInt32 := read 352 (by decide)
  have w356 : word 356 = (bytes 11).toUInt32 := read 356 (by decide)
  have w360 : word 360 = (bytes 10).toUInt32 := read 360 (by decide)
  have w364 : word 364 = (bytes 9).toUInt32 := read 364 (by decide)
  have w368 : word 368 = (bytes 8).toUInt32 := read 368 (by decide)
  simp (config := { maxSteps := 500000 }) only [low, high, column, parity, limb, PackedWord.low,
    w36, w40, w44, w48, w52, w56, w60, w64, w68, w72, w76, w80,
    w84, w88, w92, w96, w100, w104, w108, w112, w116, w120, w124, w128,
    w132, w136, w140, w144, w148, w152, w156, w160, w164, w168, w172, w176,
    w180, w184, w188, w192, w196, w200, w204, w208, w212, w216, w220, w224,
    w228, w232, w236, w240, w244, w248, w252, w256, w260, w264, w268, w272,
    w276, w280, w284, w288, w292, w296, w300, w304, w308, w312, w316, w320,
    w324, w328, w332, w336, w340, w344, w348, w352, w356, w360, w364, w368,
    UInt32.reduceAdd, UInt32.or_assoc, swap, UInt32.or_comm, UInt32.xor_assoc, flip, UInt32.xor_comm, and_self]

end LeanKey.Machine.PiValue

#print axioms LeanKey.Machine.PiValue.compute
