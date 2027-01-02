import Tests.ProofBenchmark

namespace Xylem.Tests.BytesProofs

open Xylem.Core Xylem.Tests.ProofBenchmark

private def required :=
  let unsigned := ["U16", "U32", "U64"]
  let wrappers := ["I32", "I64", "F32", "F64"]
  let words := ["LE", "BE"].flatMap fun e =>
    ((unsigned ++ wrappers).flatMap fun w => [s!"push{w}{e}_layout", s!"read{w}{e}_push"]) ++
    (unsigned.map fun w => s!"read{w}{e}_bounds") ++
    (wrappers.flatMap fun w => [s!"read{w}{e}_word", s!"read{w}{e}_short"])
  words ++ ["byteAtU32_exact", "byteAtU64_exact", "matchesAtLoop_exact", "matchAt", "sliceEq_exact",
    "startsWith_exact", "indexOfLoop_none", "indexOfLoop_first", "indexOf_none", "indexOf_first",
    "hexDigitByte_exact", "toHexLoop_done", "toHexLoop_step", "toHexLoop_length", "toHex_render",
    "parseHexNibble_exact", "fromHexLoop_done", "fromHexLoop_short", "fromHexLoop_step", "fromHex_odd", "fromHex_even"]

-- These are pure word expressions: no arrays, library definitions or
-- serialization-specific lemmas should be necessary to prove them.
private def testBits : IO Unit := do
  let src := "core module Bits exposing (id)\n\nid : Byte -> Byte\nid b = b\n"
  let verify (stmt : String) := verifyProjectModules [("Bits.xy", src)]
    [("Bits.xy", "Bits.hol", "proof Bits\n\ntheorem checkBits : " ++ stmt ++ "\n  by grind\n")] false ["Bits.xy"]
  let signed := "UInt64.wrappingToInt (UInt64.wrappingFromInt x) = x"
  for stmt in ["forall (x : Int). inI64 x -> " ++ signed,
      "forall (b : Byte). b = Byte.bitOr (Byte.shl (Byte.lshr b 4) 4) (Byte.bitAnd b 15u8)",
      "forall (x : UInt32). UInt32.bitAnd x 4294967295u32 = x",
      "forall (x : UInt64). UInt64.lshr (UInt64.shl x 63) 63 = UInt64.bitAnd x 1u64",
      "forall (x : Int32). Int32.fromUInt32 (UInt32.fromInt32 x) = x"] do
    discard <| IO.ofExcept (verify stmt)
  for stmt in ["forall (x : Int). " ++ signed,
      "forall (x : Int). 0 <= x -> " ++ signed,
      "forall (b : Byte). Byte.bitOr (Byte.shl (Byte.lshr b 4) 4) (Byte.bitAnd b 7u8) = b",
      "forall (b : Byte). Byte.lshr (Byte.shl b 1) 1 = b",
      "forall (x : UInt64). UInt64.lshr (UInt64.shl x 63) 63 = UInt64.bitAnd x 3u64",
      "forall (x : UInt32) (y : UInt32). UInt32.bitOr x y = x",
      "forall (x : Int32). Int32.toInt x = UInt32.toInt (UInt32.fromInt32 x)",
      "forall (x : UInt32). UInt32.shl x 32 = 0u32",
      "forall (x : Byte). Byte.lshr x 8 = 0u8"] do
    match verify stmt with
    | .error e => unless e.contains "theorem `checkBits`:" do throw <| IO.userError e
    | .ok _ => throw <| IO.userError s!"invalid bit claim accepted: {stmt}"
  let x := HolTerm.var "x" .int
  let wrap := HolTerm.app (.const "UInt64.wrappingFromInt" (.arrow .int (.adt "UInt64" []))) x
  let back := HolTerm.app (.const "UInt64.wrappingToInt" (.arrow (.adt "UInt64" []) .int)) wrap
  let law <- IO.ofExcept (Thm.bitEq back x)
  unless law.hyps.length == 1 && law.hyps.all (alphaEq 64 (.inI64 x)) do
    throw <| IO.userError "lost i64 hypothesis on a logical integer"
  for bad in [HolTerm.intLit (i64Max + 1), .intLit (i64Min - 1), .app (.const "Byte.toInt" (.arrow .byte .int)) x,
      .app (.app (.const "Int.shl" (.arrow .int (.arrow .int .int))) x) (.intLit (-1)),
      .app (.app (.const "Int.shl" (.arrow .int (.arrow .int .int))) x) x] do
    if (Thm.bitEq bad bad).isOk then throw <| IO.userError s!"unsupported bit operation: {bad.render}"
  if (Thm.bitEq wrap x).isOk then throw <| IO.userError "accepted differing word types"

private def testContracts (c : Corpus) : IO Unit := do
  for (guard, weaker, expected) in [
      ("shift < 32", "shift <= 32", "byteAtU32_invalid_shift"),
      ("shift < 64", "shift <= 64", "byteAtU64_invalid_shift"),
      ("i + rem <= String.length s", "i + rem <= String.length s + 1", "fromHexLoop_index_bounds"),
      ("pos + j + rem <= Array.length hay", "pos + j + rem <= Array.length hay + 1", "matchesAtLoop_index_bounds")] do
    let files := [(c.xy, c.hol, c.contracts.replace guard weaker)]
    match verifyProjectModules [(c.xy, c.source)] files true [c.xy] with
    | .error e => unless e.contains expected do throw <| IO.userError e
    | .ok _ => throw <| IO.userError s!"accepted weaker guard: {weaker}"

-- Swap *both* halves of U16LE. The very same proof of the round trip
-- works on both implementations. Only the independent layout distinguishes
-- them. Treat the two edits as one replacement in the mutation harness.
private def swappedEndian (c : Corpus) : IO (String × String × String × String) := do
  let change := c.source.replace "pushU16LE buf v =\n  let b0 = Byte.wrappingFromInt v\n      b1 = Byte.wrappingFromInt (Int.lshr v 8)"
    "pushU16LE buf v =\n  let b0 = Byte.wrappingFromInt (Int.lshr v 8)\n      b1 = Byte.wrappingFromInt v"
  let both := change.replace "Int.bitOr b0 (Int.shl b1 8)" "Int.bitOr (Int.shl b0 8) b1"
  let law <- c.requireLaw "readU16LE_push"
  for src in [c.source, both] do
    discard <| strict c.xy c.hol src (c.contracts ++ law.statement ++ "  by grind [readU16LE, pushU16LE]\n")
  return ("pushU16LE_layout", c.source, both, "Bytes.pushU16LE [] 0x1234 == [52u8, 18u8]")

-- Every edit must still pass strict verification without the behavioral
-- proofs. The last column is checked in the interpreter before and after.
private def mutations : List (String × String × String × String) :=
  let a := "(Array.asSlice &[255u8])"
  let ab := "(Array.asSlice &[255u8, 0u8])"
  let empty := "(Array.asSlice &[])"
  let hex := "Bytes.toHex (Array.asSlice &[171u8]) == \"ab\""
  let parse := "Bytes.fromHex (String.asSlice &\"aB\") == Just [171u8]"
  let bad := "Bytes.fromHex (String.asSlice &\"ffG0\") == Nothing"
  [("matchesAtLoop_exact", "rem <= 0 -> True", "rem <= 0 -> False", s!"Bytes.sliceEq {a} {a}"),
   ("matchesAtLoop_exact", "== copy (Slice.get needle j)", "!= copy (Slice.get needle j)", s!"Bytes.sliceEq {a} {a}"),
   ("sliceEq_exact", "Slice.len a == nb", "Slice.len a >= nb", s!"not (Bytes.sliceEq {ab} {a})"),
   ("startsWith_exact", "np > Slice.len hay", "np >= Slice.len hay", s!"Bytes.startsWith {ab} {ab}"),
   ("indexOfLoop_none", "rem <= 0 -> Nothing", "rem <= 1 -> Nothing", s!"Bytes.indexOf {ab} {ab} == Just 0"),
   ("indexOfLoop_first", "0 nLen -> Just pos", "0 nLen -> Just 0",
    s!"Bytes.indexOf {ab} (Array.asSlice &[0u8]) == Just 1"),
   ("indexOf_none", "nLen == 0 -> Just 0", "nLen == 0 -> Nothing", s!"Bytes.indexOf {ab} {empty} == Just 0"),
   ("indexOf_first", "nLen == 0 -> Just 0", "nLen == 0 -> Just hLen", s!"Bytes.indexOf {ab} {empty} == Just 0"),
   ("indexOf_none", "hLen - nLen + 1", "hLen - nLen", s!"Bytes.indexOf {ab} {ab} == Just 0"),
   ("hexDigitByte_exact", "87 + n", "55 + n", hex),
   ("toHexLoop_step", "Byte.lshr b 4", "Byte.lshr b 3", hex),
   ("toHexLoop_step", "Byte.bitAnd b 15u8", "Byte.bitAnd b 7u8", hex),
   ("toHexLoop_step", "acc hi\n          acc = Array.push acc lo",
    "acc lo\n          acc = Array.push acc hi", hex),
   ("toHex_render", "Ok s -> s", "Ok _ -> \"\"", hex),
   ("parseHexNibble_exact", "c <= 70", "c <= 71", bad),
   ("parseHexNibble_exact", "c - 55", "c - 54", parse),
   ("parseHexNibble_exact", "c - 87", "c - 86", parse),
   ("fromHexLoop_done", "rem <= 0 -> Just acc", "rem <= 0 -> Just []", parse),
   ("fromHexLoop_step", "hi < 0 || lo < 0", "hi < 0 && lo < 0", bad),
   ("fromHexLoop_step", "Int.shl hi 4", "Int.shl hi 3", parse),
   ("fromHex_odd", "n % 2 != 0 -> Nothing", "n % 2 != 0 -> Just []", "Bytes.fromHex (String.asSlice &\"a\") == Nothing"),
   ("fromHex_even", "fromHexLoop s 0 n []", "fromHexLoop s 0 0 []", parse),
   ("pushU16LE_layout", "let b0 = Byte.wrappingFromInt v", "let b0 = Byte.wrappingFromInt 0",
    "Bytes.pushU16LE [] (-2) == [254u8, 255u8]"),
   ("readU16BE_push", "Int.bitOr (Int.shl b0 8) b1", "Int.bitOr (Int.shl b0 7) b1",
    s!"Bytes.readU16BE {ab} 0 == Just 65280"),
   ("readU16LE_bounds", "readU16LE sl off =\n  case\n    | not (off >= 0",
    "readU16LE sl off =\n  case\n    | not (off == Slice.len sl - 2 && off >= 0",
    "Bytes.readU16LE (Array.asSlice &[255u8, 0u8, 1u8]) 0 == Just 255"),
   ("pushU32BE_layout", "pushU32BE buf v =\n  let buf = Array.push buf (byteAtU32 v 24)",
    "pushU32BE buf v =\n  let buf = Array.push buf (byteAtU32 v 16)",
    "Bytes.pushU32BE [] 0x01020304u32 == [1u8, 2u8, 3u8, 4u8]"),
   ("readU32LE_push", "UInt32.shl b3 24", "UInt32.shl b3 23",
    "Bytes.readU32LE (Array.asSlice &[0u8, 0u8, 0u8, 128u8]) 0 == Just 0x80000000u32"),
   ("pushU64LE_layout", "in Array.push buf (byteAtU64 v 56)", "in Array.push buf (byteAtU64 v 48)",
    "Bytes.toHex (Array.asSlice &(Bytes.pushU64LE [] 0x8000000000000000u64)) == \"0000000000000080\""),
   ("readU64BE_push", "UInt64.shl b0 56", "UInt64.shl b0 55",
    "Bytes.readU64BE (Array.asSlice &(Bytes.pushU64BE [] UInt64.maxValue)) 0 == Just UInt64.maxValue"),
   ("pushI32BE_layout", "pushU32BE buf (UInt32.fromInt32 v)", "pushU32LE buf (UInt32.fromInt32 v)",
    "Bytes.pushI32BE [] Int32.minValue == [128u8, 0u8, 0u8, 0u8]"),
   ("readI64LE_word", "readI64LE sl off =\n  case readU64LE", "readI64LE sl off =\n  case readU64BE",
    "Bytes.readI64LE (Array.asSlice &(Bytes.pushI64LE [] Int.minValue)) 0 == Just Int.minValue"),
   ("pushF32LE_layout", "pushU32LE buf (Float32.toBits v)", "pushU32BE buf (Float32.toBits v)",
    "Bytes.pushF32LE [] 1.0f32 == [0u8, 0u8, 128u8, 63u8]"),
   ("readF64BE_word", "readF64BE sl off =\n  case readU64BE", "readF64BE sl off =\n  case readU64LE",
    "Bytes.readF64BE (Array.asSlice &(Bytes.pushF64BE [] 1.0)) 0 == Just 1.0"),
   ("readF32BE_short", "Float32.fromBits u\n    | Nothing -> Nothing\n\nreadF64LE",
    "Float32.fromBits u\n    | Nothing -> Just 0.0f32\n\nreadF64LE", s!"Bytes.readF32BE {a} 0 == Nothing")]

private def testClient (c : Corpus) : IO Unit := do
  let src := r#"core module Client exposing (packet, tag, sample, size16)
import Std.Bytes

packet : &Array Byte -> UInt64 -> Maybe UInt64
packet xs v =
  let buf = Bytes.pushU64BE (copy xs) v
  in Bytes.readU64BE (Array.asSlice &buf) (Array.length xs)

tag : &Array Byte -> Int -> Maybe Int
tag xs v = Bytes.readI64LE (Array.asSlice &(Bytes.pushI64LE (copy xs) v)) (Array.length xs)

sample : &Array Byte -> Float32 -> Maybe Float32
sample xs v = Bytes.readF32LE (Array.asSlice &(Bytes.pushF32LE (copy xs) v)) (Array.length xs)

size16 : &Array Byte -> Int -> Maybe Int
size16 xs v = Bytes.readU16BE (Array.asSlice &(Bytes.pushU16BE (copy xs) v)) (Array.length xs)
"#
  let script := r#"proof Client

theorem packet_ok :
  forall (xs : Array Byte) (v : UInt64). packet xs v = Just v
  by grind [packet, Std.Bytes.readU64BE_push]

theorem tag_ok :
  forall (xs : Array Byte) (v : Int). inI64 v -> tag xs v = Just v
  by grind [tag, Std.Bytes.readI64LE_push]

theorem sample_bits :
  forall (xs : Array Byte) (v : Float32). sample xs v = Float32.fromBits (Float32.toBits v)
  by grind [sample, Std.Bytes.readF32LE_push]

theorem size16_low :
  forall (xs : Array Byte) (v : Int). inI64 v -> size16 xs v = Just (Int.bitAnd v 65535)
  by grind [size16, Std.Bytes.readU16BE_push]

theorem same_bytes :
  forall (xs : Array Byte). Std.Bytes.sliceEq xs xs
  by grind [Std.Bytes.sliceEq_exact]

theorem odd_rejected :
  forall (s : String). ~(String.length s % 2 = 0) -> Std.Bytes.fromHex s = (Nothing : Maybe (Array Byte))
  by grind [Std.Bytes.fromHex_odd]
"#
  testImported c src script ["packet_ok", "tag_ok", "sample_bits", "size16_low", "same_bytes", "odd_rejected"]
    ["Std.Bytes.pushU64BE", "Std.Bytes.pushU64LE", "Std.Bytes.pushU32LE", "Std.Bytes.sliceEq", "Std.Bytes.fromHex"]
    ["Loop", "byteAtU", "parseHexNibble", "hexDigitByte"]

-- Cross-check every byte against a simple reference alphabet, including
-- invalid UTF-8. Keep bit patterns and sub-slice offsets independent of the
-- writers under test. Run both optimized and sanitized native executables.
def boundaries : String :=
  let alphabet := "0123456789abcdef".toList.toArray
  let expected := String.ofList <| (List.range 256).flatMap fun n => [alphabet[n/16]!, alphabet[n%16]!]
  String.replace (r#"core module Main exposing (main)
import Std.Bytes

allBytes : Array Byte
allBytes =
  loop i = 0
       buf = []
       decreases 256 - i
  in case
    | i == 256 -> buf
    | otherwise -> recur { i = i + 1, buf = Array.push buf (Byte.wrappingFromInt i) }

main : Bool
main =
  let xs = allBytes
      encoded = Bytes.toHex (Array.asSlice &xs)
      inp = [1u8, 255u8, 0u8, 255u8, 0u8, 255u8, 2u8]
      h = Array.slice &inp 1 6
      n = Array.slice &inp 3 6
      prefix = [9u8]
      signed = Bytes.pushI32BE (Bytes.pushI64LE prefix Int.minValue) Int32.minValue
      word = Bytes.pushU64BE [0u8] UInt64.maxValue
      trunc = Bytes.pushU16LE [] (-2)
      zeros = Bytes.pushF32LE (Bytes.pushF64BE [] (-0.0)) (-0.0f32)
      inf = Bytes.pushU64LE [] 0x7ff0000000000000u64
      nan = Bytes.pushU32BE [] 0x7fc00001u32
      tiny = Bytes.pushU32LE [] 1u32
  in encoded == "EXPECTED" && Bytes.fromHex (String.asSlice &encoded) == Just xs
    && Bytes.fromHex (String.asSlice &"fFaB00") == Just [255u8, 171u8, 0u8]
    && Bytes.fromHex (String.asSlice &"ffé") == Nothing
    && Bytes.fromHex (String.asSlice &"0x00") == Nothing
    && Bytes.fromHex (String.asSlice &"a ") == Nothing
    && Bytes.fromHex (String.asSlice &"") == Just []
    && Bytes.indexOf h n == Just 0 && Bytes.startsWith h n && not (Bytes.sliceEq h n)
    && Bytes.indexOf h (Array.slice &inp 1 1) == Just 0 && Bytes.indexOf n h == Nothing
    && Bytes.readI64LE (Array.asSlice &signed) 1 == Just Int.minValue
    && Bytes.readI32BE (Array.asSlice &signed) 9 == Just Int32.minValue
    && Bytes.readU64BE (Array.asSlice &word) 1 == Just UInt64.maxValue
    && Bytes.readU64BE (Array.asSlice &word) Int.minValue == Nothing
    && Bytes.readU64BE (Array.asSlice &word) Int.maxValue == Nothing
    && Bytes.readU16LE (Array.asSlice &trunc) 0 == Just 65534
    && Bytes.toHex (Array.asSlice &zeros) == "000000000000000000000000"
    && Bytes.readF64LE (Array.asSlice &inf) 0 == Nothing
    && Bytes.readF32BE (Array.asSlice &nan) 0 == Nothing
    && Bytes.readF32LE (Array.asSlice &tiny) 0 == Float32.fromBits 1u32
    && Bytes.readF64LE (Array.asSlice &tiny) 0 == Nothing
"#) "EXPECTED" expected

def run : IO Unit := do
  testBits
  let c <- loadCorpus "Bytes"
  for name in required do discard <| c.requireLaw name
  testContracts c
  testMutants c ((<- swappedEndian c) :: mutations)
  testClient c
  rediscover c
  testStrictBatch c

end Xylem.Tests.BytesProofs
