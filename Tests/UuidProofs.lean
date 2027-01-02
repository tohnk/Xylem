import Tests.ProofBenchmark

namespace Xylem.Tests.UuidProofs
open Xylem.Tests.ProofBenchmark

private def mutations : List (String × String × String × String) :=
  let zero := "[" ++ String.intercalate "," (List.replicate 16 "0u8") ++ "]"
  let nil := "\"00000000-0000-0000-0000-000000000000\""
  let v4 := "Uuid.fromRandomBytes &" ++ zero ++ " == Ok \"00000000-0000-4000-8000-000000000000\""
  let format := "Uuid.formatBytes &" ++ zero ++ " == Ok " ++ nil
  [("parseHexNib_exact", "b <= 70", "b <= 69", "Uuid.isValid &\"FFFFFFFF-FFFF-FFFF-FFFF-FFFFFFFFFFFF\""),
   ("hexNib_exact", "48 + n", "49 + n", format),
   ("formatLoop_step", "i == 10", "i == 11", format),
   ("formatBytes_length", "InvalidByteLength n)\n    | otherwise ->\n      let out",
    "InvalidByteLength 16)\n    | otherwise ->\n      let out", "Uuid.formatBytes &[0u8] == Err (Uuid.InvalidByteLength 1)"),
   ("fromRandomBytes_v4", "0x40u8", "0x50u8", v4),
   ("fromRandomBytes_v4", "0x80u8", "0xC0u8", v4),
   ("fromRandomBytes_v4", "0x3Fu8", "0x1Fu8", "Uuid.test_uuid_v4 ()"),
   ("parseLoop_separator", "pos == 23", "pos == 24", "Uuid.isValid &" ++ nil),
   ("parseLoop_pair", "hi * 16 + lo", "lo * 16 + hi", "Uuid.test_uuid_v4 ()"),
   ("toBytes_parse", "sv 0 36 []", "sv 0 34 []", "Uuid.toBytes &" ++ nil ++ " == Ok " ++ zero),
   ("isValid_accept", "Ok _ -> True", "Ok _ -> False", "Uuid.isValid &" ++ nil),
   ("isValid_reject", "Err _ -> False\n\ntest_uuid", "Err _ -> True\n\ntest_uuid", "not (Uuid.isValid &\"\")")]

def boundaries : String := r#"core module Main exposing (main)
import Std.Uuid

main : Bool
main =
  let ones = Array.replicate 16 255u8
      zeros = Array.replicate 16 0u8
  in Uuid.test_uuid_v4 ()
    && Uuid.formatBytes &ones == Ok "ffffffff-ffff-ffff-ffff-ffffffffffff"
    && Uuid.fromRandomBytes &ones == Ok "ffffffff-ffff-4fff-bfff-ffffffffffff"
    && Uuid.fromRandomBytes &zeros == Ok "00000000-0000-4000-8000-000000000000"
    && Uuid.toBytes &"00000000-0000-0000-0000-000000000000" == Ok zeros
    && Uuid.toBytes &"fFfFffff-ffff-FFff-ffff-fFfFfFfFfFfF" == Ok ones
    && Uuid.formatBytes &[1u8] == Err (Uuid.InvalidByteLength 1)
    && Uuid.fromRandomBytes &(Array.replicate 17 0u8) == Err (Uuid.InvalidByteLength 17)
    && Uuid.toBytes &"00000000-0000-0000-0000-0000000000é" == Err Uuid.InvalidUuidFormat
    && not (Uuid.isValid &"00000000-0000-000-00000-000000000000")
    && not (Uuid.isValid &"00000000-0000-0000-0000-000000000000 ")
"#

def run : IO Unit := do
  let c <- loadCorpus "Uuid"
  for name in ["byteOfInt_ok", "formatLoop_done", "formatBytes_render", "fromRandomBytes_length",
      "parseLoop_done", "parseLoop_short", "toBytes_length"] do discard <| c.requireLaw name
  testMutants c mutations ["parseHexNib_range"]
  rediscover c
  testStrictBatch c

end Xylem.Tests.UuidProofs
