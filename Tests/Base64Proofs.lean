import Tests.ProofBenchmark

namespace Xylem.Tests.Base64Proofs
open Xylem.Core Xylem.Tests.ProofBenchmark

private def mutations : List (String × String × String × String) :=
  [("encChar_exact", "45u8  -- '-'", "43u8  -- '-'", "Base64.encodeUrl &[248u8] == \"-A\""),
   ("decChar_exact", "b == 95", "b == 47", "Base64.decodeUrl &\"_w\" == Ok [255u8]"),
   ("byteOfInt_ok", "Just b -> b", "Just _ -> 0u8", "Base64.encode &[0u8] == \"AA==\""),
   ("encodeLoop_one", "(Array.push acc 61u8) 61u8", "(Array.push acc 61u8) 65u8", "Base64.encode &[102u8] == \"Zg==\""),
   ("encodeLoop_two", "* 4\n              acc", "* 2\n              acc", "Base64.encodeUrl &[102u8,111u8] == \"Zm8\""),
   ("encodeLoop_step", "c3 = b2 % 64", "c3 = b2 % 32", "Base64.encode &[102u8,111u8,111u8] == \"Zm9v\""),
   ("encodeUrl_render", "bs) True False []", "bs) True True []", "Base64.encodeUrl &[0u8] == \"AA\""),
   ("decodeLoop_2chars", "| (v1 % 16) != 0 -> Err NonCanonicalBits\n            | otherwise",
    "| (v1 % 8) != 0 -> Err NonCanonicalBits\n            | otherwise", "Base64.decodeUrl &\"Zo\" == Err Base64.NonCanonicalBits"),
   ("decodeLoop_3chars", "| (v2 % 4) != 0 -> Err NonCanonicalBits\n            | otherwise",
    "| (v2 % 2) != 0 -> Err NonCanonicalBits\n            | otherwise", "Base64.decodeUrl &\"Zm-\" == Err Base64.NonCanonicalBits"),
   ("decodeLoop_padTwo", "| (v1 % 16) != 0 -> Err NonCanonicalBits\n                | otherwise",
    "| (v1 % 1) != 0 -> Err NonCanonicalBits\n                | otherwise", "Base64.decode &\"Zh==\" == Err Base64.NonCanonicalBits"),
   ("decodeLoop_brokenPad", "| b2 == 61 -> Err InvalidPadding", "| b2 == 61 -> Err InvalidLength",
    "Base64.decode &\"Zg=a\" == Err Base64.InvalidPadding"),
   ("decodeLoop_padOne", "not isLast -> Err InvalidPadding\n                | v2", "False -> Err InvalidPadding\n                | v2",
    "Base64.decode &\"Zm8=Zm9v\" == Err Base64.InvalidPadding"),
   ("decodeLoop_step", "(v2 % 4) * 64 + v3", "(v2 % 4) * 32 + v3", "Base64.decode &\"Zm9v\" == Ok [102u8,111u8,111u8]"),
   ("decode_length", "n % 4 != 0 -> Err InvalidLength", "n % 4 != 0 -> Err InvalidPadding",
    "Base64.decode &\"Zg\" == Err Base64.InvalidLength"),
   ("decodeUrl_start", "sv 0 n n True []", "sv 0 n n False []", "Base64.decodeUrl &\"-A\" == Ok [248u8]")]

-- 0..255 in order, not just valid UTF-8. Include a partial final group and
-- independently check the order of all 64 digits, not just read-after-write.
def boundaries : String :=
  let data := String.intercalate "," ((List.range 256).map fun n => s!"{n}u8")
  let alphabet := "ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789"
  let raw := String.intercalate "," ((List.range 16).flatMap fun n =>
    let k := 4 * n
    [s!"{4*k+(k+1)/16}u8",s!"{16*((k+1)%16)+(k+2)/4}u8",s!"{64*((k+2)%4)+k+3}u8"])
  ((r#"core module Main exposing (main)
import Std.Base64

main : Bool
main =
  let all = [DATA]
      digits = [RAW]
      a = Base64.encode &all
      b = Base64.encodeUrl &all
  in Base64.encode &digits == "ALPH+/" && Base64.encodeUrl &digits == "ALPH-_"
    && String.length &a == 344 && String.length &b == 342
    && Base64.decode &a == Ok (copy &all) && Base64.decodeUrl &b == Ok all
    && Base64.decode &"AAAAAA$A" == Err (Base64.InvalidChar 6)
    && Base64.decode &"AAé" == Err (Base64.InvalidChar 2)
    && Base64.decode &"Zg==AAAA" == Err Base64.InvalidPadding
    && Base64.decode &"Zm9=" == Err Base64.NonCanonicalBits
    && Base64.decodeUrl &"Zg=" == Err (Base64.InvalidChar 2)
    && Base64.decodeUrl &"Zh" == Err Base64.NonCanonicalBits
    && Base64.decodeUrl &"_w==" == Ok [255u8] && Base64.decodeUrl &"_w" == Ok [255u8]
    && Base64.decodeUrl &"/w" == Err (Base64.InvalidChar 0)
    && Base64.decode &"_w==" == Err (Base64.InvalidChar 0)
    && Base64.decode &"" == Ok [] && Base64.decodeUrl &"A" == Err Base64.InvalidLength
"#.replace "DATA" data).replace "RAW" raw).replace "ALPH" alphabet

def run : IO Unit := do
  let c <- loadCorpus "Base64"
  for name in ["decChar_range", "encodeLoop_done", "encode_render", "decodeLoop_done", "decodeLoop_short",
      "decodeLoop_first", "decodeLoop_second", "decode_start", "decodeUrl_length"] do discard <| c.requireLaw name
  testMutants c mutations ["decChar_range"]
  rediscover c
  testStrictBatch c

end Xylem.Tests.Base64Proofs
