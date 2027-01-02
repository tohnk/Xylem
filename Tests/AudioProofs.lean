import Tests.ProofBenchmark
import Xylem.Core.Coverage

namespace Xylem.Tests.AudioProofs
open Xylem.Core Xylem.Tests.ProofBenchmark

-- Independent RIFF fixtures. Intentionally exercise the 16-bit endpoints,
-- channel interleaving, and chunk layouts that our encoder never emits.
private def bytes (xs : List Nat) := "[" ++ String.intercalate "," (xs.map fun n => s!"{n}u8") ++ "]"
private def le (n : Nat) := [n%256,n/256%256,n/65536%256,n/16777216%256]
private def wav (chunks : List Nat) := [82,73,70,70] ++ le (4 + chunks.length) ++ [87,65,86,69] ++ chunks
private def fmt (ch sr : Nat) := [102,109,116,32,16,0,0,0,1,0,ch,0] ++ le sr ++ le (sr*ch*2) ++ [ch*2,0,16,0]
private def dataChunk (xs : List Nat) := [100,97,116,97] ++ le xs.length ++ xs
private def junk := [74,85,78,75,1,0,0,0,91,255]
private def stereo := fmt 2 384000
private def pcm := dataChunk [0,128, 255,127, 0,0, 255,255]
private def decoded (body : List Nat) (result : String) := "Audio.decodeWav &" ++ bytes (wav body) ++ " == " ++ result
private def truncated (body : List Nat) := decoded body "Err Audio.TruncatedWav"
private def unsupported (body : List Nat) := decoded body "Err Audio.UnsupportedWavFormat"
private def exact (body : List Nat) := decoded body
  "Ok (Audio.Wave { sampleRate = 384000, channels = 2, samples = [-1.0f32,1.0f32,0.0f32,(-1.0f32 / 32767.0f32)] })"
private def valid := exact (stereo ++ pcm)
private def halfFrame := truncated (stereo ++ dataChunk [0,0])
private def pastEnd := truncated (stereo ++ [100,97,116,97,255,255,255,255])
private def smallFmt := decoded ([102,109,116,32,0,0,0,0] ++ stereo ++ pcm) "Err Audio.InvalidWavHeader"
private def invalid := "Audio.decodeWav &(Array.replicate 44 0u8) == Err Audio.InvalidWavHeader"

private def encode (ch sr : String) (samples : String) :=
  "Audio.encodeWav &(Audio.Wave { channels = " ++ ch ++ ", sampleRate = " ++ sr ++ ", samples = [" ++ samples ++ "] }) == "
private def encoded :=
  encode "2" "44100" "-2.0f32,-1.0f32,-0.5f32,0.0f32,0.5f32,1.0f32,2.0f32,0.25f32" ++
    "Ok " ++ bytes (wav (fmt 2 44100 ++ dataChunk [1,128,1,128,0,192,0,0,0,64,255,127,255,127,0,32]))
private def rejected (ch sr samples : String) := encode ch sr samples ++ "Err Audio.InvalidWaveParams"
private def partialStereo := rejected "2" "1" "0.0f32"

-- Count overflow precedes the sample cap, phase overflow precedes the
-- sine, and both gain and addition overflow precede the mixer's clamp.
def overflows : List (String × String) :=
  let source := fun (expr : String) =>
    "core module Main exposing (main)\nimport Std.Audio\n\nmain : Int\nmain = " ++ expr ++ "\n"
  let synth := fun name args => source s!"let w = Audio.{name} {args} 0.5f32 in Array.length &w.samples"
  let cases := ["synthSine", "synthSquare", "synthBeepEnvelope"].flatMap fun name =>
    [(name ++ "_duration", synth name "2 1.0f32 3.0e38f32"), (name ++ "_phase", synth name "1 3.0e38f32 2.0f32")]
  cases ++ [
    ("mixInto_gain", source "Array.length &(Audio.mixInto [0.0f32] &[2.0f32] 0 3.0e38f32)"),
    ("mixInto_sum", source "Array.length &(Audio.mixInto [3.0e38f32] &[3.0e38f32] 0 1.0f32)")]

private def mixer := r#"core module Client exposing (single, overlap, clipped, disjoint, repeat)
import Std.Audio

single : Array Float32
single = Audio.mixInto [0.5f32] &[0.25f32] 0 2.0f32

overlap : Array Float32
overlap = Audio.mixInto [0.25f32, 0.5f32] &[0.25f32, -0.5f32] 0 2.0f32

clipped : Array Float32
clipped = Audio.mixInto [0.5f32] &[2.0f32, 0.01f32] (-1) 3.0e38f32

disjoint : Array Float32 -> &Array Float32 -> Float32 -> Array Float32
disjoint dst src gain = let n = Array.length &dst in Audio.mixInto dst src n gain

repeat : Int -> Int -> Array Float32
repeat n p = case | n < 0 -> [] | otherwise -> Audio.mixInto (Array.replicate n 0.5f32) &(Array.replicate n 0.25f32) p 2.0f32
"#

private def badMixes := [
  -- Move the huge product from the unused prefix into the overlap.
  mixer.replace "(-1) 3.0e38f32" "0 3.0e38f32",
  -- The first pair is fine; the second overflows. Never sample just k=0.
  mixer.replace "-0.5f32] 0 2.0f32" "3.0e38f32] 0 2.0f32",
  mixer.replace "[0.5f32] &[0.25f32] 0 2.0f32" "[3.0e38f32] &[3.0e38f32] 0 1.0f32",
  mixer.replace "replicate n 0.25f32" "replicate n 3.0e38f32"]

private def sampleCounts := ["synthSine", "synthSquare", "synthBeepEnvelope"].flatMap fun name =>
  let count := fun args => "Array.length &(Audio." ++ name ++ " " ++ args ++ " 0.5f32).samples == "
  [count "0 1.0f32 3.0e38f32" ++ "0", count "4 1.0f32 (-1.0f32)" ++ "0",
   count "4 1.0f32 1.1f32" ++ "4", count "1 1.0f32 3.0e38f32" ++ "0"]

private def placements := [
  "Audio.mixInto [0.5f32] &[0.5f32,0.25f32] Int.maxValue 1.0f32 == [0.5f32]",
  "Audio.mixInto [0.5f32] &[0.5f32,0.25f32] Int.minValue 1.0f32 == [0.5f32]",
  "Audio.mixInto [0.5f32] &[2.0f32,2.0f32] (-2) 3.0e38f32 == [0.5f32]",
  "Audio.mixInto [0.5f32] &[2.0f32] 1 3.0e38f32 == [0.5f32]",
  "Audio.mixInto [0.5f32] &[] 0 1.0f32 == [0.5f32]",
  "Audio.mixInto [] &[0.5f32,0.25f32] (-1) 1.0f32 == []",
  "Audio.mixInto [0.5f32,0.25f32,0.5f32] &[1.0f32,0.5f32,-4.0f32] (-1) 0.5f32 == [0.75f32,-1.0f32,0.5f32]",
  "Audio.mixInto [0.5f32,0.25f32,0.5f32] &[1.0f32,0.5f32,-4.0f32] 1 1.0f32 == [0.5f32,1.0f32,1.0f32]"]

def boundaries : String :=
  let checks := placements ++ sampleCounts ++ [encoded, partialStereo, rejected "1" "0" "", rejected "1" "384001" "", rejected "0" "1" "",
    rejected "3" "1" "", encode "1" "1" "" ++ "Ok " ++ bytes (wav (fmt 1 1 ++ dataChunk [])),
    encode "2" "384000" "3.4028235e38f32,-3.4028235e38f32" ++ "Ok " ++ bytes (wav (stereo ++ dataChunk [255,127,1,128])),
    valid, halfFrame, pastEnd, smallFmt, invalid, exact (pcm ++ junk ++ stereo),
    exact (fmt 1 8000 ++ dataChunk [] ++ stereo ++ pcm), exact (stereo ++ pcm ++ junk.dropLast),
    truncated (stereo ++ junk), truncated (pcm ++ junk ++ junk), truncated (stereo ++ dataChunk [0]),
    unsupported (fmt 0 8000 ++ pcm), unsupported (fmt 3 8000 ++ pcm), unsupported (fmt 1 0 ++ pcm),
    unsupported (fmt 1 384001 ++ pcm), unsupported (stereo.set 22 8 ++ pcm),
    unsupported (stereo.set 8 3 ++ pcm), "Audio.decodeWav &[82u8] == Err Audio.TruncatedWav",
    decoded (fmt 1 1 ++ dataChunk []) "Ok (Audio.Wave { sampleRate = 1, channels = 1, samples = [] })"]
  "core module Main exposing (main)\nimport Std.Audio\n\nmain : Bool\nmain =\n  " ++
    String.intercalate "\n    && " checks ++ "\n"

private def client := r#"core module Client exposing (decode, encode, mix)
import Std.Audio

decode : &Array Byte -> Result Audio.AudioErr Audio.Wave
decode bs = Audio.decodeWav bs

encode : &Audio.Wave -> Result Audio.AudioErr (Array Byte)
encode w = Audio.encodeWav w

mix : Array Float32
mix = Audio.mixInto [0.5f32] &[0.5f32] 0 1.0f32
"#

-- Only the public success theorem can justify these multiplications. The
-- generated negative case isn't safe even with that bound.
private def rates := r#"core module Client exposing (byteRate)
import Std.Audio

byteRate : &Array Byte -> Int
byteRate bs =
  case Audio.decodeWav bs
    | Ok w -> w.sampleRate * w.channels * 2
    | Err _ -> 0
"#

private def header := r#"core module Client exposing (header)
import Std.Audio

header : &Audio.Wave -> Byte
header w =
  case Audio.encodeWav w
    | Ok bs -> copy (Array.get &bs 43)
    | Err _ -> 0u8
"#

private def mutations : List (String × String × String × String) :=
  [("mixLoop_get", "(cur + add) (-1.0f32) 1.0f32", "(cur + add) (-1.0f32) 0.5f32",
    "Audio.mixInto [0.5f32] &[0.5f32] 0 1.0f32 == [1.0f32]"),
   ("readLe32U_exact", "byteAt bs (off + 3) * 16777216", "byteAt bs (off + 3) * 0", truncated (stereo ++ [100,97,116,97,0,0,0,1])),
   ("readLe16U_exact", "byteAt bs off + byteAt bs (off + 1) * 256", "byteAt bs (off + 1) + byteAt bs off * 256", valid),
   ("readLe16S_exact", "u - 65536", "u - 65535", valid),
   ("nextChunk_padding", "endPos + size % 2", "endPos", exact (junk ++ stereo ++ pcm)),
   ("decodePcm16Loop_get", "pcm / 32767.0f32", "pcm / 32768.0f32", valid),
   ("finishWav_unsupported", "sr > 384000", "sr > 384001", unsupported (fmt 1 384001 ++ pcm)),
   ("finishWav_partial_frame", "dataSize % (ch * 2)", "dataSize % 2", halfFrame),
   ("scanWav_short_fmt", "cSize < 16 -> Err InvalidWavHeader", "cSize < 16 -> Err TruncatedWav", smallFmt),
   ("scanWav_fmt", "readLe16U bs (payloadOff + 14)", "readLe16U bs (payloadOff + 12)", valid),
   ("scanWav_data", "fourccEq bs pos 100 97 116 97", "fourccEq bs pos 100 97 116 98", valid),
   ("decodeWav_bad_header", "bs 8 87 65 86 69", "bs 8 87 65 86 70", valid),
   ("decodeWav_riff", "bs 12 64 False", "bs 12 1 False", valid),
   ("pushLe16_exact", "in Array.push buf (Byte.wrappingFromInt ((v / 256) % 256))",
    "in Array.push buf (Byte.wrappingFromInt ((v / 512) % 256))", encoded),
   ("pushLe32_exact", "v / 65536", "v / 65535", encode "1" "65535" "" ++ "Ok " ++ bytes (wav (fmt 1 65535 ++ dataChunk []))),
   ("pcm16_exact", "s * 32767.0f32", "s * 32766.0f32", encoded),
   ("encodePcm16Loop_low", "pushLe16 out pcm", "pushLe16 out (pcm % 128)", encoded),
   ("encodeWav_reject", "nSamples % w.channels", "nSamples % 1", partialStereo),
   ("pushFourCC_order", "out a) b) c) d", "out a) c) b) d", encoded),
   ("wavHeader_layout", "byteRate = sr * ch * 2", "byteRate = sr * 2", encoded),
   ("wavHeader_layout", "out 100u8 97u8 116u8 97u8", "out 100u8 97u8 116u8 98u8", encoded)]

def run : IO Unit := do
  let c <- loadCorpus "Audio" (<- dependencies ["Math"]) (some client)
  -- The mixer is conditional, not unproven. Test the overlap domain at
  -- callers and ensure a bad condition doesn't disappear in the library.
  let [row] <- IO.ofExcept (verificationCoverage (c.deps.sources ++ [(c.xy, c.source)])
      (c.deps.proofs ++ [(c.xy, c.hol, c.script)]) false [c.xy])
    | throw <| IO.userError "missing Audio coverage"
  let failed := row.unresolved.filter fun (n, _) => n.startsWith "mixLoop_" || n.startsWith "mixInto_"
  unless failed.isEmpty do
    throw <| IO.userError s!"unexpected mixer obligations: {repr failed}"
  for (name, b) in row.unresolved do
    if (name.startsWith "synth" || name.startsWith "sampleCount_") && !(b matches .check _ _ _ "float_finite") then
      throw <| IO.userError s!"unproved sample count or index: {name}"
  discard <| strict c.xy c.hol c.source c.script c.deps (some mixer)
  for bad in badMixes do
    let sources := c.deps.sources ++ [(c.xy, c.source), ("Client.xy", bad)]
    let proofs := c.deps.proofs ++ [(c.xy, c.hol, c.script)]
    discard <| IO.ofExcept (verifyProjectModules sources proofs false ["Client.xy"])
    match verifyProjectModules sources proofs true ["Client.xy"] with
    | .error e => unless e.contains "precondition_Std.Audio.mixInto" do throw <| IO.userError e
    | .ok _ => throw <| IO.userError "unsafe mixer call verified"
  for (good, bad, law, failure) in [
      (rates, rates.replace "w.channels * 2" "Int.maxValue", "decodeWav_format", "byteRate_int_overflow"),
      (header, header.replace "bs 43" "bs 44", "encodeWav_length", "header_index_bounds")] do
    discard <| strict c.xy c.hol c.source c.script c.deps (some good)
    let stripped <- c.withoutLaws [law]
    for (src, script) in [(bad, c.script), (good, stripped)] do
      match verifyProjectModules (c.deps.sources ++ [(c.xy, c.source), ("Client.xy", src)])
          (c.deps.proofs ++ [(c.xy, c.hol, script)]) true ["Client.xy"] with
      | .error e => unless e.contains failure do throw <| IO.userError e
      | .ok _ => throw <| IO.userError s!"client accepted without sufficient {law}"
  testMutants c mutations ["byteAt_range", "readLe32U_range", "readLe16U_range", "readLe16S_range", "nextChunk_range"]
  rediscover c

end Xylem.Tests.AudioProofs
