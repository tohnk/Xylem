import Tests.ProofBenchmark

namespace Xylem.Tests.ImageProofs
open Xylem.Core Xylem.Tests.ProofBenchmark

private def bytes (xs : List Nat) := "[" ++ String.intercalate "," (xs.map fun n => s!"{n}u8") ++ "]"

private def qoi (w : Nat) (body : List Nat) :=
  bytes ([113,111,105,102, 0,0,0,w, 0,0,0,1, 4,0] ++ body ++ [0,0,0,0,0,0,0,1])

-- One pixel wide, two rows, 4 bytes per row including padding. A real
-- signed DIB height, not an encoder/decoder round-trip on the same header.
private def bmp (top : Bool) (depth : Nat) (body : List Nat) :=
  bytes ([66,77,62,0,0,0,0,0,0,0,54,0,0,0,40,0,0,0,1,0,0,0] ++
    (if top then [254,255,255,255] else [2,0,0,0]) ++ [1,0,depth,0,0,0,0,0,8,0,0,0] ++
    [19,11,0,0,19,11,0,0,0,0,0,0,0,0,0,0] ++ body)

private def black := "Image.new 2 1 0u8 0u8 0u8 255u8"
private def runIndex := "Image.decodeQoi &" ++ qoi 2 [192,53] ++ " == Ok (" ++ black ++ ")"
private def qColor (body rgba : List Nat) := "Image.decodeQoi &" ++ qoi 1 body ++
  " == Ok (Image.Image { width = 1, height = 1, pixels = " ++ bytes rgba ++ " })"
private def bgr := "Image.decodeBmp &" ++ bmp true 24 [3,2,1,55,7,6,5,77] ++
  " == Ok (Image.Image { width = 1, height = 2, pixels = [1u8,2u8,3u8,255u8,5u8,6u8,7u8,255u8] })"
private def pic := "Image.new 2 1 1u8 2u8 3u8 4u8"
private def checkPixel (img : String) := "Image.getPixel &(" ++ img ++ ") 0 0 == (1u8,2u8,3u8,4u8)"
private def sample := "Image.test_image_qoi_and_bmp_roundtrip ()"

private def mutations : List (String × String × String × String) :=
  [("fillInitLoop_step", "let acc = Array.push acc r", "let acc = Array.push acc g", checkPixel pic),
   ("new_empty", "w > 8192 || h > 8192 -> Image", "w > 8193 || h > 8192 -> Image",
      "(Image.new 8193 1 1u8 2u8 3u8 4u8).width == 0"),
   ("getPixel_rgba", "copy (Array.get &img.pixels (off + 2))", "copy (Array.get &img.pixels (off + 1))", checkPixel pic),
   ("setPixel_rgba", "(off + 2) b\n          pixels = Array.set pixels (off + 3) a",
     "(off + 2) a\n          pixels = Array.set pixels (off + 3) b",
      checkPixel ("Image.setPixel (" ++ black ++ ") 0 0 1u8 2u8 3u8 4u8")),
   ("fillRectRow_step", "setPixel img x y r g b a", "setPixel img x y g r b a",
      checkPixel ("Image.fillRect (" ++ black ++ ") 0 0 2 1 1u8 2u8 3u8 4u8")),
   ("clipEnd_exact", "stop >= upper -> upper", "stop >= upper -> 0",
      checkPixel ("Image.fillRect (" ++ black ++ ") 0 0 2 1 1u8 2u8 3u8 4u8")),
   ("toRgbaU32Loop_get", "(byteAt px (off + 3))) 24", "(byteAt px (off + 3))) 23",
      "Image.toRgbaU32 &(" ++ pic ++ ") == [0x04030201u32,0x04030201u32]"),
   ("readBe32_exact", "b2 * 256 + b3", "b3 * 256 + b2", sample),
   ("readLe32U_exact", "b0 + b1 * 256", "b1 + b0 * 256", sample),
   ("bmpHeight_exact", "raw < 0 -> -raw", "raw < 0 -> raw", bgr),
   ("bmpEncodeRow_step", "out b) g) r) a", "out r) g) b) a", sample),
   ("bmpDecodeRow_bgra", "bpp == 32 -> copy (Array.get bs (off + 3))", "bpp == 32 -> 255u8", sample),
   ("bmpDecodeRow_bgr", "otherwise -> 255u8\n          next", "otherwise -> 0u8\n          next", bgr),
   ("bmpDecodeRows_step", "topDown -> dataOff\n", "topDown -> dataOff + rest\n", bgr),
   ("qoiHash_exact", "Byte.toInt a * 11", "Byte.toInt a * 13", runIndex),
   ("qoiDecode_run", "tbl = Array.set tbl (qoiHash pr pg pb pa) (pr, pg, pb, pa)", "tbl = tbl", runIndex),
   ("qoiDecode_repeat", "pa (run - 1) tbl out", "pa 0 tbl out", "Image.decodeQoi &" ++ qoi 3 [194] ++ " == Ok (Image.new 3 1 0u8 0u8 0u8 255u8)"),
   ("qoiDecode_diff", "(b1 % 4) - 2", "(b1 % 4) - 1", qColor [64] [254,254,254,255]),
   ("qoiDecode_luma", "(b2 % 16) - 8", "(b2 % 16) - 7", qColor [159,135] [255,255,254,255]),
   ("qoiDecode_rgb_short", "pos + 3 >= dataEnd -> Err TruncatedData", "pos + 3 >= dataEnd -> Err InvalidPixels",
      "Image.decodeQoi &" ++ qoi 1 [254,1,2] ++ " == Err Image.TruncatedData"),
   ("qoiEncode_run", "0xC0 + 61", "0xC0 + 60", "Image.encodeQoi &(Image.new 62 1 0u8 0u8 0u8 255u8) == Ok " ++ qoi 62 [253])]

def boundaries : String :=
  let pixels := bytes [1,2,3,4,5,6,7,8]
  let two := "Image.Image { width = 1, height = 2, pixels = " ++ pixels ++ " }"
  let encoded := bmp false 32 [7,6,5,8,3,2,1,4]
  let cases := [sample, runIndex, bgr,
    "Image.encodeBmp &two == Ok " ++ encoded, "Image.decodeBmp &" ++ encoded ++ " == Ok (copy two)",
    "Image.decodeBmp &" ++ bmp false 24 [3,2,1,255,7,6,5] ++ " == Err Image.TruncatedData",
    "Image.decodeBmp &" ++ bmp false 16 [] ++ " == Err Image.UnsupportedFormat",
    "Image.decodeBmp &[66u8,77u8] == Err Image.TruncatedData",
    "Image.encodeQoi &(Image.new 63 1 0u8 0u8 0u8 255u8) == Ok " ++ qoi 63 [253,192],
    qColor [64] [254,254,254,255], qColor [159,135] [255,255,254,255],
    qColor [254,3,2,1] [3,2,1,255], qColor [255,1,2,3,4] [1,2,3,4],
    "Image.getPixel &huge 1 0 == (5u8,6u8,7u8,8u8)", "Image.getPixel &huge 0 2 == (0u8,0u8,0u8,0u8)",
    "Image.getPixel &huge (Int.maxValue - 1) 0 == (0u8,0u8,0u8,0u8)",
    "Image.toRgbaU32 &huge == []", "Image.encodeQoi &huge == Err Image.InvalidDimensions",
    "Image.encodeBmp &partialImg == Err Image.InvalidPixels", "Image.toRgbaU32 &partialImg == []",
    "Image.toRgbaU32 &two == [0x04030201u32,0x08070605u32]",
    "Image.getPixel &cut 0 0 == (0u8,0u8,0u8,0u8)", "Image.getPixel &cut 1 0 == (1u8,2u8,3u8,4u8)",
    "Image.fillRect (copy huge) Int.maxValue 0 Int.maxValue Int.maxValue 0u8 0u8 0u8 0u8 == copy huge",
    "Image.fillRect (copy huge) Int.minValue 0 Int.maxValue Int.maxValue 0u8 0u8 0u8 0u8 == copy huge",
    "Image.setPixel (copy huge) 0 2 0u8 0u8 0u8 0u8 == copy huge",
    "painted.pixels == [9u8,8u8,7u8,6u8,9u8,8u8,7u8,6u8,42u8]"] ++
      ([[], [254,0,0], [255,0,0,0], [128]].map fun op => "Image.decodeQoi &" ++ qoi 1 op ++ " == Err Image.TruncatedData")
  "core module Main exposing (main)\nimport Std.Image\n\nmain : Bool\nmain =\n  let two = " ++ two ++
    "\n      huge = Image.Image { width = Int.maxValue, height = Int.maxValue, pixels = " ++ pixels ++ " }" ++
    "\n      partialImg = Image.Image { width = 1, height = 4, pixels = [1u8,2u8,3u8,4u8,5u8,6u8,7u8,8u8,42u8] }" ++
    "\n      painted = Image.fillRect (copy partialImg) (-2) 0 Int.maxValue Int.maxValue 9u8 8u8 7u8 6u8" ++
    "\n      cut = Image.fillRect (Image.new 2 1 0u8 0u8 0u8 0u8) 1 0 Int.maxValue 1 1u8 2u8 3u8 4u8" ++
    "\n  in " ++ String.intercalate "\n    && " cases ++ "\n"

private def testGuard : IO Unit := do
  let x := HolTerm.var "x" .int
  let d := HolTerm.var "d" .int
  let n := HolTerm.var "n" .int
  let pos := HolTerm.le (.intLit 1) d
  let test := HolTerm.le x (.ediv n d)
  let ok := fun hs => (Thm.arithDecide hs (.le (.mul x d) n)).toOption.isSome
  unless ok [pos, test] && !ok [test] && !ok [pos, .le x (.ediv n x)] &&
      !ok [pos, .le x (.ediv d d)] do throw <| IO.userError "product guard lost dividend, divisor or sign"

-- Array.length only appears in the imported law's guard, not in the
-- client's statement. A three-byte buffer is not a complete pixel.
private def testClient (c : Corpus) : IO Unit := do
  let client := r#"core module Client exposing (cell)
import Std.Image

cell : Byte -> Byte -> Byte -> Byte -> (Byte, Byte, Byte, Byte)
cell r g b a =
  let picture = Image.Image { width = 1, height = 1, pixels = [0u8,0u8,0u8,0u8] }
      written = Image.setPixel picture 0 0 r g b a
  in Image.getPixel &written 0 0
"#
  let proof := r#"proof Client

theorem stored :
  forall (r : Byte) (g : Byte) (b : Byte) (a : Byte). cell r g b a = (r, g, b, a)
  by grind [cell, Std.Image.read_written]
"#
  testImported c client proof ["stored"] ["Std.Image.getPixel", "Std.Image.setPixel"] ["Std.Image.pixelOffset"]
  let short := client.replace "[0u8,0u8,0u8,0u8]" "[0u8,0u8,0u8]"
  match checkProject [(c.xy, c.source), ("Client.xy", short)]
      [(c.xy, c.hol, c.script), ("Client.xy", "Client.hol", proof)] true ["Client.xy"] with
  | .error e => unless e.contains "theorem `stored`:" do throw <| IO.userError e
  | .ok _ => throw <| IO.userError "accepted read-after-write on a truncated pixel"

def run : IO Unit := do
  testGuard
  let c <- loadCorpus "Image"
  for name in ["read_written", "untouched_byte", "qoiDecode_index", "qoiEncode_done", "bmpStride_exact"] do
    discard <| c.requireLaw name
  testClient c
  testMutants c mutations ["pixelOffset_range", "clipEnd_range", "byteAt_range", "readLe32U_range", "readLe32S_range",
    "qoiHash_range", "signedDiff8_range", "bmpStride_range"]
  rediscover c
  testStrictBatch c

end Xylem.Tests.ImageProofs
