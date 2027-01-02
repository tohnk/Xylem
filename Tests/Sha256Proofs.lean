import Tests.ProofBenchmark

namespace Xylem.Tests.Sha256Proofs
open Xylem.Core Xylem.Tests.ProofBenchmark

-- In addition to the RFC 6234 vectors, compare with independent fixed
-- outputs from hashlib.sha256(b'a' * n) on both sides of each boundary.
private def vectors : List (Nat × String) :=
  [(55,  "9f4390f8d30c2dd92ec9f095b65e2b9ae9b0a925a5258e241c9f1e910f734318"),
   (56,  "b35439a4ac6f0948b6d6f9e3c6af0f5f590ce20f1bde7090ef7970686ec6738a"),
   (63,  "7d3e74a05d7db15bce4ad9ec0658ea98e3f06eeecf16b4c6fff2da457ddc2f34"),
   (64,  "ffe054fe7ae0cb6dc65c3af9b61d5209f439851db43d0ba5997337df154668eb"),
   (65,  "635361c48bb9eab14198e76ea8ab7f1a41685d6ad62aa9146d301d4f17eb0ae0"),
   (119, "31eba51c313a5c08226adf18d4a359cfdfd8d2e816b13f4af952f7ea6584dcfb"),
   (120, "2f3d335432c70b580af0e8e1b3674a7c020d683aa5f73aaaedfdc55af904c21c"),
   (127, "c57e9278af78fa3cab38667bef4ce29d783787a2f731d4e12200270f0c32320a"),
   (128, "6836cf13bac400e9105071cd6af47084dfacad4e5e302c94bfed24e013afb73e"),
   (129, "c12cb024a2e5551cca0e08fce8f1c5e314555cc3fef6329ee994a3db752166ae")]

private def unicode := "Sha256.hashStringHex &\"雪🌱\" == \"6abb7596e7f9df150588368cb740c5121dd2b4213171f4a28ebf21c51577f94d\""
private def hex := "Sha256.toHex &[0u8, 10u8, 255u8] == \"000aff\""
private def vector (n : Nat) (digest : String) := s!"Sha256.hashBytesHex &(Array.replicate {n} 97u8) == \"{digest}\""

def boundaries : String :=
  let bytes := String.intercalate ", " <| (List.range 256).map (fun n => s!"{n}u8")
  let raw := s!"Sha256.hashBytesHex &[{bytes}] == \"40aff2e9d2d8922e47afd4648e6967497158785fbd1da870e7110266bf944880\""
  "core module Main exposing (main)\nimport Std.Sha256\n\nmain : Bool\nmain =\n  " ++
    String.intercalate "\n    && " (["Sha256.test_sha256_vectors ()", unicode, hex, raw] ++ vectors.map (fun (n, d) => vector n d)) ++ "\n"

-- §4.2.2, independently of the end-to-end known answers. Run the actual
-- private lookup in the interpreter without widening the public interface.
private def checkTable (c : Corpus) : IO Unit := do
  let table := ["428a2f98", "71374491", "b5c0fbcf", "e9b5dba5", "3956c25b", "59f111f1", "923f82a4", "ab1c5ed5",
    "d807aa98", "12835b01", "243185be", "550c7dc3", "72be5d74", "80deb1fe", "9bdc06a7", "c19bf174",
    "e49b69c1", "efbe4786", "0fc19dc6", "240ca1cc", "2de92c6f", "4a7484aa", "5cb0a9dc", "76f988da",
    "983e5152", "a831c66d", "b00327c8", "bf597fc7", "c6e00bf3", "d5a79147", "06ca6351", "14292967",
    "27b70a85", "2e1b2138", "4d2c6dfc", "53380d13", "650a7354", "766a0abb", "81c2c92e", "92722c85",
    "a2bfe8a1", "a81a664b", "c24b8b70", "c76c51a3", "d192e819", "d6990624", "f40e3585", "106aa070",
    "19a4c116", "1e376c08", "2748774c", "34b0bcb5", "391c0cb3", "4ed8aa4a", "5b9cca4f", "682e6ff3",
    "748f82ee", "78a5636f", "84c87814", "8cc70208", "90befffa", "a4506ceb", "bef9a3f7", "c67178f2"]
  let check := String.intercalate "\n    && " (table.zipIdx.map fun (k, i) => s!"sha256K {i} == 0x{k}u32")
  let src := c.source.replace "( hashBytes" "( main, hashBytes" ++ "\nmain : Bool\nmain =\n  " ++ check ++ "\n"
  let prog <- IO.ofExcept ((compileModulesToCore (c.deps.sources ++ [(c.xy, src)])).mapError (·.message))
  unless table.length == 64 && evalMain prog == .ok (.bool true) do throw <| IO.userError "SHA-256 round constants"

-- Strictly safe serialization mistakes must still fail the checked layout.
private def mutations : List (String × String × String × String) :=
  [("writeDigest_layout", "Bytes.pushU32BE [] h0", "Bytes.pushU32LE [] h0", unicode),
   ("writeDigest_layout", "Bytes.pushU32BE out h6\n  in Bytes.pushU32BE out h7",
    "Bytes.pushU32BE out h7\n  in Bytes.pushU32BE out h6", unicode),
   ("toHex_bytes", "Bytes.toHex (Array.asSlice bs)", "String.append (Bytes.toHex (Array.asSlice bs)) \"0\"", hex),
   ("hashStringHex_render", "digest = hashString s\n  in toHex &digest", "digest = hashString s\n  in String.append \"0x\" (toHex &digest)", unicode),
   ("hashBytesHex_render", "digest = hashBytes bs\n  in toHex &digest", "digest = hashBytes bs\n  in String.append \"0x\" (toHex &digest)",
     vector 55 vectors.head!.2)]

-- No explicit proof in the caller. Bounds can be proved through an
-- opaque import using only the public digest-length summary.
private def digestClient (c : Corpus) : IO Unit := do
  let src := "core module Client exposing (last)\nimport Std.Sha256\n\nlast : &String -> Byte\nlast s =\n  let bs = Sha256.hashString s\n  in copy (Array.get &bs 31)\n"
  let run := fun source => verifyProjectModules (c.deps.sources ++ [(c.xy, c.source), ("Client.xy", source)])
    (c.deps.proofs ++ [(c.xy, c.hol, c.script)]) true ["Client.xy"]
  discard <| IO.ofExcept (run src)
  match run (src.replace "bs 31" "bs 32") with
  | .error e => unless e.contains "index_bounds" do throw <| IO.userError e
  | .ok _ => throw <| IO.userError "accepted byte 32 of a 32-byte digest"

def run : IO Unit := do
  let c <- loadCorpus "Sha256" (<- dependencies ["Bytes"])
  for law in ["hashBytes_length", "hashString_length", "hashString_utf8", "blocksLoop_step", "compressLoop_step", "expandWLoop_step", "hashSlice_initial"] do
    discard <| c.requireLaw law
  checkTable c
  digestClient c
  testMutants c mutations ["initWLoop_length", "expandWLoop_length"]
  rediscover c
  testStrictBatch c

end Xylem.Tests.Sha256Proofs
