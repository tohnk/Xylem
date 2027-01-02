import Tests.ProofBenchmark

namespace Xylem.Tests.PathProofs

open Xylem.Core Xylem.Tests.ProofBenchmark

private def safety := ["stripTrailingSlashesLoop_range", "trimmedEnd_bound", "extensionStart_range"]

private def required := safety ++ ["stripTrailingSlashesLoop_positive", "stripTrailingSlashesLoop_removed",
  "stripTrailingSlashesLoop_stop", "trimmedEnd_prefix", "trimmedEnd_clean", "stripTrailingSlashesLoop_fixed",
  "trimmedEnd_fixed", "trimmedEnd_idempotent", "parent_plain", "parent_last", "fileName_plain", "fileName_last",
  "fileName_rebuild", "no_slash_clean", "fileName_no_slash", "parent_no_slash", "isAbsolute_byte",
  "dirname_parent", "basename_fileName", "isAbsolute_prefix", "isAbsolute_exact", "join_exact",
  "join_empty", "join_absolute", "joinAllLoop_done", "joinAllLoop_push", "joinAll_empty", "joinAll_push",
  "joinAll_absolute", "extensionStart_none", "extensionStart_last", "extension_exact", "stem_exact", "stem_extension",
  "withExtension_empty_name", "withExtension_exact", "normLoop_done", "normLoop_skip", "normLoop_name",
  "normLoop_empty_up", "normLoop_more_up", "normLoop_pop", "normalizedParts_init", "normalize_absolute", "normalize_relative"]

-- An identity normalizer is idempotent and preserves absoluteness, yet
-- violates the rendering equations. A constant stack also passes safety.
private def mutations : List (String × String × String × String) :=
  [("stripTrailingSlashesLoop_positive", "n <= 1 -> n", "n <= 0 -> n", "Path.parent &\"/\" == \"/\""),
   ("stripTrailingSlashesLoop_removed", "== 47u8", "== 46u8", "Path.fileName &\"é.\" == \"é.\""),
   ("stripTrailingSlashesLoop_stop", "n <= 1 -> n", "n <= 2 -> n", "Path.fileName &\"a/\" == \"a\""),
   ("parent_plain", "Nothing -> \"\"", "Nothing -> \".\"", "Path.parent &\"a\" == \"\""),
   ("parent_last", "Just 0 -> \"/\"", "Just 0 -> \"\"", "Path.parent &\"/x\" == \"/\""),
   ("parent_last", "trimmedEnd (StrSlice.sub sv 0 i)", "StrSlice.sub sv 0 i", "Path.parent &\"é//x\" == \"é\""),
   ("fileName_plain", "Nothing -> StrSlice.toString sv", "Nothing -> \"\"", "Path.fileName &\"x\" == \"x\""),
   ("fileName_last", "StrSlice.sub sv (i + 1)", "StrSlice.sub sv i", "Path.fileName &\"a/🙂\" == \"🙂\""),
   ("isAbsolute_prefix", "String.startsWith p &\"/\"", "String.endsWith p &\"/\"", "Path.isAbsolute &\"/x\""),
   ("join_exact", "isAbsolute child -> copy child", "isAbsolute child -> copy base", "Path.join &\"x\" &\"/y\" == \"/y\""),
   ("join_exact", "bStr == \"/\"", "bStr == \"\"", "Path.join &\"///\" &\"é\" == \"/é\""),
   ("joinAllLoop_push", "i == 0 -> copy seg", "i <= 1 -> copy seg", "Path.joinAll &[\"a\", \"b\"] == \"a/b\""),
   ("extensionStart_last", "i <= 0 || i == n - 1", "i < 0 || i == n - 1", "Path.extension &\".env\" == \"\""),
   ("extensionStart_last", "i <= 0 || i == n - 1", "i <= 0", "Path.stem &\"file.\" == \"file.\""),
   ("extension_exact", "sv (extensionStart sv) (StrSlice.len sv)", "sv 0 (StrSlice.len sv)",
    "Path.extension &\"a.b.c\" == \".c\""),
   ("stem_exact", "StrSlice.sub sv 0 (extensionStart sv)", "StrSlice.sub sv 0 (StrSlice.len sv)",
    "Path.stem &\"a.b.c\" == \"a.b\""),
   ("withExtension_empty_name", "String.length &fname == 0 -> copy p", "String.length &fname == 0 -> \"\"",
    "Path.withExtension &\"/\" &\"xy\" == \"/\""),
   ("withExtension_exact", "String.append \".\" (copy newExt)", "copy newExt", "Path.withExtension &\"a.b\" &\"c\" == \"a.c\""),
   ("normLoop_skip", "segStr == \".\"", "segStr == \"\"", "Path.normalize &\"a/./b\" == \"a/b\""),
   ("normLoop_name", "(Array.push stack segStr)", "stack", "Path.normalize &\"a\" == \"a\""),
   ("normLoop_empty_up", "abs -> normLoop", "not abs -> normLoop", "Path.normalize &\"/../a\" == \"/a\""),
   ("normLoop_more_up", "top == &\"..\"", "top == &\".\"", "Path.normalize &\"../..\" == \"../..\""),
   ("normLoop_pop", "abs stack2", "abs (Array.push stack2 \"..\")", "Path.normalize &\"a/..\" == \".\""),
   ("normalizedParts_init", "(Array.length &segs) abs []", "0 abs []", "Path.normalize &\"x\" == \"x\""),
   ("normalize_absolute", "  in case\n    | abs ->", "  in case\n    | 0 <= String.length &joined -> copy p\n    | abs ->",
    "Path.normalize &\"/a/../b\" == \"/b\""),
   ("normalize_absolute", "String.append \"/\" joined", "joined", "Path.normalize &\"/x\" == \"/x\""),
   ("normalize_relative", "String.length &joined == 0 -> \".\"", "String.length &joined == 0 -> \"\"",
    "Path.normalize &\"\" == \".\"")]

private def testClient (c : Corpus) : IO Unit := do
  let src := r#"core module Client exposing (leaf, reset, replaceBase)
import Std.Path

leaf : &String -> String
leaf p = String.append (Path.stem p) (Path.extension p)

reset : &String -> &String -> String
reset p q = Path.join p q

replaceBase : &Array String -> String -> String
replaceBase xs x = Path.joinAll &(Array.push (copy xs) x)
"#
  let script := r#"proof Client

theorem leaf_name :
  forall (p : String). leaf p = Std.Path.fileName p
  by grind [leaf, Std.Path.stem_extension]

theorem leaf_component :
  forall (p : String). Std.String.lastIndexOfSlice p "/" = (Nothing : Maybe Int) -> leaf p = p
  by grind [leaf_name, Std.Path.fileName_no_slash]

theorem component_parent :
  forall (p : String). Std.String.lastIndexOfSlice p "/" = (Nothing : Maybe Int) -> Std.Path.parent p = ""
  by grind [Std.Path.parent_no_slash]

theorem reset_absolute :
  forall (p : String) (q : String). Std.Path.isAbsolute q -> reset p q = q
  by grind [reset, Std.Path.join_absolute]

theorem replace_absolute :
  forall (xs : Array String) (x : String). Std.Path.isAbsolute x -> replaceBase xs x = x
  by grind [replaceBase, Std.Path.joinAll_absolute]
"#
  testImported c src script ["leaf_name", "leaf_component", "component_parent", "reset_absolute", "replace_absolute"]
    ["Std.Path.fileName", "Std.Path.parent", "Std.Path.joinAll", "Std.Path.join", "Std.Path.extension"]
    ["trimmedEnd", "extensionStart", "normLoop", "joinAllLoop", "stripTrailingSlashesLoop"]

-- Both programs are in bounds. Only one can prove the shortened prefix
-- is valid UTF-8: 169 is the continuation byte in "é" (C3 A9).
private def testStrictSlice : IO Unit := do
  let src := r#"core module Guard exposing (cut)

cut : &String -> String
cut p =
  let n = String.length p
  in case
    | 0 < n && String.byteAt p (n - 1) == 47u8 -> StrSlice.toString (String.slice p 0 (n - 1))
    | otherwise -> copy p
"#
  let verify text := verifyProjectModules [("Guard.xy", text)] [] true ["Guard.xy"]
  discard <| IO.ofExcept (verify src)
  match verify (src.replace "47u8" "169u8") with
  | .error e => unless e.contains "cut_slice_bounds" do throw <| IO.userError e
  | .ok _ => throw <| IO.userError "accepted splitting a multibyte character"

private def testGuards (c : Corpus) : IO Unit := do
  let some t := c.targets.head? | throw <| IO.userError "missing path theory"
  let s := HolTerm.var "p" .string
  let i := HolTerm.var "i" .int
  let j := HolTerm.var "j" .int
  let k := HolTerm.var "k" .int
  for n in [-1, 128, 169, 255] do
    if (Thm.strAscii s i n).isOk then throw <| IO.userError "accepted a non-ASCII byte"
  for n in [-1, 2] do
    if (Thm.strLitByte "é" n).isOk then throw <| IO.userError "accepted out-of-range literal byte"
  let b <- IO.ofExcept (Thm.strLitByte "é" 1)
  unless alphaEq 64 b.concl (.eq (.strByte (.strLit "é") (.intLit 1)) (.byteLit 169)) do
    throw <| IO.userError "literal read did not use byte offsets"
  let ascii <- IO.ofExcept (Thm.strAscii s i 47)
  let len <- IO.ofExcept (Thm.strPartLen s i j)
  let read <- IO.ofExcept (Thm.strPartByte s i j k)
  let check (hs : List HolTerm) (goal : HolTerm) (ok : Bool) : IO Unit := do
    let proved := HolSteps.grind t.theory [] [] hs goal
    if proved.isOk != ok then throw <| IO.userError s!"unexpected range decision: {goal.render}"
  unless (HolTerm.byteLit 47).render == "47u8" do throw <| IO.userError "byte literal did not round trip"
  let atZero := HolTerm.eq (.strByte s (.intLit 0)) (.byteLit 47)
  for n in [0, 1, 2] do
    let all := HolTerm.forall "i" .int (.imp (.and (.le (.intLit 0) i) (.lt i (.intLit n)))
      (.eq (.strByte s i) (.byteLit 47)))
    check [] (.eq all atZero) (n == 1)
  check ascii.hyps ascii.concl true
  check (ascii.hyps.drop 1) ascii.concl false
  check (ascii.hyps.take 2) ascii.concl false
  check (ascii.hyps.take 2 ++ [.eq (.strByte s i) (.byteLit 169)]) (.strBoundary s i) false
  for law in [len, read] do
    check law.hyps law.concl true
    for cut in [HolTerm.strBoundary s i, HolTerm.strBoundary s j] do
      check (law.hyps.filter fun h => !alphaEq 128 h cut) law.concl false
  check len.hyps read.concl false

def run : IO Unit := do
  let c <- loadCorpus "Path" (<- dependencies ["Char", "StrSlice", "String"])
  for name in required do discard <| c.requireLaw name
  testGuards c
  testStrictSlice
  rediscover c
  testStrictBatch c
  testClient c
  testMutants c mutations safety

end Xylem.Tests.PathProofs
