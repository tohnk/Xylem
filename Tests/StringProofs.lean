import Tests.ProofBenchmark

namespace Xylem.Tests.StringProofs

open Xylem.Core Xylem.Pure Xylem.Shell Xylem.Tests.ProofBenchmark

private def required := ["bytesMatchAt_exact", "matchAt", "startsWithSlice_exact", "endsWithSlice_exact",
  "startsWith_exact", "endsWith_exact", "indexOfSliceFrom_none", "indexOfSliceFrom_first",
  "indexOfSlice_none", "indexOfSlice_first", "indexOf_none", "indexOf_first", "find_indexOf",
  "containsSliceLoop_indexOf", "containsSlice_indexOf", "contains_indexOf", "lastIndexOfSliceLoop_none",
  "lastIndexOfSliceLoop_last", "lastIndexOfSlice_none", "lastIndexOfSlice_last", "lastIndexOf_none",
  "lastIndexOf_last", "parseNegDigits_done", "parseNegDigits_step", "parseIntSlice_decimal", "parseInt_slice",
  "stripPrefixSlice_exact", "stripSuffixSlice_exact", "stripPrefix_exact", "stripSuffix_exact",
  "stripPrefixSlice_rebuild", "stripSuffixSlice_rebuild", "stripPrefix_rebuild", "stripSuffix_rebuild",
  "appendRange_exact", "replaceLoop_short", "replaceLoop_miss", "replaceLoop_hit", "replace_exact",
  "replace_start", "replace_empty", "replace_absent",
  "indexOfSliceFrom_progress", "joinLoop_done", "joinLoop_push", "join_empty", "join_push", "joinSlicesLoop_owned",
  "joinSlices_owned", "slicesToOwnedLoop_length", "slicesToOwnedLoop_get", "splitOwned_slices", "split_slices",
  "split_nonempty", "splitOwned_nonempty", "join_split", "joinSlices_split", "join_splitOwned"]

-- Each program is still safe. In particular, returning any hit at all can
-- preserve the no-match characterization and still violate first/last.
private def mutations : List (String × String × String × String) :=
  [("bytesMatchAt_exact", "rem <= 0 -> True", "rem <= 1 -> True",
    "not (String.startsWith &\"ax\" &\"ay\")"),
   ("startsWithSlice_exact", "bytesMatchAt hay prefix 0 0 plen", "bytesMatchAt hay prefix (hlen - plen) 0 plen",
    "String.startsWith &\"ab\" &\"a\""),
   ("endsWithSlice_exact", "bytesMatchAt hay suffix (hlen - slen) 0 slen", "bytesMatchAt hay suffix 0 0 slen",
    "String.endsWith &\"ab\" &\"b\""),
   ("indexOfSliceFrom_first", "Just pos\n        | otherwise -> indexOfSliceFrom",
    "Just (pos + rem - 1)\n        | otherwise -> indexOfSliceFrom", "String.indexOf &\"aaa\" &\"aa\" == Just 0"),
   ("indexOfSlice_none", "indexOfSliceFrom hay needle 0 (hlen - nlen + 1)",
    "indexOfSliceFrom hay needle 0 (hlen - nlen)", "String.indexOf &\"ab\" &\"b\" == Just 1"),
   ("indexOfSlice_first", "nlen == 0 -> Just 0", "nlen == 0 -> Just hlen", "String.indexOf &\"é\" &\"\" == Just 0"),
   ("find_indexOf", "find hay needle = indexOf hay needle", "find hay needle = lastIndexOf hay needle",
    "String.find &\"ababa\" &\"aba\" == Just 0"),
   ("containsSliceLoop_indexOf", "rem <= 0 -> False", "rem <= 0 -> True", "not (String.contains &\"abc\" &\"x\")"),
   ("containsSlice_indexOf", "nlen == 0 -> True", "nlen == 0 -> False", "String.contains &\"\" &\"\""),
   ("lastIndexOfSliceLoop_none", "rem <= 0 || pos < 0", "rem <= 0 || pos <= 0",
    "String.lastIndexOf &\"ab\" &\"a\" == Just 0"),
   ("lastIndexOfSliceLoop_last", "Just pos\n        | otherwise -> lastIndexOfSliceLoop",
    "Just 0\n        | otherwise -> lastIndexOfSliceLoop", "String.lastIndexOf &\"aaa\" &\"aa\" == Just 1"),
   ("lastIndexOfSlice_last", "nlen == 0 -> Just hlen", "nlen == 0 -> Just 0",
    "String.lastIndexOf &\"é\" &\"\" == Just 2"),
   ("parseNegDigits_done", "acc == Int.minValue -> Nothing", "acc <= Int.minValue + 1 -> Nothing",
    "String.parseInt &\"9223372036854775807\" == Just Int.maxValue"),
   ("parseNegDigits_step", "acc == minDiv10 && d > 8", "acc == minDiv10 && d > 7",
    "String.parseInt &\"-9223372036854775808\" == Just Int.minValue"),
   ("parseNegDigits_step", "b >= 48 && b <= 57", "b >= 49 && b <= 57",
    "String.parseInt &\"+00042\" == Just 42"),
   ("parseIntSlice_decimal", "parseNegDigits sv 1 (n - 1) 0 True", "parseNegDigits sv 1 (n - 1) 0 False",
    "String.parseInt &\"-17\" == Just (-17)"),
   ("parseInt_slice", "parseInt s = parseIntSlice (String.asSlice s)", "parseInt _s = Nothing",
    "String.parseInt &\"0\" == Just 0"),
   ("stripPrefixSlice_exact", "trySub hay (StrSlice.len prefix) (StrSlice.len hay)",
    "trySub hay 0 (StrSlice.len hay)", "String.stripPrefix &\"é🙂\" &\"é\" == Just \"🙂\""),
   ("stripSuffixSlice_exact", "trySub hay 0 (StrSlice.len hay - StrSlice.len suffix)",
    "trySub hay 0 (StrSlice.len hay)", "String.stripSuffix &\"é🙂\" &\"🙂\" == Just \"é\""),
   ("stripPrefix_exact", "(String.asSlice prefix)\n    | Nothing -> Nothing",
    "(String.asSlice prefix)\n    | Nothing -> Just \"\"", "String.stripPrefix &\"ab\" &\"b\" == Nothing"),
   ("stripSuffix_exact", "(String.asSlice suffix)\n    | Nothing -> Nothing",
    "(String.asSlice suffix)\n    | Nothing -> Just \"\"", "String.stripSuffix &\"ab\" &\"a\" == Nothing"),
   ("appendRange_exact", "Just part -> String.appendSlice acc part", "Just part -> StrSlice.toString part",
    "String.replace &\"aab\" &\"aa\" &\"!\" == \"!b\""),
   ("replaceLoop_short", "pos > hlen - nlen -> appendRange acc hay pos hlen", "pos > hlen - nlen -> acc",
    "String.replace &\"aaa\" &\"aa\" &\"x\" == \"xa\""),
   ("replaceLoop_miss", "Nothing -> appendRange acc hay pos hlen", "Nothing -> acc",
    "String.replace &\"abc\" &\"!\" &\"\" == \"abc\""),
   ("replaceLoop_hit", "repl (idx + nlen) hlen", "repl idx hlen",
    "String.replace &\"aaaa\" &\"aa\" &\"x\" == \"xx\""),
   ("replaceLoop_hit", "idx > pos -> appendRange acc hay pos idx", "idx > pos -> acc",
    "String.replace &\"é🙂\" &\"🙂\" &\"!\" == \"é!\""),
   ("replace_exact", "nlen > hlen -> copy hay", "nlen > hlen -> copy repl",
    "String.replace &\"abc\" &\"\" &\".\" == \"abc\""),
   ("joinLoop_push", "i == 0 -> acc\n              | otherwise -> String.appendSlice acc (String.asSlice sep)\n          acc = String.appendSlice acc (String.asSlice",
    "i <= 1 -> acc\n              | otherwise -> String.appendSlice acc (String.asSlice sep)\n          acc = String.appendSlice acc (String.asSlice",
    "String.join &[\"\", \"b\"] &\"é\" == \"éb\""),
   ("joinSlicesLoop_owned", "String.appendSlice acc (copy (Array.get xs i))", "String.appendSlice acc (String.asSlice sep)",
    "String.joinSlices &(String.split &\"a,b\" ',') &\",\" == \"a,b\""),
   ("slicesToOwnedLoop_get", "(Array.push acc s)\n\nsplitOwned", "(Array.push acc (String.append s \"!\"))\n\nsplitOwned",
    "String.splitOwned &\"a,,\" ',' == [\"a\", \"\", \"\"]"),
   ("splitOwned_slices", "slicesToOwnedLoop &parts 0 (Array.length &parts) []", "slicesToOwnedLoop &parts 0 0 []",
    "String.splitOwned &\"\" ',' == [\"\"]")]

private def splitMutations : List (String × String × String × String) :=
  [("pushSegment_exact", "Just part -> Array.push acc part", "Just _ -> Array.push acc sv",
    "StrSlice.len (copy (Array.get &(StrSlice.split (String.asSlice &\"a,b\") ',') 0)) == 1"),
   ("splitLoop_hit", "delim next next (rem - 1)", "delim pos next (rem - 1)",
    "StrSlice.len (copy (Array.get &(StrSlice.split (String.asSlice &\"éé\") 'é') 1)) == 0"),
   ("splitLoop_skip", "delim segStart (pos + 1)", "delim pos (pos + 1)",
    "StrSlice.len (copy (Array.get &(StrSlice.split (String.asSlice &\"ab\") ',') 0)) == 2"),
   ("splitLoop_done", "pos >= n -> pushSegment sv segStart n acc", "pos >= n -> acc",
    "Array.length &(StrSlice.split (String.asSlice &\"a,\") ',') == 2"),
   -- Never splitting is a round trip too! Protect the separate entry equation.
   ("split_init", "splitLoop sv delim 0 0 (StrSlice.len sv) []", "splitLoop sv delim 0 0 0 []",
    "Array.length &(StrSlice.split (String.asSlice &\"a,b\") ',') == 2")]

-- Reject tempting but false extensions of the range rules. For example,
-- the empty byte match at offset one in "é" does not admit a slice there.
private def testBoundaries (c : Corpus) : IO Unit := do
  let some t := c.targets.head? | throw <| IO.userError "missing string theory"
  let h := HolTerm.var "j" .string
  let s := HolTerm.var "needle" .string
  let i := HolTerm.var "i" .int
  let k := HolTerm.var "end" .int
  let hit <- IO.ofExcept (Thm.strMatch h s i k)
  let [lo, stop, hi, which, agree@(.forall j .int _)] := hit.hyps | throw <| IO.userError "missing match guard"
  unless j != "j" && (Thm.strTrySub HolTheory.empty h i k).toOption.isNone &&
      (Thm.strCharHit HolTheory.empty h i (.charLit 'x')).toOption.isNone &&
      (Thm.strMatch h i i k).toOption.isNone && (Thm.strPoint h s).toOption.isNone do
    throw <| IO.userError "string primitive type/scope check failed"
  let zero := HolTerm.intLit 0
  let cut := HolTerm.strBoundary h i
  let inside := [lo, HolTerm.le i (.strLen h)]
  let rejects (hs : List HolTerm) (goal : HolTerm) : IO Unit := do
    if let .ok _ := HolSteps.grind t.theory [] [] hs goal then
      throw <| IO.userError s!"proved invalid range claim: {goal.render}"
  rejects inside cut
  rejects inside (.eq (.strPart h i i) (.strLit ""))
  rejects [lo, stop, hi, agree] cut
  rejects [lo, stop, hi, which] cut
  rejects [lo, stop, hi, which, agree] (.eq (.strPart h i k) h)
  rejects [cut] (.eq (.strAppend (.strPart h zero i) (.strPart h k (.strLen h))) h)
  rejects [] (.eq (.strAppend h s) (.strAppend s h))
  let sub <- IO.ofExcept (Thm.strTrySub t.theory h i k)
  -- Both boundary witnesses and the order are essential. Don't require
  -- failure when dropping redundant numeric bounds implied by a boundary.
  let ok := [lo, HolTerm.le i k, HolTerm.le k (.strLen h), cut, HolTerm.strBoundary h k]
  unless sub.hyps.length == ok.length && (sub.hyps.zip ok).all (fun (p, q) => alphaEq 128 p q) do
    throw <| IO.userError "changed checked-range guard"
  for p in [HolTerm.le i k, cut, HolTerm.strBoundary h k] do
    rejects (ok.filter fun q => !(alphaEq 128 p q)) sub.concl

-- Client only sees the opaque String API. In particular, matching a slice
-- and reverse search share exactly the same criterion for absence.
private def testClient (c : Corpus) : IO Unit := do
  let client := r#"core module Client exposing (first, last, present, roundTrip, owned, change)
import Std.String

first : &String -> &String -> Maybe Int
first h s = String.find h s

last : &String -> &String -> Maybe Int
last h s = String.lastIndexOf h s

present : &String -> &String -> Bool
present h s = String.contains h s

roundTrip : &String -> Char -> String
roundTrip s c = String.joinSlices &(String.split s c) &(String.fromChar c)

owned : &String -> Char -> String
owned s c = String.join &(String.splitOwned s c) &(String.fromChar c)

change : &String -> &String -> &String -> String
change h s r = String.replace h s r
"#
  let script := r#"proof Client

theorem present_first :
  forall (h : String) (s : String).
    present h s = (~(first h s = (Nothing : Maybe Int)))
  by grind [present, first, Std.String.contains_indexOf, Std.String.find_indexOf]

theorem agree_on_absence :
  forall (h : String) (s : String).
    (first h s = (Nothing : Maybe Int)) = (last h s = (Nothing : Maybe Int))
  by grind [first, last, Std.String.find_indexOf, Std.String.indexOf_none, Std.String.lastIndexOf_none]

theorem reassemble :
  forall (s : String) (c : Char). roundTrip s c = s
  by grind [roundTrip, Std.String.joinSlices_split]

theorem reassemble_owned :
  forall (s : String) (c : Char). owned s c = s
  by grind [owned, Std.String.join_splitOwned]

theorem missing_unchanged :
  forall (h : String) (s : String) (r : String).
    Std.String.indexOf h s = (Nothing : Maybe Int) -> change h s r = h
  by grind [change, Std.String.replace_absent]

theorem checked_range :
  forall (s : String) (i : Int) (j : Int).
    0 <= i /\ i <= j /\ j <= String.length s /\ String.isBoundary s i /\ String.isBoundary s j ->
    StrSlice.trySub s i j = Just (String.slice s i j)
  by grind
"#
  testImported c client script
    ["present_first", "agree_on_absence", "reassemble", "reassemble_owned", "missing_unchanged", "checked_range"]
    ["Std.String.containsSlice", "Std.String.indexOfSlice", "Std.String.lastIndexOfSlice",
      "Std.String.join", "Std.String.joinSlices", "Std.StrSlice.split", "Std.String.splitOwned", "Std.String.replace"]
    ["Loop", "bytesMatchAt", "matchAt", "indexOfSliceFrom", "parseNegDigits", "appendRange", "pushSegment", "split_init"]

def run : IO Unit := do
  let chars <- loadCorpus "Char"
  for name in ["utf8Length_exact", "utf8Length_bounds"] do discard <| chars.requireLaw name
  rediscover chars
  testStrictBatch chars
  testMutants chars [("utf8Length_exact", "cp <= 0x7F -> 1", "cp <= 0xFF -> 1", "Char.utf8Length 'é' == 2")]
  let slices <- loadCorpus "StrSlice" (<- dependencies ["Char"])
  for name in ["pushSegment_exact", "splitLoop_hit", "splitLoop_skip", "splitLoop_done", "splitLoop_join",
      "split_join", "split_init", "splitLoop_nonempty", "split_nonempty"] do discard <| slices.requireLaw name
  rediscover slices
  testStrictBatch slices
  testMutants slices splitMutations
  let c <- loadCorpus "String" (<- dependencies ["Char", "StrSlice"])
  for name in required do discard <| c.requireLaw name
  testBoundaries c
  rediscover c
  testStrictBatch c
  testClient c
  testMutants c mutations

end Xylem.Tests.StringProofs
