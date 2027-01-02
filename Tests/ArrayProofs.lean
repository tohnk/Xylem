import Tests.ProofBenchmark

namespace Xylem.Tests.ArrayProofs

open Xylem.Core Xylem.Pure Xylem.Shell Xylem.Tests.ProofBenchmark

private def check (ok : Bool) (msg : String) : IO Unit := do
  unless ok do throw <| IO.userError s!"FAIL [array proofs]: {msg}"

-- Keep the baseline even if a theorem is deleted and the remaining goals all pass.
private def required := ["mapLoop_length", "map_length", "mapLoop_get", "map_get", "map_id", "map_compose",
  "mapIndexedLoop_length", "mapIndexed_length", "mapIndexedLoop_get", "mapIndexed_get",
  "reverseLoop_length", "reverse_length", "reverseLoop_get", "reverse_get", "reverse_involution",
  "filterLoop_bound", "filter_bound", "filterLoop_satisfies", "filter_satisfies",
  "filterLoop_partition", "filter_partition",
  "siftDownLoop_length", "siftDown_length", "heapifyLoop_length", "sortDrainLoop_length", "sortBy_length", "sort_length",
  "siftDownLoop_perm", "siftDown_perm", "heapifyLoop_perm", "sortDrainLoop_perm", "sortBy_perm", "sort_perm",
  "push_append", "singleton_append_empty", "filterLoop_prepend", "filterLoop_step", "filter_empty", "filter_push",
  "siftDownLoop_frame", "siftDown_frame", "siftDownLoop_upper", "siftDown_upper", "siftDownLoop_heap", "siftDown_heap",
  "heapifyLoop_heap", "heap_parent", "heap_upper", "heap_max", "sortDrainLoop_sorted", "sortBy_sorted", "sort_sorted",
  "containsLoop_none", "contains_none",
  "foldLoop_suffix", "fold_start", "fold_first", "foldLoop_split", "fold_append", "fold_empty", "fold_singleton",
  "foldLoop_empty", "foldLoop_push", "fold_push",
  "dropPopLoop_length", "dropPopLoop_get", "drop_length", "drop_get", "drop_append", "dropTailLoop_length",
  "dropTailLoop_get", "take_length", "take_get", "take_step", "take_all", "take_append", "take_drop", "drop_end"]

-- Kernel-level negative checks: array equality needs both size and all
-- in-bounds reads. `pop` needs a real nonempty premise and a valid Maybe.
private def testRules (c : Corpus) : IO Unit := do
  let xs := HolTerm.var "j" (.array .int)
  let ys := HolTerm.var "rest" (.array .int)
  let ext <- IO.ofExcept (Thm.arrExt .int xs ys)
  let [size, .forall j .int (.imp guard reads)] := ext.hyps | throw <| IO.userError "weak array extensionality"
  let i := HolTerm.var j .int
  check (j != "j" && alphaEq 128 size (.eq (.arrLen .int xs) (.arrLen .int ys)) &&
         alphaEq 128 guard (.and (.le (.intLit 0) i) (.lt i (.arrLen .int ys))) &&
         alphaEq 128 reads (.eq (.arrGet .int xs i) (.arrGet .int ys i))) "extensionality changed domains"
  check (Thm.arrExt .bool xs ys).toOption.isNone "ill-typed extensionality"
  check (Thm.arrLenLiteral .int [.boolLit true]).toOption.isNone "ill-typed literal"
  check (Thm.arrGetLiteral .int [.intLit 3] 1).toOption.isNone "past-end literal read"
  let some target := c.targets.head? | throw <| IO.userError "missing array theory"
  let pop <- IO.ofExcept (Thm.arrPopNonempty target.theory .int ys)
  let [.lt (.intLit 0) len] := pop.hyps | throw <| IO.userError "unguarded pop"
  check (alphaEq 128 len (.arrLen .int ys)) "pop of a different array"
  let .exists w (.array .int) (.and _ (.and (.forall k .int (.imp bounds preserved)) _)) := pop.concl
    | throw <| IO.userError "missing prefix witness"
  let rest := HolTerm.var w (.array .int)
  let index := HolTerm.var k .int
  check (k != w && alphaEq 128 bounds (.and (.le (.intLit 0) index) (.lt index (.arrLen .int rest))) &&
    alphaEq 128 preserved (.eq (.arrGet .int rest index) (.arrGet .int ys index))) "unguarded pop prefix"
  let captured <- IO.ofExcept (Thm.arrPopNonempty target.theory .int xs)
  check ((freeVarNames 128 captured.concl).contains "j") "captured pop source"
  check (w != "rest" && (Thm.arrPopNonempty HolTheory.empty .int ys).toOption.isNone) "pop scope or type"

  let pushed <- IO.ofExcept (Thm.arrPopPush target.theory .int xs (.intLit 3))
  let .eq (.app (.const "Array.pop" _) arg)
      (.ctorApp "_Tuple" _ [init, .ctorApp "Maybe" "Just" [.intLit 3] _] _) := pushed.concl
    | throw <| IO.userError "pop after push lost the element"
  check (pushed.hyps.isEmpty && alphaEq 128 init xs && alphaEq 128 arg (.arrPush .int xs (.intLit 3)) &&
    (Thm.arrPopPush HolTheory.empty .int xs (.intLit 3)).toOption.isNone &&
    (Thm.arrPopPush target.theory .int xs (.boolLit false)).toOption.isNone) "pop after push prefix or types"
  let k := HolTerm.var "index" .int
  let m := HolTerm.arrLen .int xs
  let n := HolTerm.arrLen .int ys
  let both := HolTerm.arrAppend .int xs ys
  let lenTh <- IO.ofExcept (Thm.arrLenAppend .int xs ys)
  let read <- IO.ofExcept (Thm.arrGetAppend .int xs ys k)
  check (lenTh.hyps.isEmpty && alphaEq 128 lenTh.concl (.eq (.arrLen .int both) (.add m n)) &&
    (Thm.arrLenAppend .int xs k).toOption.isNone && (Thm.arrGetAppend .int xs ys xs).toOption.isNone &&
    (Thm.arrGetAppend .int xs ys (.var "j" .int)).toOption.isNone) "append type or length"
  let [lo, hi] := read.hyps | throw <| IO.userError "unguarded append read"
  check (alphaEq 128 lo (.le (.intLit 0) k) && alphaEq 128 hi (.lt k (.add m n)) &&
    alphaEq 128 read.concl (.eq (.arrGet .int both k)
      (.ite (.lt k m) (.arrGet .int xs k) (.arrGet .int ys (.sub k m))))) "append bounds or offset"
  for j in [HolTerm.intLit (-1), HolTerm.add m n] do
    let bad := HolTerm.arrGet .int both j
    let (result, _) <- IO.ofExcept (reduceArrayWithProof 48 [] bad)
    check (alphaEq 128 bad result) "reduced out-of-range append read"

  -- Bounds on a quotient require a *known* positive divisor. In particular
  -- 2 <= d cannot justify using d = 2, and 2 * floor(k/2) need not equal k.
  let d := HolTerm.var "d" .int
  let two := HolTerm.intLit 2
  let lower := fun den => HolTerm.mul two (.ediv k den)
  let upper := fun den => HolTerm.le k (.add (lower den) (.intLit 1))
  check ((Thm.arithDecide [] (.le (lower two) k)).toOption.isSome &&
    (Thm.arithDecide [] (upper two)).toOption.isSome &&
    (Thm.arithDecide [] (.eq (lower two) k)).toOption.isNone &&
    (Thm.arithDecide [.le two d] (upper d)).toOption.isNone) "quotient bounds"

-- Strict checking and discovery must both discharge an implicit routine
-- decrease first. Neither may preempt an explicitly reserved proof.
private def testInduction : IO Unit := do
  let source := r#"core module Seq exposing (copies, singleton)

singleton : Int -> Array Int
singleton x = [x]

copies : Int -> Array Int -> Array Int
copies n acc decreases n =
  case
    | n <= 0 -> acc
    | otherwise -> copies (n - 1) (Array.push acc n)
"#
  let script := r#"proof Seq

theorem singleton_get : forall (x : Int). Array.get (singleton x) 0 = x
  by grind [singleton]

theorem copies_length :
  forall (n : Int). 0 <= n -> forall (k : Array Int).
    Array.length (copies n k) = Array.length k + n
proof
  induct_int n >= 0 with ih =>
    by grind [copies]
qed
"#
  let report <- strict "Seq.xy" "Seq.hol" source script
  let some (dec, _) := report.theoremsProved.find? (fun (n, _) => n.startsWith "copies_decreases_")
    | throw <| IO.userError "missing termination proof"
  let targets := fun text => collectProjectHammerTargets [("Seq.xy", source)] [("Seq.xy", "Seq.hol", text)] true ["Seq.xy"]
  let challenge := script.replace "by grind [copies]" "by hammer"
  let [t] <- IO.ofExcept (targets challenge) | throw <| IO.userError "expected one induction step"
  check (t.name == "copies_length.step" && (t.theory.findDef "copies").isSome) "loop unavailable to search"
  discard <| IO.ofExcept (replayHammerProof t "by grind [copies]")
  -- A final step after `fix` can be proved with no hypotheses. Its free
  -- variable still makes it different from the enclosing theorem.
  let nested := "proof Seq\ntheorem same : forall (x : Int). x = x\nproof\n  fix x : Int\n  by hammer\nqed\n"
  let [leaf] <- IO.ofExcept (targets nested) | throw <| IO.userError "missing nested target"
  let localStep := { target := leaf, solver := "kernel", proof := .tactic "refl" : HammerSuggestion }
  check (leaf.hyps.isEmpty && (replayHammerProof leaf "by refl").toOption.isSome && localStep.checkedLemma?.isNone)
    "nested step escaped into the module premise pool"
  let reserved := challenge.replace "proof Seq" s!"proof Seq\nobligation {dec} : by hammer"
  let [vc, step] <- IO.ofExcept (targets reserved) | throw <| IO.userError "lost explicit obligation"
  check (vc.name == dec && (step.theory.findDef "copies").isNone) "unproved loop available to search"
  let bad := script.replace "proof Seq" s!"proof Seq\nobligation {dec} : by refl"
  check (checkProject [("Seq.xy", source)] [("Seq.xy", "Seq.hol", bad)] true ["Seq.xy"]).toOption.isNone
    "ignored an incorrect explicit proof"

-- These are generic edits, not changes to a specialized model of the library.
-- The fourth column is executable Xylem: an independent witness to the failure.
private def mutations : List (String × String × String × String) :=
  [ ("drop_get", "dropPopLoop xs (len - k) []", "reverse (dropPopLoop xs (len - k) [])",
      "Array.drop [0, 1, 2] 1 == [1, 2]")
  , ("take_get", "in dropTailLoop xs (len - k)", "in reverse (dropTailLoop xs (len - k))",
      "Array.take [0, 1, 2] 2 == [0, 1]")
  , ("foldLoop_suffix", "let next = f acc (Array.get src i)", "let next = f acc (Array.get src 0)",
      "Array.fold &[1, 2] 0 (\\acc x -> acc + copy x) == 3")
  , ("contains_none", "containsLoop xs needle 0 (Array.length xs)", "containsLoop xs needle 0 0",
      "Array.contains &[1, 2] &2")
  , ("map_length", "mapLoop src f 0 (Array.length src) []", "mapLoop src f 0 0 []",
      "Array.length &(Array.map &[1] (\\x -> copy x)) == 1")
  , ("mapLoop_get", "let out = f (Array.get src i)", "let out = f (Array.get src 0)",
      "Array.map &[3, 4] (\\x -> copy x) == [3, 4]")
  , ("mapIndexedLoop_get", "let out = f i (Array.get src i)", "let out = f 0 (Array.get src i)",
      "Array.mapIndexed &[7, 7] (\\i _ -> i) == [0, 1]")
  , ("reverseLoop_get", "Array.swap arr lo hi", "Array.swap arr lo lo",
      "Array.reverse [1, 2] == [2, 1]")
  , ("filterLoop_satisfies", "pred &elem -> Array.push acc elem", "not (pred &elem) -> Array.push acc elem",
      "Array.filter [1, 2] (\\x -> copy x == 2) == [2]")
  , ("filterLoop_partition", "pred &elem -> Array.push acc elem", "pred &elem -> acc",
      "Array.length &(Array.filter [1] (\\_ -> True)) + Array.length &(Array.filter [1] (\\_ -> False)) == 1")
  -- Both implementations have the right output size for complementary
  -- predicates, and all their outputs still satisfy the predicate.
  , ("filter_push", "in filterLoop src pred n []",
      "in case\n    | n <= 0 -> []\n    | otherwise -> filterLoop (Array.swap src 0 (n - 1)) pred n []",
      "Array.filter [2, 1, 2, 4] (\\x -> copy x > 1) == [2, 2, 4]")
  , ("filter_push", "in filterLoop src pred n []",
      "in case\n    | n <= 0 -> []\n    | otherwise ->\n      let x = copy (Array.get &src 0)\n      in filterLoop (Array.set src (n - 1) x) pred n []",
      "Array.filter [3, 1, 3, 7] (\\_ -> True) == [3, 1, 3, 7]")
  -- Overwrite instead of exchanging two values. Length is unaffected.
  , ("siftDownLoop_perm", "let arr = Array.swap arr root largest",
      "let v = copy (Array.get &arr largest)\n              arr = Array.set arr root v",
      "Array.sort [1, 2] == [1, 2]")
  , ("sortDrainLoop_perm", "let arr = Array.swap arr 0 endIdx",
      "let v = copy (Array.get &arr 0)\n          arr = Array.set arr endIdx v",
      "Array.sort [2, 1] == [1, 2]")
  , ("sortBy_length", "n <= 1 -> arr\n    | otherwise ->\n      let arr = heapifyLoop",
      "n <= 1 -> []\n    | otherwise ->\n      let arr = heapifyLoop",
      "Array.length &(Array.sortBy [1] (\\a b -> Int.compare a b)) == 1")
  , ("sort_length", "sort arr = sortBy arr", "sort arr = sortBy (take arr 0)",
      "Array.length &(Array.sort [1]) == 1")
  -- All six preserve every element. A permutation is not enough to sort.
  , ("siftDownLoop_heap", "cmp (Array.get &arr left) (Array.get &arr root) == GT",
      "cmp (Array.get &arr left) (Array.get &arr root) == LT", "Array.sort [1, 2] == [1, 2]")
  , ("siftDownLoop_heap", "right < heapSize &&", "right < heapSize - 1 &&",
      "Array.sort [1, 2, 3] == [1, 2, 3]")
  , ("sortDrainLoop_sorted", "let arr = Array.swap arr 0 endIdx", "let arr = Array.swap arr 0 0",
      "Array.sort [1, 2] == [1, 2]")
  , ("sortBy_sorted", "in sortDrainLoop arr &cmp (n - 1)", "in sortDrainLoop arr &cmp 0",
      "Array.sort [1, 2] == [1, 2]")
  , ("sort_sorted", "sort arr = sortBy arr (\\x y -> Ord.compare x y)", "sort arr = arr",
      "Array.sort [2, 1] == [1, 2]")
  , ("sort_sorted", "sort arr = sortBy arr (\\x y -> Ord.compare x y)",
      "sort arr = sortBy arr (\\x y -> Ord.compare y x)", "Array.sort [2, 1] == [1, 2]") ]

-- The client sees public laws, not the bodies or loop lemmas. Specialize
-- them at Int, including both the unconditional and conditional sort laws.
private def testClient (c : Corpus) : IO Unit := do
  let client := r#"core module Client exposing (backwards, keep, ordered)
import Std.Array

backwards : &Array Int -> Array Int
backwards xs = Array.reverse (Array.map xs (\x -> copy x))

keep : Array Int -> (&Int -> Bool) -> Int -> Array Int
keep xs p x = Array.filter (Array.push xs x) p

ordered : Array Int -> (&Int -> &Int -> Ordering) -> Array Int
ordered xs cmp = Array.sortBy xs cmp
"#
  let script := r#"proof Client

theorem backwards_get :
  forall (xs : Array Int) (i : Int).
    0 <= i /\ i < Array.length xs ->
    Array.get (backwards xs) i = Array.get xs (Array.length xs - 1 - i)
  by grind [backwards, Std.Array.reverse_get, Std.Array.map_length, Std.Array.map_get]

theorem keep_match :
  forall (xs : Array Int) (p : Int -> Bool) (x : Int).
    p x -> keep xs p x = Array.push (Std.Array.filter xs p) x
  by grind [keep, Std.Array.filter_push]

theorem observes_same :
  forall (xs : Array Int) (cmp : Int -> Int -> Ordering) (measure : (Array Int) -> Int).
    (forall (ys : Array Int) (i : Int) (j : Int).
      0 <= i /\ i < Array.length ys /\ 0 <= j /\ j < Array.length ys ->
      measure (Array.swap ys i j) = measure ys) ->
    measure (ordered xs cmp) = measure xs
  by grind [ordered, Std.Array.sortBy_perm]

theorem ascending :
  forall (xs : Array Int) (cmp : Int -> Int -> Ordering) (i : Int) (j : Int).
    (forall (x : Int) (y : Int). cmp x y = GT -> ~(cmp y x = GT)) ->
    (forall (x : Int) (y : Int) (z : Int). ~(cmp x y = GT) -> ~(cmp y z = GT) -> ~(cmp x z = GT)) ->
    0 <= i /\ i < j /\ j < Array.length xs ->
    ~(cmp (Array.get (ordered xs cmp) i) (Array.get (ordered xs cmp) j) = GT)
  by grind [ordered, Std.Array.sortBy_sorted]
"#
  testImported c client script ["backwards_get", "keep_match", "observes_same", "ascending"]
    ["Std.Array.reverse", "Std.Array.map", "Std.Array.filter", "Std.Array.sortBy"] ["Loop"]

-- Remove each comparator law in turn, keeping the exact same proof and
-- prior lemmas. The original statement must replay, the stronger ones must not.
private def testOrderPremises (t : HammerTarget) (proof : String) : IO Unit := do
  let (vars, .imp total (.imp trans rest)) := peelForalls 8 t.goal
    | throw <| IO.userError s!"{t.name}: missing comparator laws"
  for (name, keep) in [("totality", trans), ("transitivity", total)] do
    let goal := HolTerm.mkForalls vars (.imp keep rest)
    check (replayHammerProof { t with goal } proof).toOption.isNone s!"{t.name}: accepted without {name}"

def run : IO Unit := do
  let c <- loadCorpus "Array"
  for name in required do discard <| c.requireLaw name
  testRules c
  testInduction
  testMutants c mutations
  testClient c
  rediscover c fun t proof => do
    if t.name == "sortBy_sorted" || t.name == "sort_sorted" then testOrderPremises t proof
  testStrictBatch c

end Xylem.Tests.ArrayProofs
