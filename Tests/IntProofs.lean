import Tests.ProofBenchmark

namespace Xylem.Tests.IntProofs

open Xylem.Core Xylem.Pure Xylem.Tests.ProofBenchmark

private def xy := "std/Std/Int.xy"
private def hol := "std/Std/Int.hol"

private def check (ok : Bool) (message : String) : IO Unit := do
  unless ok do throw <| IO.userError s!"FAIL [Std.Int proofs]: {message}"

-- Every protected law has a counter-implementation. Some satisfy the weaker laws:
-- e.g. returning the opposite endpoint is bounded, stable and correct in range.
private def mutations : List (String × String × String × List (String × String)) :=
  let ab (a b : Int) := [("a", toString a), ("b", toString b)]
  let clamp (x : Int) := [("x", toString x), ("lo", "1"), ("hi", "2")]
  let low : Int := -9223372036854775808
  let high : Int := 9223372036854775807
  [ ("min_bounds", "a <= b -> a", "a <= b -> b", ab 1 2)
  , ("min_is_input", "a <= b -> a", "a > 0 && b > 0 -> 0\n    | a <= b -> a", ab 1 2)
  , ("max_bounds", "a >= b -> a", "a >= b -> b", ab 2 1)
  , ("max_is_input", "a >= b -> a", "a < 0 && b < 0 -> 0\n    | a >= b -> a", ab (-1) (-2))
  , ("abs_nonnegative", "x < 0 -> -x", "x < 0 -> x", [("x", "-1")])
  , ("abs_magnitude", "x < 0 -> -x", "x < 0 -> 0", [("x", "-1")])
  , ("clamp_bounds", "x > hi -> hi", "x > hi -> x", clamp 3)
  , ("clamp_in_range", "x > hi -> hi\n    | otherwise -> x", "x > hi -> hi\n    | otherwise -> lo", clamp 2)
  , ("clamp_idempotent", "x > hi -> hi\n    | otherwise -> x",
      "x > hi -> hi\n    | x == lo -> hi\n    | otherwise -> lo", clamp 1)
  , ("clamp_spec", "x < lo -> lo", "x < lo -> hi", clamp 0)
  , ("clamp_spec", "x > hi -> hi", "x > hi -> lo", clamp 3)
  , ("saturatingAdd_exact", "otherwise -> a + b", "otherwise -> a", ab 2 1)
  , ("saturatingAdd_spec", "Int.maxValue - b -> Int.maxValue", "Int.maxValue - b -> Int.maxValue - 1", ab high 1)
  , ("saturatingAdd_spec", "Int.minValue - b -> Int.minValue", "Int.minValue - b -> Int.minValue + 1", ab low (-1))
  , ("saturatingSub_exact", "otherwise -> a - b", "otherwise -> b", ab 3 1)
  , ("saturatingSub_spec", "Int.minValue + b -> Int.minValue", "Int.minValue + b -> Int.minValue + 1", ab low 1)
  , ("saturatingSub_spec", "Int.maxValue + b -> Int.maxValue", "Int.maxValue + b -> Int.maxValue - 1", ab high (-1))
  ]

-- The CLI's successful native shortcut would hide malformed external queries.
-- Exercise the exported fragments even on machines without any installed provers.
private def testExports (corpus : Corpus) : IO Unit := do
  let some t := corpus.targets.find? (·.name == "min_is_input") | throw <| IO.userError "missing min_is_input"
  let smt := encodeGoalToSmtLib2 t.theory [] [] t.goal
  let fof := encodeGoalToTptp t.theory [] [] t.goal (fof := true)
  check (smt.selectedDefs == ["min"] && fof.selectedDefs == ["min"]) "unrelated callers leaked into min query"
  check (fof.script.contains "=>" && !fof.script.contains "xy_ite(") "a FOF guard cannot be a term argument"

private def testMutants (source : String) (corpus : Corpus) : IO Unit := do
  for (name, old, replacement, witness) in mutations do
    let law <- corpus.requireLaw name
    let proof := corpus.contracts ++ law.statement ++ law.proof
    -- First establish that the isolated claim works without any other theorem.
    discard <| IO.ofExcept (verifyModulesWithProof [(xy, source)] hol proof false)
    let [before, after] := source.splitOn old | throw <| IO.userError s!"{name}: stale or ambiguous mutation: {old}"
    let changed := before ++ replacement ++ after
    let report <- strict xy hol changed corpus.contracts
    check (report.moduleName == "Std.Int" && report.obligationsTotal > 0) "expected a strict Std.Int report"
    -- An unrelated syntax/type error, or rejection by strict mode, is not a hit.
    match checkProject [(xy, changed)] [(xy, hol, proof)] false [xy] with
    | .error msg => check (msg.contains s!"theorem `{name}`:") s!"wrong failure for {name}: {msg}"
    | .ok _ => throw <| IO.userError s!"{name} accepted `{replacement}`"
    -- A proof search failure alone is not evidence that the law is false. Require
    -- an independent closed HOL derivation for the concrete bad inputs as well.
    let challenge := corpus.contracts ++ law.statement ++ "  by hammer\n"
    let [t] <- IO.ofExcept (collectProjectHammerTargets [(xy, changed)] [(xy, hol, challenge)])
      | throw <| IO.userError s!"{name}: expected one isolated mutation goal"
    check (t.name == name) s!"{name}: wrong mutation goal"
    if let .error msg := validateHammerWitness t witness then
      throw <| IO.userError s!"{name}: invalid counterexample {witness}: {msg}"
  IO.println s!"Std.Int: {mutations.length} trap-safe mutations rejected, each with a checked counterexample"

-- Exercise a consumer of the exported theorem, not just unfolding of the definition.
private def testClient (source script : String) : IO Unit := do
  let client := "core module Client exposing (floorZero)\nimport Std.Int\n\nfloorZero : Int -> Int\nfloorZero x = Int.max x 0\n"
  let proof := r#"proof Client

theorem floorZero_nonnegative : forall (x : Int). 0 <= floorZero x
proof
  fix x : Int
  unfold floorZero
  have bounds : x <= Std.Int.max x 0 /\ 0 <= Std.Int.max x 0
    by exact Std.Int.max_bounds
  by arith
qed
"#
  discard <| IO.ofExcept (verifyProjectModules [(xy, source), ("Client.xy", client)]
    [(xy, hol, script), ("Client.xy", "Client.hol", proof)] true ["Client.xy"])

def run : IO Unit := do
  let corpus <- loadCorpus "Int"
  testExports corpus
  testMutants corpus.source corpus
  testClient corpus.source corpus.script
  runBenchmark corpus

end Xylem.Tests.IntProofs
