import Tests.ProofBenchmark

namespace Xylem.Tests.AdtProofs

open Xylem.Core Xylem.Pure Xylem.Tests.ProofBenchmark

private def check (ok : Bool) (msg : String) : IO Unit := do
  unless ok do throw <| IO.userError s!"FAIL [ADT proofs]: {msg}"

-- A lost law should fail CI even if the new, smaller corpus is entirely automatic.
private def common := ["complement", "map_preserves_tag", "map_id", "map_compose",
  "andThen_right_id", "andThen_assoc", "unwrapOr_fallback"]

private def maybeLaws := common ++ ["predicates_just", "predicates_nothing", "map_just", "map_nothing",
  "andThen_just", "andThen_nothing", "unwrapOr_just", "unwrapOrElse_spec", "orElse_just", "orElse_nothing",
  "okOr_just", "okOr_nothing", "okOrElse_spec", "filter_just", "filter_nothing", "filter_satisfies", "filter_idempotent"]

private def resultLaws := common ++ ["predicates_ok", "predicates_err", "map_ok", "map_err", "mapErr_ok",
  "mapErr_err", "mapErr_id", "mapErr_compose", "map_mapErr_commute", "andThen_ok", "andThen_err",
  "orElse_ok", "orElse_err", "unwrapOr_ok", "unwrapOrElse_ok", "unwrapOrElse_err", "toMaybe_ok",
  "toMaybe_err", "errToMaybe_ok", "errToMaybe_err"]

-- Both libraries are loaded simultaneously. Specialize their polymorphic laws
-- without unfolding either implementation or using an unqualified theorem name.
private def testClient (m r : Corpus) : IO Unit := do
  let client := "core module Client exposing (roundTrip)\nimport Std.Maybe\nimport Std.Result\n\nroundTrip : Maybe Int -> Int -> Maybe Int\nroundTrip m err = Result.toMaybe (Maybe.okOr m err)\n"
  let proof := r#"proof Client

theorem roundTrip_id : forall (m : Maybe Int) (err : Int). roundTrip m err = m
proof
  induction m
    case Nothing => by simp [roundTrip, Std.Maybe.okOr_nothing, Std.Result.toMaybe_err]
    case Just (x : Int) => by simp [roundTrip, Std.Maybe.okOr_just, Std.Result.toMaybe_ok]
qed
"#
  discard <| IO.ofExcept (verifyProjectModules [(m.xy, m.source), (r.xy, r.source), ("Client.xy", client)]
    [(m.xy, m.hol, m.script), (r.xy, r.hol, r.script), ("Client.xy", "Client.hol", proof)] true ["Client.xy"])

private def testSyntax (c : Corpus) : IO Unit := do
  let verify (expr : String) := verifyModulesWithProof [(c.xy, c.source)] c.hol
    (c.contracts ++ "theorem t : " ++ expr ++ " = " ++ expr ++ " by refl\n") false
  for term in ["()", "(Nothing : Maybe (Result Int Bool))", "(Err () : Result Unit Int)",
               "(Ok (Nothing : Maybe Int) : Result Bool (Maybe Int))"] do
    let report <- IO.ofExcept (verify term)
    let some th := report.theoremsProved.lookup "t" | throw <| IO.userError "missing test theorem"
    let printed <- IO.ofExcept (verifyModulesWithProof [(c.xy, c.source)] c.hol
      (c.contracts ++ "theorem printed : " ++ th.concl.render ++ " by refl\n") false)
    let some result := printed.theoremsProved.lookup "printed" | throw <| IO.userError "missing printed theorem"
    check (alphaEq 1024 result.concl th.concl) s!"constructor changed type: {term}"
  for bad in ["Nothing", "(Nothing : Result Int Int)", "(Nothing : Maybe Int Int)", "(Ok 1 : Result Int)",
              "(Ok True : Result Bool Int)", "(Err True : Result Int Bool)", "(Just 0 : Maybe Unit)",
              "(Ok () : Maybe Unit)", "(0 : Bool)", "(Just 1 2 : Maybe Int)"] do
    check (verify bad).toOption.isNone s!"accepted malformed term: {bad}"

-- The printer feeds structured `show` and `have` steps. Checking just one
-- constructor is insufficient: polymorphic applications must also round-trip.
private def testPrintedGoals (c : Corpus) : IO Unit := do
  let text := c.contracts ++ String.join (c.targets.map fun t => s!"theorem {t.name} : {t.goal.render} by hammer\n")
  let printed <- IO.ofExcept (collectProjectHammerTargets [(c.xy, c.source)] [(c.xy, c.hol, text)])
  check (printed.length == c.targets.length) s!"{c.name}: lost printed goals"
  for (t, parsed) in c.targets.zip printed do
    check (t.name == parsed.name && alphaEq 1024 t.goal parsed.goal) s!"{c.name}.{t.name} changed on printing"

-- The three occurrences of `map` have types a -> b, b -> c and a -> c.
-- Each needs a different SMT symbol, but their cores must refer to one HOL definition.
private def testSmt (c : Corpus) : IO Unit := do
  let some t := c.targets.find? (·.name == "map_compose") | throw <| IO.userError "missing map_compose"
  let q := encodeGoalToSmtLib2 t.theory [] [] t.goal
  let tags := q.premiseMap.filter (·.2 == .defPrem "map")
  let decls := (q.script.splitOn "\n").filter (·.startsWith "(declare-fun fn_map__")
  check (q.selectedDefs == ["map"] && tags.length == 3 && decls.eraseDups.length == 3)
    s!"{c.name}: missing distinct map instances"
  for pair in [("a", "b"), ("b", "c"), ("a", "c")] do
    let op := s!"xy_apply_XyFun_XyTVar_{pair.1}_to_XyTVar_{pair.2}"
    check (q.script.contains ("(declare-fun " ++ op ++ " ") && q.script.contains ("(" ++ op ++ " "))
      s!"missing typed callback application {op}"
  -- A generic precondition must follow the same substitution as the body.
  -- Give `map` a guard on its first argument; check all three instances.
  let some d := t.theory.findDef "map" | throw <| IO.userError "missing definition"
  let some (v, ty) := d.params.head? | throw <| IO.userError "missing map input"
  let guard := HolTerm.eq (.var v ty) (.var v ty)
  let guarded := { t.theory with defs := [{ d with precond? := some guard }] }
  let guardedQuery := encodeGoalToSmtLib2 guarded [] [] t.goal
  let occurrences := (guardedQuery.script.splitOn "\n").filter (·.contains ":named def_")
  check (occurrences.length == 3 && occurrences.all (·.contains "(=> (= p_")) "lost generic precondition"
  let some (proof, th) := HammerPlan.reconstructByConstructors t ["map"] []
    | throw <| IO.userError s!"{c.name}: solver-guided induction failed"
  check (th.hyps.isEmpty && alphaEq 1024 th.concl t.goal && proof.render.contains "induction ") "invalid reconstruction"
  check (HammerPlan.reconstructByConstructors t ["isMissing"] []).isNone "solver proof used unselected definitions"
  let (vars, body) := peelForalls 8 t.goal
  let .imp _ conclusion := body | throw <| IO.userError "missing composition premise"
  let falseGoal := { t with goal := HolTerm.mkForalls vars conclusion }
  check (HammerPlan.reconstructByConstructors falseGoal ["map"] []).isNone "reconstructed without composition premise"

-- (function, original branch, faulty branch, law). Restrict each edit to one definition.
private abbrev Mutation := String × String × String × String

private def maybeBugs : List Mutation :=
  [ ("isJust", "Just _ -> True", "Just _ -> False", "predicates_just")
  , ("isNothing", "Nothing -> True", "Nothing -> False", "predicates_nothing")
  , ("map", "Just (f v)", "let _ = f v in Just v", "map_just")
  , ("andThen", "Just v -> f v", "Just v -> let _ = f v in Nothing", "andThen_just")
  , ("unwrapOr", "Just v -> v", "Just _ -> fallback", "unwrapOr_just")
  , ("unwrapOrElse", "Just v -> v", "Just _ -> f ()", "unwrapOrElse_spec")
  , ("orElse", "Just v -> Just v", "Just _ -> f ()", "orElse_just")
  , ("okOr", "Just v -> Ok v", "Just _ -> Err err", "okOr_just")
  , ("okOrElse", "Just v -> Ok v", "Just _ -> Err (f ())", "okOrElse_spec")
  , ("filter", "otherwise -> Nothing", "otherwise -> Just v", "filter_satisfies") ]

private def resultBugs : List Mutation :=
  [ ("isOk", "Ok _ -> True", "Ok _ -> False", "predicates_ok")
  , ("isErr", "Err _ -> True", "Err _ -> False", "predicates_err")
  , ("map", "Ok (f v)", "let _ = f v in Ok v", "map_ok")
  , ("mapErr", "Err (f e)", "let _ = f e in Err e", "mapErr_err")
  , ("andThen", "Ok v -> f v", "Ok v -> let _ = f v in Ok v", "andThen_ok")
  , ("orElse", "Err e -> f e", "Err e -> let _ = f e in Err e", "orElse_err")
  , ("unwrapOr", "Ok v -> v", "Ok _ -> fallback", "unwrapOr_ok")
  , ("unwrapOrElse", "Err e -> f e", "Err e -> let _ = f e in e", "unwrapOrElse_err")
  , ("toMaybe", "Ok v -> Just v", "Ok _ -> Nothing", "toMaybe_ok")
  , ("errToMaybe", "Err e -> Just e", "Err _ -> Nothing", "errToMaybe_err") ]

private def mutate (source fn old replacement : String) : IO String := do
  let chunks := source.splitOn "\n\n"
  let [chunk] := chunks.filter (·.startsWith (fn ++ " : ")) | throw <| IO.userError s!"missing {fn}"
  let [before, after] := chunk.splitOn old | throw <| IO.userError s!"stale {fn} mutation: {old}"
  return source.replace chunk (before ++ replacement ++ after)

-- Parametricity and ownership already rule out many mistakes, e.g. `map`
-- returning its input at a different type. Test these at a valid concrete
-- instance (all payloads Int) so a type error cannot masquerade as a proof hit.
-- Only transform the one-line signatures; keep every executable body verbatim.
private def intInstance (src : String) : String :=
  let lines := (src.splitOn "\n").map fun line => Id.run do
    let [fn, ty] := line.splitOn " : " | return line
    let spaced := (((ty.replace "linear " "").replace "(" "( ").replace ")" " )").replace "&" "& "
    let parts := (spaced.splitOn " ").map fun w => if ["e1", "e2", "a", "b", "e"].contains w then "Int" else w
    return fn ++ " : " ++ (String.intercalate " " parts).replace "& " "&"
  String.intercalate "\n" lines ++ r#"
constant : Int -> Int
constant _ = 42

fallbackValue : Unit -> Int
fallbackValue _ = 42

present : Int -> Maybe Int
present _ = Just 42

absent : Unit -> Maybe Int
absent _ = Nothing

succeed : Int -> Result Int Int
succeed _ = Ok 42

reject : &Int -> Bool
reject _ = False
"#

/-- Instantiate the actual law with closed constructor and callback witnesses.
    Prove that its premises hold and its conclusion implies False. No solver
    result, or mere failure of the original tactic, is a counterexample. -/
private def refute (thy : HolTheory) (goal : HolTerm) : Except String Unit := do
  let (vars, body) := peelForalls 8 goal
  let values <- vars.mapM fun (v, ty) => do
    let term <- match ty with
      | .int => pure (.intLit (if v == "d" then 42 else 7))
      | .adt "Maybe" [.int] => pure (.ctorApp "Maybe" "Just" [.intLit 7] ty)
      | .arrow .. => do
        let some fn := thy.defs.find? (fun d =>
          ["constant", "fallbackValue", "present", "absent", "succeed", "reject"].contains d.name &&
          d.params.foldr (fun (_, t) acc => HolTy.arrow t acc) d.retTy == ty)
          | throw s!"no callback witness for {ty.render}"
        pure (.const fn.name ty)
      | _ => throw s!"no witness for {v}"
    return (v, term)
  let (guards, conclusion) := peelImps 8 (<- substManyChecked 1024 values body)
  let claim := guards.foldr HolTerm.and (.imp conclusion (.boolLit false))
  unless (<- freeVarNamesChecked 1024 claim).isEmpty && (<- holTermWellTyped (some thy) claim) == .bool do
    throw "expected a closed witness"
  let th <- tacticGrind thy (thy.defs.map (·.name)) [] [] claim
  unless th.hyps.isEmpty && alphaEq 1024 th.concl claim do throw "witness did not close"

private def expectRejected (c : Corpus) (name source script : String) : IO Unit := do
  discard <| strict c.xy c.hol source c.contracts
  match checkProject [(c.xy, source)] [(c.xy, c.hol, script)] false [c.xy] with
  | .error msg => check (msg.contains s!"theorem `{name}`:") s!"wrong failure for {name}: {msg}"
  | .ok _ => throw <| IO.userError s!"{c.name}.{name} accepted mutant"

private def testMutants (c : Corpus) (bugs : List Mutation) : IO Unit := do
  let src := intInstance c.source
  for (fn, old, replacement, name) in bugs do
    let law <- c.requireLaw name
    let some t := c.targets.find? (·.name == name) | throw <| IO.userError s!"missing target {name}"
    -- These faults typecheck even at the original polymorphic signature.
    if ["isJust", "isNothing", "isOk", "isErr", "unwrapOr", "filter"].contains fn then
      expectRejected c name (<- mutate c.source fn old replacement) (c.contracts ++ law.statement ++ law.proof)
    let goal <- IO.ofExcept (substTermTyChecked 1024 [("a", .int), ("b", .int), ("e", .int), ("d", .int)] t.goal)
    let header := c.contracts ++ s!"theorem {name} : {goal.render}\n"
    let [concrete] <- IO.ofExcept (collectProjectHammerTargets [(c.xy, src)] [(c.xy, c.hol, header ++ "by hammer\n")])
      | throw <| IO.userError s!"missing concrete goal {name}"
    check (alphaEq 1024 goal concrete.goal) s!"changed statement for {name}"
    -- Rediscover at the actual field types, including typed induction binders.
    let some (proof, _) := planHammerProof concrete | throw <| IO.userError s!"no concrete proof of {name}"
    let script := header ++ proof.render ++ "\n"
    discard <| IO.ofExcept (verifyModulesWithProof [(c.xy, src)] c.hol script false)
    let changed <- mutate src fn old replacement
    expectRejected c name changed script
    let exported <- IO.ofExcept ((exportModulesToHol [(c.xy, changed)]).mapError (·.message))
    if let .error msg := refute exported.theory goal then
      throw <| IO.userError s!"{c.name}.{name}: failed to verify witness: {msg}"
  IO.println s!"{c.name}: {bugs.length} trap-safe mutations rejected with checked counterexamples at Int"

def run : IO Unit := do
  let m <- loadCorpus "Maybe"
  let r <- loadCorpus "Result"
  testSyntax m
  testClient m r
  for (c, names, bugs) in [(m, maybeLaws, maybeBugs), (r, resultLaws, resultBugs)] do
    for name in names do discard <| c.requireLaw name
    testPrintedGoals c
    testSmt c
    testMutants c bugs
    runBenchmark c

end Xylem.Tests.AdtProofs
