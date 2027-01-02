import Xylem.Core.Span
import Xylem.Core.Layer
import Xylem.Core.Int64
import Xylem.Core.Manifest
import Xylem.Core.Compile
import Xylem.Pure.Diag
import Xylem.Pure.LlvmSmoke
import Xylem.Pure.LlvmEmit
import Xylem.Pure.SmtExport
import Xylem.Pure.TptpExport
import Xylem.Shell.Toolchain
import Xylem.Shell.Hammer
import Tests.LocalLoops
import Tests.Ownership
import Tests.RecordUpdate
import Tests.Numbers
import Tests.SlotMap
import Tests.Arena
import Tests.Identity
import Tests.Generics
import Tests.Strict
import Tests.Formatting
import Tests.Coverage
import Tests.ProofGate
import Tests.CheckSession
import Tests.HolEntry
import Tests.Hammer
import Tests.HammerPlan
import Tests.IntProofs
import Tests.AdtProofs
import Tests.ArrayProofs
import Tests.Streaming
import Tests.SessionEngine
import Tests.GameProofs
import Tests.StringProofs
import Tests.PathProofs
import Tests.BytesProofs
import Tests.AudioProofs
import Tests.MathProofs
import Tests.Sha256Proofs
import Tests.RandProofs
import Tests.ImageProofs
import Tests.DateProofs
import Tests.ArgsProofs
import Tests.HashMapProofs
import Tests.UuidProofs
import Tests.Base64Proofs

open Xylem.Core
open Xylem.Pure
open Xylem.Shell

private def expect (label : String) (cond : Bool) : IO Unit := do
  if !cond then
    throw <| IO.userError s!"FAIL: {label}"

private def containsSubstr (haystack needle : String) : Bool :=
  (haystack.splitOn needle).length > 1

private def leakEnv : Array (String × Option String) :=
  #[("XYLEM_CHECK_LEAKS", some "1")]

private def testUnitCore : IO Unit := do
  let p1 : Pos := { offset := 0, line := 1, col := 1 }
  let p2 : Pos := { offset := 10, line := 1, col := 11 }
  let merged := Span.merge (Span.point p1) (Span.point p2)
  expect "span merge start" (merged.startPos == p1)
  expect "span merge end" (merged.endPos == p2)
  expect "core imports core" (Layer.canImport .core .core)
  expect "core forbids format" (!(Layer.canImport .core .format))
  expect "format imports core" (Layer.canImport .format .core)
  expect "format forbids shell" (!(Layer.canImport .format .shell))
  expect "shell imports ffi" (Layer.canImport .shell .ffi)
  expect "ffi forbids core" (!(Layer.canImport .ffi .core))
  expect "ffi forbids ffi" (!(Layer.canImport .ffi .ffi))
  let d : Diag := { severity := .error, file := "demo.xy", span := merged, message := "boom" }
  expect "diag format" (d.format == "demo.xy:1:1: error: boom")

  -- Int64 Euclidean & overflow boundaries
  expect "ediv -7 / 2 == -4" (i64EDiv (-7) 2 == .ok (-4))
  expect "emod -7 % 2 == 1" (i64EMod (-7) 2 == .ok 1)
  expect "ediv -7 / -2 == 4" (i64EDiv (-7) (-2) == .ok 4)
  expect "emod -7 % -2 == 1" (i64EMod (-7) (-2) == .ok 1)
  expect "emod -1 % 10 == 9" (i64EMod (-1) 10 == .ok 9)
  expect "ediv -1 / i64Min == 1" (i64EDiv (-1) i64Min == .ok 1)
  expect "emod -1 % i64Min == i64Max" (i64EMod (-1) i64Min == .ok i64Max)
  expect "ediv i64Min / -1 traps" (i64EDiv i64Min (-1) == .trap .intOverflow)
  expect "emod i64Min % -1 traps" (i64EMod i64Min (-1) == .trap .intOverflow)
  expect "ediv 1 / 0 traps" (i64EDiv 1 0 == .trap .divByZero)
  expect "add i64Max + 1 traps" (i64Add i64Max 1 == .trap .intOverflow)
  expect "neg i64Min traps" (i64Neg i64Min == .trap .intOverflow)

  -- HOL kernel primitive soundness checks (C3-1-1 .. C3-1-8, C3-1-19)
  expect "C3-1-1 var vs const key distinct"
    (match holTermKeyChecked 1024 (.var "c" .int), holTermKeyChecked 1024 (.const "c" .int) with
     | .ok k1, .ok k2 => k1 != k2 | _, _ => false)
  expect "C3-1-1 add vs var key distinct"
    (match holTermKeyChecked 1024 (.add (.var "a" .int) (.var "b" .int)), holTermKeyChecked 1024 (.var "(a + b)" .int) with
     | .ok k1, .ok k2 => k1 != k2 | _, _ => false)
  let badBoxThy : HolTheory :=
    { adts := [{ name := "Box", typeParams := [], ctors := [{ name := "Box", fieldTys := [.int] }] }]
    , defs := [] }
  let illMatch := HolTerm.matchCtor
    (.ctorApp "Box" "Box" [.boolLit true] (.adt "Box" []))
    "Box" [("Box", [("x", .int)], .var "x" .int)] .int
  expect "C3-1-2 matchReduce rejects ill-typed ctor arg"
    (match Thm.matchReduce badBoxThy illMatch with | .error _ => true | .ok _ => false)
  let rec nestNot (n : Nat) (t : HolTerm) : HolTerm :=
    match n with | 0 => t | k + 1 => .not (nestNot k t)
  let deepForall := HolTerm.forall "x" .bool (nestNot 1030 (.var "x" .bool))
  expect "C3-1-3 forallElim rejects depth-exceeded substitution"
    (match Thm.assume deepForall with
     | .error _ => true
     | .ok th => match Thm.forallElim (.boolLit true) th with | .error _ => true | .ok _ => false)
  let deepNotX := nestNot 1030 (.var "x" .bool)
  let eqXY := match Thm.assume (.eq (.var "x" .bool) (.var "y" .bool)) with | .ok t => t | .error _ => Thm.truthIntro
  expect "C3-1-4 rewriteTerm rejects depth-exceeded congruence"
    (match Thm.rewriteTerm eqXY deepNotX (nestNot 1030 (.var "y" .bool)) with | .error _ => true | .ok _ => false)
  let hugeInt : Int := 10 ^ 400
  expect "C3-1-6 arithDecide rejects Float.fromInt outside i64"
    (match Thm.arithDecide [] (.isFinite (.floatFromInt (.intLit hugeInt))) with | .error _ => true | .ok _ => false)
  expect "C3-1-6 arithDecide accepts Float.fromInt inside i64"
    (match Thm.arithDecide [] (.isFinite (.floatFromInt (.intLit 42))) with | .ok _ => true | .error _ => false)
  expect "C3-1-7 alphaEq compares float value not raw string"
    (match alphaEqChecked 1024 (.floatLit "1.0" 1.0) (.floatLit "1.0" 2.0) with | .ok false => true | _ => false)
  expect "C3-1-7 alphaEq treats -0.0 == 0.0"
    (match alphaEqChecked 1024 (.floatLit "-0.0" (-0.0)) (.floatLit "0.0" 0.0) with | .ok true => true | _ => false)
  expect "C3-1-7 refl rejects NaN floatLit"
    (match Thm.refl (.floatLit "NaN" (0.0 / 0.0)) with | .error _ => true | .ok _ => false)
  expect "C3-1-7 refl rejects Inf floatLit"
    (match Thm.refl (.floatLit "Inf" (1.0 / 0.0)) with | .error _ => true | .ok _ => false)
  let mixedVarOk :=
    match Thm.assume (.eq (.var "x" .int) (.var "x" .int)), Thm.assume (.eq (.var "x" .bool) (.var "x" .bool)) with
    | .ok t1, .ok t2 =>
      match Thm.conjIntro t1 t2 with | .error _ => true | .ok _ => false
    | _, _ => false
  expect "C3-1-8 conjIntro rejects mixed-type free var x" mixedVarOk
  let negAdtThy : HolTheory :=
    { adts := [{ name := "Bad", typeParams := []
               , ctors := [{ name := "Mk", fieldTys := [.arrow (.adt "Bad" []) .int] }] }]
    , defs := [] }
  expect "C3-1-19 adtInduction rejects non-strictly-positive ADT"
    (match Thm.adtInduction negAdtThy "Bad" [] "b" (.boolLit true) []
        [("Mk", [("f", .arrow (.adt "Bad" []) .int)], Thm.truthIntro)] with
     | .error _ => true | .ok _ => false)

  -- REG1-3: HOL kernel rejects indirect parameterized & mutual non-strictly-positive ADTs
  let indNegThy : HolTheory :=
    { adts :=
        [ { name := "Neg", typeParams := ["a"]
          , ctors := [{ name := "MkNeg", fieldTys := [.arrow (.tvar "a") .int] }] }
        , { name := "Bad", typeParams := []
          , ctors := [{ name := "MkBad", fieldTys := [.adt "Neg" [.adt "Bad" []]] }] }
        ]
    , defs := [] }
  expect "REG1-3 adtInduction rejects indirect negative ADT"
    (match Thm.adtInduction indNegThy "Bad" [] "b" (.boolLit true) []
        [("MkBad", [("f", .adt "Neg" [.adt "Bad" []])], Thm.truthIntro)] with
     | .error msg => containsSubstr msg "not strictly positive"
     | .ok _ => false)
  let mutNegThy : HolTheory :=
    { adts :=
        [ { name := "A", typeParams := []
          , ctors := [{ name := "MkA", fieldTys := [.arrow (.adt "B" []) .bool] }] }
        , { name := "B", typeParams := []
          , ctors := [{ name := "MkB", fieldTys := [.adt "A" []] }] }
        ]
    , defs := [] }
  expect "REG1-3 adtInduction rejects mutual negative ADT"
    (match Thm.adtInduction mutNegThy "A" [] "a" (.boolLit true) []
        [("MkA", [("f", .arrow (.adt "B" []) .bool)], Thm.truthIntro)] with
     | .error msg => containsSubstr msg "not strictly positive"
     | .ok _ => false)

  -- REG2A-1: 64-deep tuple-wrapped mutual negative ADT MUST fail closed in Thm.adtInduction!
  let rec nestHolTuple (n : Nat) (t : HolTy) : HolTy :=
    match n with | 0 => t | k + 1 => .tuple [nestHolTuple k t]
  let deepMutNegThy : HolTheory :=
    { adts :=
        [ { name := "A", typeParams := []
          , ctors := [{ name := "MkA", fieldTys := [nestHolTuple 64 (.adt "B" [])] }] }
        , { name := "B", typeParams := []
          , ctors := [{ name := "MkB", fieldTys := [.arrow (.adt "A" []) .bool] }] }
        ]
    , defs := [] }
  expect "REG2A-1 adtInduction rejects 64-deep tuple-nested mutual negative ADT"
    (match Thm.adtInduction deepMutNegThy "B" [] "b" (.boolLit true) []
        [("MkB", [("f", .arrow (.adt "A" []) .bool)], Thm.truthIntro)] with
     | .error msg => containsSubstr msg "not strictly positive"
     | .ok _ => false)

  -- REG1-6 / REG2A-4: instFieldTyChecked ownership fails closed on types nested beyond its depth limit (256)
  let rec nestInferTuple (n : Nat) (t : InferTy) : InferTy :=
    match n with | 0 => t | k + 1 => .tuple [nestInferTuple k t]
  let dummySpan : Span := Span.point { offset := 0, line := 1, col := 1 }
  let deepOwnMod : TModule :=
    { file := "DeepOwn.xy", layer := .core, name := "DeepOwn", exports := []
    , adts := []
    , records :=
        [{ name := "DeepRec", displayName := "DeepRec", isLinear := false
         , lifetimeParams := [], typeParams := [0]
         , fields := [("f", nestInferTuple 300 (.tVar 0))]
         , hasEq := false, hasOrd := false }]
    , functions :=
        [{ name := "getF", displayName := "getF", isPartial := false
         , quantVars := [], linearVars := [], eqVars := []
         , params := [(.var "r" (.con "DeepRec" [] [.int]) dummySpan, .con "DeepRec" [] [.int])]
         , retTy := nestInferTuple 300 .int
         , body := .fieldAccess (.localVar "r" (.con "DeepRec" [] [.int]) dummySpan)
             false "DeepRec" [.int] "f" 0 (nestInferTuple 300 .int) dummySpan
         , span := dummySpan }]
    , foreigns := [], subst := [] }
  expect "REG1-6 checkModuleOwnership fails closed on depth-300 field type instantiation"
    (match checkModuleOwnership deepOwnMod with
     | .error err => containsSubstr err.message "exceeded maximum type depth"
     | .ok _ => false)

  -- REG2-4 / REG2B-6: emitLlvmModule fails closed on unused foreign, deep unboxed record field,
  -- direct unknown ADT in record field, and `.adt "Same"` vs `.record "Same"` namespace collision
  let badForeignProg : CoreProgram :=
    { layer := .shell, moduleName := "BadForeign", exports := []
    , adts := [], records := []
    , foreigns := [{ cSymbol := "c_f", paramTys := [.adt "NoSuchAdt"], retTy := .int }]
    , functions := [{ name := "main", params := [], retTy := .int, body := .atom (.intLit 0), isCompilerGenerated := false }]
    , closures := [] }
  expect "REG2-4 emitLlvmModule rejects unused foreign with unknown ADT"
    (match emitLlvmModule badForeignProg with
     | .error msg => containsSubstr msg "unknown monomorphic ADT"
     | .ok _ => false)
  let deepWrappers : List MonoAdt :=
    (List.range 34).map fun i =>
      let inner : Ty := if i == 33 then .int else .adt s!"W{i + 1}"
      { monoName := s!"W{i}", baseName := s!"W{i}", repr := .unboxedWrapper inner
      , ctors := [{ name := s!"MkW{i}", tag := 0, fields := [inner] }] }
  let badRecWrapProg : CoreProgram :=
    { layer := .core, moduleName := "DeepWrapRec", exports := []
    , adts := deepWrappers
    , records := [{ monoName := "Holder", baseName := "Holder", fields := [("w", .adt "W0")] }]
    , foreigns := []
    , functions := [{ name := "useHolder", params := [("h", .record "Holder")], retTy := .int, body := .atom (.intLit 0), isCompilerGenerated := false }]
    , closures := [] }
  expect "REG2-4 emitLlvmModule rejects deep unboxed wrapper chain inside record field"
    (match emitLlvmModule badRecWrapProg with
     | .error msg => containsSubstr msg "unboxed/borrow type depth limit (32)"
     | .ok _ => false)
  -- REG2B-6 / REG3B-3: Discriminating `.adt "Same"` vs `.record "Same"` namespace test in `unboxVisited`:
  -- `.adt "Same"` wrapping `.record "Same"` (with field `x : Int`) must NOT falsely trigger cycle detection
  -- (which would happen if `"adt:Same"` and `"rec:Same"` collided in `unboxVisited`), while an actual
  -- mutual cycle `.adt "Same" -> .record "Same" -> .adt "Same"` must be rejected.
  let sameNameNsProg : CoreProgram :=
    { layer := .core, moduleName := "SameNs", exports := []
    , adts := [{ monoName := "Same", baseName := "Same", repr := .unboxedTagged
               , ctors := [{ name := "MkSame", tag := 0, fields := [.record "Same"] }] }]
    , records := [{ monoName := "Same", baseName := "Same", fields := [("x", .int)] }]
    , foreigns := []
    , functions := [{ name := "f", params := [("x", .adt "Same")], retTy := .int, body := .atom (.intLit 0), isCompilerGenerated := false }]
    , closures := [] }
  expect "REG2B-6 emitLlvmModule distinguishes .adt and .record namespaces in unboxVisited"
    (match emitLlvmModule sameNameNsProg with
     | .ok _ => true
     | .error _ => false)
  let sameNameCycleProg : CoreProgram :=
    { layer := .core, moduleName := "SameNsCycle", exports := []
    , adts := [{ monoName := "Same", baseName := "Same", repr := .unboxedTagged
               , ctors := [{ name := "MkSame", tag := 0, fields := [.record "Same"] }] }]
    , records := [{ monoName := "Same", baseName := "Same", fields := [("x", .adt "Same")] }]
    , foreigns := []
    , functions := [{ name := "f", params := [("x", .adt "Same")], retTy := .int, body := .atom (.intLit 0), isCompilerGenerated := false }]
    , closures := [] }
  expect "REG2B-6b emitLlvmModule rejects mutual .adt/.record unboxed cycle"
    (match emitLlvmModule sameNameCycleProg with
     | .error msg => containsSubstr msg "cyclic unboxed"
     | .ok _ => false)

  -- REG2-3 / REG2B-5: Truly discriminating Lexer float exponent saturation test
  -- Pre-fix (`f7fb505` fixed cap 1000000) saturated `20000000` -> `1000001`, yielding finite `0.00001`!
  let hugeFracSat := "0." ++ String.ofList (List.replicate 1000005 '0') ++ "1e20000000"
  expect "REG2-3 lex rejects 1000005-zero fraction with 20000000 exponent (no premature saturation)"
    (match lex hugeFracSat with
     | .error err => containsSubstr err.message "is not finite"
     | .ok _ => false)
  let exactBalancedFloat := "0." ++ String.ofList (List.replicate 500 '0') ++ "1e501"
  expect "REG2-3 lex accepts exact balanced subnormal-fraction + large-exponent float as 1.0"
    (match lex exactBalancedFloat with
     | .ok (tok :: _) =>
       match tok.kind with
       | .floatLit _ f => f == 1.0
       | _ => false
     | _ => false)

  -- Group 2 lowering soundness regressions:
  -- 1. `mangleTy` must NEVER truncate/collide on nested types of depth >= 48 (resolveConcreteTy allows 64!)
  let rec nestTyArray (n : Nat) (t : Ty) : Ty :=
    match n with | 0 => t | k + 1 => .array (nestTyArray k t)
  expect "G2-1 mangleTy does not collide on depth-48 nested types"
    (mangleTy (nestTyArray 48 .int) != mangleTy (nestTyArray 48 .string) &&
     mangleInst "id" [nestTyArray 48 .int] != mangleInst "id" [nestTyArray 48 .string])

  -- 2. `lowerPlaceBorrowed` must fail closed (never silently fall back to owned `toAtom`) on depth > 64
  let rec nestTBorrow (n : Nat) (e : TExpr) : TExpr :=
    match n with | 0 => e | k + 1 => .borrow (nestTBorrow k e) (.borrow "a" .string) dummySpan
  let emptyPctx : ProgramCtx :=
    { entryLayer := .core, entryModuleName := "Test", entryExports := []
    , adts := [], records := [], functions := [], foreigns := [] }
  let emptyMono : MonoState :=
    { nextTemp := 0, nextClosure := 0, adts := [], records := [], functions := [], closures := []
    , doneFns := [], activeFns := [], doneTypes := [], activeTypes := [], doneEqs := [], doneCmps := [] }
  let deepCopyExpr : TExpr :=
    .copyExpr (nestTBorrow 64 (.localVar "x" .string dummySpan)) true .string dummySpan
  expect "G2-2 lowerPlaceBorrowed fails closed on depth-64 nested borrow chain"
    (match lowerExpr 128 emptyPctx [] [] [("x", "u_x_0", .string)] deepCopyExpr emptyMono with
     | .error err => containsSubstr err.message "borrow place nesting depth limit exceeded"
     | .ok _ => false)

  -- Group 3 frontend fail-closed regressions:
  -- 1. `classifyOwnership` must fail closed to `.linear` on unknown nominal types (never silently `.affine`).
  expect "G3-1 classifyOwnership fails closed to .linear on unknown nominal type"
    (classifyOwnership { adts := [], records := [] } [] [] (.con "MissingLinear" [] []) == .linear)

  -- 2. The ownership checker must refuse unknown nominal types: it cannot know which borrows they hold,
  --    whether the value is built locally or arrives as a parameter.
  let unkBorrowTy : InferTy := .con "MissingBorrowWrapper" [] []
  let unkBorrowFn : TFn :=
    { name := "leak_unknown", displayName := "leak_unknown", isPartial := false
    , params := [(.var "x" .string dummySpan, .string)]
    , retTy := unkBorrowTy, quantVars := [], linearVars := [], eqVars := [], decreases := none
    , body :=
        .letIn
          [{ pat := .var "w" unkBorrowTy dummySpan
           , patTy := unkBorrowTy
           , rhs := .ctorVal "Mk" "MissingBorrowWrapper" []
                      [.borrow (.localVar "x" .string dummySpan) (.borrow "a" .string) dummySpan]
                      unkBorrowTy dummySpan }]
          (.localVar "w" unkBorrowTy dummySpan)
          unkBorrowTy dummySpan
    , span := dummySpan }
  let unkBorrowMod : TModule :=
    { name := "Test", file := "Test.xy", layer := .core, exports := []
    , adts := [], records := [], functions := [unkBorrowFn], foreigns := [], subst := [] }
  let unkParamFn : TFn :=
    { unkBorrowFn with
      name := "pass_unknown", displayName := "pass_unknown"
      params := [(.var "w" unkBorrowTy dummySpan, unkBorrowTy)], body := .localVar "w" unkBorrowTy dummySpan }
  for (label, fn) in [("built locally", unkBorrowFn), ("passed as a parameter", unkParamFn)] do
    expect s!"G3-2 checkModuleOwnership fails closed on an unknown nominal type {label}"
      (match checkModuleOwnership { unkBorrowMod with functions := [fn] } with
       | .error err => containsSubstr err.message "unknown nominal type `MissingBorrowWrapper`"
       | .ok () => false)

/-- Add the `Std.*` source files a program imports, explicitly or through the prelude, but does not list. -/
private partial def withStdSources (files : List (String × String)) : IO (List (String × String)) := do
  let mods := files.filterMap fun (_, src) => (parseModule src).toOption
  let missing? := (mods.flatMap (·.imports)).find? fun imp =>
    imp.moduleName.startsWith "Std." && (findBuiltinModule? imp.moduleName).all (·.hasLibrary) && !mods.any (·.name == imp.moduleName)
  match missing? with
  | none => return files
  | some imp =>
    let path := s!"std/{imp.moduleName.replace "." "/"}.xy"
    withStdSources (files ++ [(path, <- IO.FS.readFile path)])

private def assertReject (name : String) (src : String) (expectedSubstr : String) : IO Unit := do
  match compileModulesToCore (<- withStdSources [("<input>", src)]) with
  | .ok _ =>
    throw <| IO.userError s!"FAIL [{name}]: expected compile error containing `{expectedSubstr}`, but succeeded"
  | .error e =>
    if !containsSubstr e.message expectedSubstr then
      throw <| IO.userError s!"FAIL [{name}]: expected error containing `{expectedSubstr}`, got:\n  {e.message}"

private def assertRejectModules (name : String) (files : List (String × String))
    (expectedSubstr : String) : IO Unit := do
  match compileModulesToCore (<- withStdSources files) with
  | .ok _ =>
    throw <| IO.userError s!"FAIL [{name}]: expected compile error containing `{expectedSubstr}`, but succeeded"
  | .error e =>
    if !containsSubstr e.message expectedSubstr then
      throw <| IO.userError s!"FAIL [{name}]: expected error containing `{expectedSubstr}`, got:\n  {e.message}"

/-- Count of differential cases this process ran, reported so shard totals can be checked. -/
initialize differentialCasesRun : IO.Ref Nat <- IO.mkRef 0

/-- `XYLEM_TEST_SHARD=i/n` keeps every n-th differential case, starting at the i-th (0-based). Cases
    are independent, so running all n shards in parallel covers exactly the unsharded suite. -/
initialize differentialCaseIndex : IO.Ref Nat <- IO.mkRef 0

private def inShard : IO Bool := do
  let idx <- differentialCaseIndex.modifyGet (fun i => (i, i + 1))
  let selected <-
    match (<- IO.getEnv "XYLEM_TEST_SHARD").map (·.splitOn "/") with
    | none => pure true
    | some [i, n] =>
      match i.toNat?, n.toNat? with
      | some i, some n =>
        if n == 0 || i >= n then throw <| IO.userError s!"invalid XYLEM_TEST_SHARD `{i}/{n}`"
        pure (idx % n == i)
      | _, _ => throw <| IO.userError "invalid XYLEM_TEST_SHARD (expected `i/n`)"
    | some _ => throw <| IO.userError "invalid XYLEM_TEST_SHARD (expected `i/n`)"
  if selected then differentialCasesRun.modify (· + 1)
  return selected

private def runDifferentialModules (tc : Toolchain) (name : String)
    (files : List (String × String)) (expectedEval : EvalResult) : IO Unit := do
  if !(<- inShard) then return ()
  let files <- withStdSources files
  let prog <-
    match compileModulesToCore files with
    | .ok p => pure p
    | .error e =>
      throw <| IO.userError s!"FAIL [{name}]: unexpected compile error at {e.file}:{e.span.startPos.line}:{e.span.startPos.col}: {e.message}"

  let evalRes := evalMain prog
  if evalRes != expectedEval then
    throw <| IO.userError s!"FAIL [{name}]: Core Eval returned {repr evalRes}, expected {repr expectedEval}"

  let outDir : System.FilePath := "out/m3_diff"
  IO.FS.createDirAll outDir
  let llPath := outDir / s!"{name}.ll"
  let rtPath : System.FilePath := "runtime/xylem_rt.c"
  let ll <-
    match emitLlvmModule prog true with
    | .ok s => pure s
    | .error err => throw <| IO.userError s!"FAIL [{name}]: emitLlvmModule failed: {err}"
  IO.FS.writeFile llPath ll

  match <- verifyLlvmIr tc llPath with
  | .ok () => pure ()
  | .error err => throw <| IO.userError s!"FAIL [{name}]: opt verify failed:\n{err}"

  let modes : List (String × Array String) :=
    [ ("O3", #["-O3"])
    , ("asan", #["-O1", "-g", "-fsanitize=address,undefined", "-fno-omit-frame-pointer"])
    ]

  for (modeName, flags) in modes do
    let binPath := outDir / s!"{name}_{modeName}"
    match <- compileLlvmIr tc llPath [rtPath] binPath flags with
    | .ok () => pure ()
    | .error err => throw <| IO.userError s!"FAIL [{name}/{modeName}]: clang failed:\n{err}"

    let runOut <- IO.Process.output { cmd := binPath.toString, args := #[], env := leakEnv }
    match evalRes with
    | .ok val =>
      let expectedStdout := s!"{val.render}\n"
      if runOut.exitCode != 0 then
        throw <| IO.userError s!"FAIL [{name}/{modeName}]: expected exit 0, got {runOut.exitCode}\nstderr: {runOut.stderr}"
      if runOut.stdout != expectedStdout then
        throw <| IO.userError s!"FAIL [{name}/{modeName}]: stdout mismatch: got `{runOut.stdout}`, expected `{expectedStdout}`"
    | .trap reason =>
      if runOut.exitCode == 0 then
        throw <| IO.userError s!"FAIL [{name}/{modeName}]: expected non-zero trap exit, got 0 (stdout: `{runOut.stdout}`)"
      let expectedTrap := s!"xylem trap: {reason.message}"
      if !containsSubstr runOut.stderr expectedTrap then
        throw <| IO.userError s!"FAIL [{name}/{modeName}]: stderr mismatch: expected `{expectedTrap}`, got `{runOut.stderr}`"
    | other =>
      throw <| IO.userError s!"FAIL [{name}]: unexpected eval outcome {repr other}"

private def runDifferentialCase (tc : Toolchain) (name : String) (src : String)
    (expectedEval : EvalResult) : IO Unit :=
  runDifferentialModules tc name [("<input>", src)] expectedEval

private def runNativeCase (tc : Toolchain) (name : String) (files : List (String × String))
    (cShims : List System.FilePath) (expectedStdout : String) : IO Unit := do
  let files <- withStdSources files
  let prog <-
    match compileModulesToCore files with
    | .ok p => pure p
    | .error e =>
      throw <| IO.userError s!"FAIL [{name}]: unexpected compile error at {e.file}:{e.span.startPos.line}:{e.span.startPos.col}: {e.message}"

  let outDir : System.FilePath := "out/m3_native"
  IO.FS.createDirAll outDir
  let llPath := outDir / s!"{name}.ll"
  let rtPath : System.FilePath := "runtime/xylem_rt.c"
  let ll <-
    match emitLlvmModule prog true with
    | .ok s => pure s
    | .error err => throw <| IO.userError s!"FAIL [{name}]: emitLlvmModule failed: {err}"
  IO.FS.writeFile llPath ll

  match <- verifyLlvmIr tc llPath with
  | .ok () => pure ()
  | .error err => throw <| IO.userError s!"FAIL [{name}]: opt verify failed:\n{err}"

  let modes : List (String × Array String) :=
    [ ("O3", #["-O3"])
    , ("asan", #["-O1", "-g", "-fsanitize=address,undefined", "-fno-omit-frame-pointer"])
    ]

  for (modeName, flags) in modes do
    let binPath := outDir / s!"{name}_{modeName}"
    match <- compileLlvmIr tc llPath (rtPath :: cShims) binPath flags with
    | .ok () => pure ()
    | .error err => throw <| IO.userError s!"FAIL [{name}/{modeName}]: clang failed:\n{err}"

    let runOut <- IO.Process.output { cmd := binPath.toString, args := #[], env := leakEnv }
    if runOut.exitCode != 0 then
      throw <| IO.userError s!"FAIL [{name}/{modeName}]: expected exit 0, got {runOut.exitCode}\nstderr: {runOut.stderr}"
    if runOut.stdout != expectedStdout then
      throw <| IO.userError s!"FAIL [{name}/{modeName}]: stdout mismatch: got `{runOut.stdout}`, expected `{expectedStdout}`"

private def runNativeCaseWithStdin (tc : Toolchain) (name : String) (files : List (String × String))
    (cShims : List System.FilePath) (stdinBytes : ByteArray) (expectedStdout : String) : IO Unit := do
  let files <- withStdSources files
  let prog <-
    match compileModulesToCore files with
    | .ok p => pure p
    | .error e =>
      throw <| IO.userError s!"FAIL [{name}]: unexpected compile error at {e.file}:{e.span.startPos.line}:{e.span.startPos.col}: {e.message}"
  let outDir : System.FilePath := "out/m3_native"
  IO.FS.createDirAll outDir
  let llPath := outDir / s!"{name}.ll"
  let rtPath : System.FilePath := "runtime/xylem_rt.c"
  let ll <-
    match emitLlvmModule prog true with
    | .ok s => pure s
    | .error err => throw <| IO.userError s!"FAIL [{name}]: emitLlvmModule failed: {err}"
  IO.FS.writeFile llPath ll
  match <- verifyLlvmIr tc llPath with
  | .ok () => pure ()
  | .error err => throw <| IO.userError s!"FAIL [{name}]: opt verify failed:\n{err}"
  let modes : List (String × Array String) :=
    [ ("O3", #["-O3"])
    , ("asan", #["-O1", "-g", "-fsanitize=address,undefined", "-fno-omit-frame-pointer"])
    ]
  for (modeName, flags) in modes do
    let binPath := outDir / s!"{name}_{modeName}"
    match <- compileLlvmIr tc llPath (rtPath :: cShims) binPath flags with
    | .ok () => pure ()
    | .error err => throw <| IO.userError s!"FAIL [{name}/{modeName}]: clang failed:\n{err}"
    let child <- IO.Process.spawn {
      cmd := binPath.toString
      args := #[]
      env := leakEnv
      stdin := .piped
      stdout := .piped
      stderr := .piped
    }
    let child <- do
      let (stdinHandle, child') <- child.takeStdin
      stdinHandle.write stdinBytes
      stdinHandle.flush
      pure child'
    let stdoutTask <- IO.asTask child.stdout.readToEnd Task.Priority.dedicated
    let stderrStr <- child.stderr.readToEnd
    let exitCode <- child.wait
    let stdoutStr <- IO.ofExcept stdoutTask.get
    if exitCode != 0 then
      throw <| IO.userError s!"FAIL [{name}/{modeName}]: expected exit 0, got {exitCode}\nstderr: {stderrStr}"
    if stdoutStr != expectedStdout then
      throw <| IO.userError s!"FAIL [{name}/{modeName}]: stdout mismatch: got `{stdoutStr}`, expected `{expectedStdout}`"

private def testZeroCostRepresentations : IO Unit := do
  -- 1. Single-constructor single-field non-linear ADT -> bare `i64`, zero `xylem_alloc`
  let srcNodeId :=
    "core module Unboxed exposing (main)\n\n" ++
    "data NodeId = NodeId Int deriving (Eq, Ord)\n\n" ++
    "addId : NodeId -> NodeId -> NodeId\n" ++
    "addId (NodeId a) (NodeId b) = NodeId (a + b)\n\n" ++
    "main : Int\n" ++
    "main =\n" ++
    "  let NodeId res = addId (NodeId 19) (NodeId 23)\n" ++
    "  in res\n"
  let prog <-
    match compileToCore srcNodeId with
    | .ok p => pure p
    | .error e => throw <| IO.userError s!"FAIL [unboxed_check]: {e.message}"
  let ll <-
    match emitLlvmModule prog true with
    | .ok s => pure s
    | .error err => throw <| IO.userError s!"FAIL [unboxed_check]: emitLlvmModule failed: {err}"
  expect "NodeId unboxed signature uses bare i64" (containsSubstr ll "define i64 @xy_fn_Unboxed_M_addId(i64 ")
  expect "NodeId program emits zero xylem_alloc calls" (!(containsSubstr ll "call ptr @xylem_alloc"))

  -- 2. Fieldless enum -> bare `i32`, zero `xylem_alloc`
  let srcEnum :=
    "core module EnumMod exposing (main)\n\n" ++
    "data Color = Red | Green | Blue deriving (Eq, Ord)\n\n" ++
    "toCode : Color -> Int\n" ++
    "toCode c =\n" ++
    "  case c\n" ++
    "    | Red -> 1\n" ++
    "    | Green -> 2\n" ++
    "    | Blue -> 3\n\n" ++
    "main : Int\n" ++
    "main = toCode Green\n"
  let progE <-
    match compileToCore srcEnum with
    | .ok p => pure p
    | .error e => throw <| IO.userError s!"FAIL [enum_check]: {e.message}"
  let llE <-
    match emitLlvmModule progE true with
    | .ok s => pure s
    | .error err => throw <| IO.userError s!"FAIL [enum_check]: emitLlvmModule failed: {err}"
  expect "Color fieldless enum uses bare i32" (containsSubstr llE "define i64 @xy_fn_EnumMod_M_toCode(i32 ")
  expect "Color program emits zero xylem_alloc calls" (!(containsSubstr llE "call ptr @xylem_alloc"))

  -- 3. Stage 5: Unboxed-by-default inline records, tuples, non-recursive ADTs, & bit-packed handles!
  let srcInPlace :=
    "core module InPlace exposing (main, pushZero)\n\n" ++
    "record Point = { x : Int, y : Int }\n" ++
    "record Vertex = { pos : Vec3, uv : Vec2, color : UInt32 }\n\n" ++
    "bumpX : Point -> Point\n" ++
    "bumpX p = { p | x = p.x + 1 }\n\n" ++
    "mkMaybe : Int -> Maybe Int\n" ++
    "mkMaybe n = Just n\n\n" ++
    "idVertex : Vertex -> Vertex\n" ++
    "idVertex v = v\n\n" ++
    "pushZero : Array Int -> Array Int\n" ++
    "pushZero xs = Array.push xs 0\n\n" ++
    "main : Int\n" ++
    "main =\n" ++
    "  let p = bumpX (Point { x = 41, y = 9 })\n" ++
    "      v = idVertex (Vertex { pos = Vec3.new 1.0f32 2.0f32 3.0f32, uv = Vec2.new 0.5f32 0.25f32, color = 0xFFu32 })\n" ++
    "      _vs = [v]\n" ++
    "      _m = mkMaybe p.x\n" ++
    "      xs = pushZero []\n" ++
    "  in p.x + Array.length &xs\n"
  let progIp <-
    match compileToCore srcInPlace with
    | .ok p => pure p
    | .error e => throw <| IO.userError s!"FAIL [inplace_check]: {e.message}"
  let llIp <-
    match emitLlvmModule progIp true with
    | .ok s => pure s
    | .error err => throw <| IO.userError s!"FAIL [inplace_check]: emitLlvmModule failed: {err}"
  expect "Stage 5: Point record compiles inline unboxed to { i64, i64 }"
    (containsSubstr llIp "define { i64, i64 } @xy_fn_InPlace_M_bumpX({ i64, i64 } ")
  expect "Stage 5: Flat primitive Vertex record compiles to C-layout { <3 x float>, <2 x float>, i32 }"
    (containsSubstr llIp "define { <3 x float>, <2 x float>, i32 } @xy_fn_InPlace_M_idVertex({ <3 x float>, <2 x float>, i32 } ")
  expect "Stage 5: Array Vertex stores unboxed { <3 x float>, <2 x float>, i32 } inline with LLVM sizeof stride"
    (containsSubstr llIp "getelementptr { <3 x float>, <2 x float>, i32 }, ptr null, i32 1" &&
     containsSubstr llIp "store { <3 x float>, <2 x float>, i32 } ")
  expect "Stage 5: Maybe Int compiles inline unboxed to { i32, [1 x i64] }"
    (containsSubstr llIp "define { i32, [1 x i64] } @xy_fn_InPlace_M_mkMaybe(i64 ")
  expect "Stage 5: owned Array Int carries ptr noalias"
    (containsSubstr llIp "define ptr @xy_fn_InPlace_M_pushZero(ptr noalias ")
  expect "Stage 5: entire unboxed aggregate program emits ZERO xylem_alloc and ZERO xylem_free calls"
    (!(containsSubstr llIp "call ptr @xylem_alloc") && !(containsSubstr llIp "call void @xylem_free"))

  -- 3b. Stage 5: Bit-packed handle LLVM layouts (8B ArenaId/GcId/CompactSlotId, 16B SlotId)
  let srcHandles :=
    "format module HandleLayout exposing (idA, idG, idS, idC)\n\n" ++
    "import Std.Arena exposing (ArenaId)\nimport Std.SlotMap exposing (SlotId)\nimport Std.CompactSlotMap exposing (CompactSlotId)\nimport Std.GcArena exposing (GcId)\n\nidA : ArenaId Int -> ArenaId Int\nidA h = h\n" ++
    "idG : GcId Int -> GcId Int\nidG h = h\n" ++
    "idS : SlotId Int -> SlotId Int\nidS h = h\n" ++
    "idC : CompactSlotId Int -> CompactSlotId Int\nidC h = h\n"
  let progH <-
    match compileToCore srcHandles with
    | .ok p => pure p
    | .error e => throw <| IO.userError s!"FAIL [handle_layout_check]: {e.message}"
  let llH <-
    match emitLlvmModule progH true with
    | .ok s => pure s
    | .error err => throw <| IO.userError s!"FAIL [handle_layout_check]: emitLlvmModule failed: {err}"
  expect "Stage 5: ArenaId compiles to 8B packed i64"
    (containsSubstr llH "define i64 @xy_fn_HandleLayout_M_idA(i64 ")
  expect "Stage 5: GcId compiles to 8B packed i64"
    (containsSubstr llH "define i64 @xy_fn_HandleLayout_M_idG(i64 ")
  expect "Stage 5: SlotId compiles to 16B { i64, i32, i32 }"
    (containsSubstr llH "define { i64, i32, i32 } @xy_fn_HandleLayout_M_idS({ i64, i32, i32 } ")
  expect "Stage 5: CompactSlotId compiles to 8B packed i64"
    (containsSubstr llH "define i64 @xy_fn_HandleLayout_M_idC(i64 ")

  -- 3c. Stage 5: Deterministic slot retirement on generation overflow (Eval unit test)
  let dummyProg : CoreProgram :=
    { layer := .format, moduleName := "Retire", exports := [], adts := [], records := []
    , foreigns := [], functions := [], closures := [] }
  let dummyStep : EvalStep := fun _ _ _ => .internalError "unused"
  let smMax := Val.slotMap 1 [(Int.ofNat u32Max, some (.int 99))] [] 1
  let sidMax := Val.slotId 1 0 (Int.ofNat u32Max)
  match evalPrimCall dummyProg dummyStep {} .slotMapRemove [smMax, sidMax] (.tuple [.slotMap .int, .adt "Maybe"]) with
  | .ok _ (.tuple [.slotMap 1 [(g', none)] [] 0, .ctor "Maybe" 1 [.int 99]]) =>
    expect "Stage 5: SlotMap retires slot at u32Max without pushing to freelist" (g' == Int.ofNat u32Max)
  | other => throw <| IO.userError s!"FAIL [stage5_slotmap_retire]: unexpected {repr other}"
  let csmMax := Val.compactSlotMap 1 [(16777215, some (.int 77))] [] 1
  let csidMax := Val.compactSlotId 1 0 16777215
  match evalPrimCall dummyProg dummyStep {} .compactSlotMapRemove [csmMax, csidMax] (.tuple [.compactSlotMap .int, .adt "Maybe"]) with
  | .ok _ (.tuple [.compactSlotMap 1 [(g', none)] [] 0, .ctor "Maybe" 1 [.int 77]]) =>
    expect "Stage 5: CompactSlotMap retires slot at 2^24-1 without pushing to freelist" (g' == 16777215)
  | other => throw <| IO.userError s!"FAIL [stage5_cslotmap_retire]: unexpected {repr other}"

  -- 4. Batch 4 LLVM emission invariants (`C4-1-3`, `C4-1-5`, `C4-1-10`, `C4-1-12`, `C4-1-13`)
  expect "runtime byte/bool ABI uses zeroext" (containsSubstr llIp "declare void @xylem_print_byte(i8 zeroext)" &&
    containsSubstr llIp "declare void @xylem_print_bool(i1 zeroext)" &&
    containsSubstr llIp "declare zeroext i8 @xylem_str_byte_at(ptr, i64)")
  let badVarProg : CoreProgram :=
    { layer := .core, moduleName := "BadVar", exports := ["main"]
    , adts := [], records := [], foreigns := []
    , functions := [{ name := "main", params := [], retTy := .int
                    , body := .atom (.var "ghost" .int), isCompilerGenerated := false }]
    , closures := [] }
  expect "emitLlvmModule fails closed on unbound Core IR var"
    (match emitLlvmModule badVarProg true with | .error _ => true | .ok _ => false)
  let dupSwitchProg : CoreProgram :=
    { layer := .core, moduleName := "DupSw", exports := ["main"]
    , adts := [], records := [], foreigns := []
    , functions := [{ name := "main", params := [], retTy := .int
                    , body := .caseInt (.intLit 1) [(1, .atom (.intLit 1011)), (1, .atom (.intLit 2022))] (.atom (.intLit 0)) .int
                    , isCompilerGenerated := false }]
    , closures := [] }
  let llSw <-
    match emitLlvmModule dupSwitchProg true with
    | .ok s => pure s
    | .error err => throw <| IO.userError s!"FAIL [dup_switch_check]: {err}"
  expect "caseInt deduplicates duplicate switch keys"
    ((llSw.splitOn "i64 1, label %sw_arm").length == 2 && containsSubstr llSw "1011" && !(containsSubstr llSw "2022"))
  let badMainProg : CoreProgram :=
    { layer := .core, moduleName := "BadMain", exports := ["main"]
    , adts := [], records := [], foreigns := []
    , functions := [{ name := "main", params := [("x", .int)], retTy := .int
                    , body := .atom (.var "x" .int), isCompilerGenerated := false }]
    , closures := [] }
  let llBm <-
    match emitLlvmModule badMainProg true with
    | .ok s => pure s
    | .error err => throw <| IO.userError s!"FAIL [bad_main_check]: {err}"
  expect "unsupported main wrapper traps with trap.main (not trap.ovf)"
    (containsSubstr llBm "call void @xylem_trap(ptr @.str.trap.main)")
  let badRetMainProg : CoreProgram :=
    { layer := .core, moduleName := "BadRetMain", exports := ["main"]
    , adts := [], records := [], foreigns := []
    , functions := [{ name := "main", params := [], retTy := .tuple [.int, .int]
                    , body := .makeTuple [.intLit 1, .intLit 2] (.tuple [.int, .int]), isCompilerGenerated := false }]
    , closures := [] }
  expect "C4-S1-6: emitLlvmModule fails closed on non-printable main return type"
    (match emitLlvmModule badRetMainProg true with | .error _ => true | .ok _ => false)
  expect "C4-S1-8: helpText documents -o option on run subcommand"
    (containsSubstr helpText "run <file1.xy> [...] [--c-shim f.c] [-o out]")

  -- 5. Deep S1 Batch S1-3 IR invariants (`C4-S1-1`, `C2-S1-2`, `C2-S1-5`)
  let srcBorrowMangle :=
    "format module BorrowMangle exposing (main)\n\n" ++
    "useBoth : &String -> Int\n" ++
    "useBoth r =\n" ++
    "  let p1 = (1, \"owned\")\n" ++
    "      p2 = (2, r)\n" ++
    "      a1 = [\"x\"]\n" ++
    "      a2 = [r]\n" ++
    "      p1c = copy p1\n" ++
    "      p2c = copy p2\n" ++
    "      (k1, _) = p1c\n" ++
    "      (k2, _) = p2c\n" ++
    "  in k1 + k2 + Array.length &a1 + Array.length &a2\n\n" ++
    "main : Int\n" ++
    "main =\n" ++
    "  let s = \"alive\"\n" ++
    "  in useBoth &s + String.length &s\n"
  let progBm <-
    match compileToCore srcBorrowMangle with
    | .ok p => pure p
    | .error e => throw <| IO.userError s!"FAIL [s1_c4_1_mangle_ir]: {e.message}"
  let llBm2 <-
    match emitLlvmModule progBm true with
    | .ok s => pure s
    | .error err => throw <| IO.userError s!"FAIL [s1_c4_1_mangle_ir]: emitLlvmModule failed: {err}"
  expect "C4-S1-1: owned (Int, String) emits drop helper while unboxed (Int, &String) needs none"
    (containsSubstr llBm2 "define void @xy_drop_Tup2_Int_String_E(" &&
     !(containsSubstr llBm2 "define void @xy_drop_Tup2_Int_Ref_String_E("))
  expect "C4-S1-1: distinct drop helpers for Array String vs Array (&String)"
    (containsSubstr llBm2 "define void @xy_drop_Arr_String_E(" &&
     containsSubstr llBm2 "define void @xy_drop_Arr_Ref_String_E(")

  let srcNestedFree :=
    "core module NestedFree exposing (main)\n\n" ++
    "record Inner = { tag : Int, label : String }\n" ++
    "record Outer = { inner : Inner, extra : String }\n\n" ++
    "main : Int\n" ++
    "main =\n" ++
    "  let Outer { inner = Inner { tag, .. }, .. } = Outer { inner = Inner { tag = 7, label = \"hi\" }, extra = \"yo\" }\n" ++
    "  in tag\n"
  let progNf <-
    match compileToCore srcNestedFree with
    | .ok p => pure p
    | .error e => throw <| IO.userError s!"FAIL [s1_c2_2_freeShallow_nonborrow]: {e.message}"
  let rec noBorrowFreeShallow : Nat -> CoreExpr -> Bool
    | 0, _ => false
    | _ + 1, .freeShallow a => !a.ty.isBorrow
    | fuel + 1, .letVal _ _ rhs body => noBorrowFreeShallow fuel rhs && noBorrowFreeShallow fuel body
    | fuel + 1, .caseBool _ t e _ => noBorrowFreeShallow fuel t && noBorrowFreeShallow fuel e
    | fuel + 1, .caseInt _ brs defE _ =>
      brs.all (fun (_, e) => noBorrowFreeShallow fuel e) && noBorrowFreeShallow fuel defE
    | _ + 1, _ => true
  expect "C2-S1-2: every emitted freeShallow operates on a non-borrow owned handle"
    (progNf.functions.all (fun f => noBorrowFreeShallow 128 f.body) &&
     progNf.closures.all (fun c => noBorrowFreeShallow 128 c.body))

  let srcRevDrop :=
    "core module RevDrop exposing (main)\n\n" ++
    "keepZero : String -> String -> Int\n" ++
    "keepZero _a _b = 0\n\n" ++
    "main : Int\n" ++
    "main = keepZero \"first\" \"second\"\n"
  let progRd <-
    match compileToCore srcRevDrop with
    | .ok p => pure p
    | .error e => throw <| IO.userError s!"FAIL [s1_c2_5_rev_drop]: {e.message}"
  let rec collectDropVars : Nat -> CoreExpr -> List String
    | 0, _ => []
    | _ + 1, .dropVal (.var n _) _ => [n]
    | fuel + 1, .letVal _ _ rhs body => collectDropVars fuel rhs ++ collectDropVars fuel body
    | fuel + 1, .caseBool _ t e _ => collectDropVars fuel t ++ collectDropVars fuel e
    | fuel + 1, .caseInt _ brs defE _ =>
      (brs.flatMap (fun (_, e) => collectDropVars fuel e)) ++ collectDropVars fuel defE
    | _ + 1, _ => []
  let keepZeroFn? := progRd.functions.find? (fun f => f.name == "RevDrop$keepZero")
  let dropSeq := match keepZeroFn? with | some f => collectDropVars 128 f.body | none => []
  expect "C2-S1-5: multi-param function drops params in reverse lexical order (b before a)"
    (match dropSeq with
     | [first, second] => containsSubstr first "b" && containsSubstr second "a"
     | _ => false)

  -- REG-S1B-5: record destructuring with `..` drops omitted fields AFTER explicit `_` fields
  -- (reverse lexical order: c, then b, then a).
  let srcRecDropOrder :=
    "core module RecDropOrd exposing (main)\n\n" ++
    "record Triple = { a : String, b : String, c : String }\n\n" ++
    "consume : Triple -> Int\n" ++
    "consume (Triple { a = _, .. }) = 0\n\n" ++
    "main : Int\n" ++
    "main = consume (Triple { a = \"1\", b = \"2\", c = \"3\" })\n"
  let progRdo <-
    match compileToCore srcRecDropOrder with
    | .ok p => pure p
    | .error e => throw <| IO.userError s!"FAIL [reg_s1b_5_rec_drop_order]: {e.message}"
  let consumeFn? := progRdo.functions.find? (fun f => f.name == "RecDropOrd$consume")
  let recProjIdxMap (e : CoreExpr) : List (String × Nat) :=
    let rec go : Nat -> CoreExpr -> List (String × Nat)
      | 0, _ => []
      | fuel + 1, .letVal n _ (.recordProj _ _ idx _) body => (n, idx) :: go fuel body
      | fuel + 1, .letVal _ _ rhs body => go fuel rhs ++ go fuel body
      | _ + 1, _ => []
    go 128 e
  let dropIdxs :=
    match consumeFn? with
    | some f =>
      let idxMap := recProjIdxMap f.body
      (collectDropVars 128 f.body).filterMap (fun v => idxMap.find? (·.1 == v) |>.map Prod.snd)
    | none => []
  expect "REG-S1B-5: record pattern `Triple { a = _, .. }` drops fields in reverse order [2, 1, 0]"
    (dropIdxs == [2, 1, 0])

  -- Stage 6 zero-cost IR checks: Slice / StrSlice compile to `{ ptr, i64 }` with ZERO alloc/drop,
  -- and decoupled FFI views emit `{ ptr, i64 }` C ABI + `@xylem_empty_buf_sentinel`.
  let srcStage6Ir :=
    "core module SliceIr exposing (main)\n\n" ++
    "sumView : Slice Int -> Int\n" ++
    "sumView sl = copy (Slice.get sl 0) + Slice.len sl\n\n" ++
    "strLenView : StrSlice -> Int\n" ++
    "strLenView s = StrSlice.len s\n\n" ++
    "main : Int\n" ++
    "main =\n" ++
    "  let arr = [10, 20, 30]\n" ++
    "      sl = Array.slice &arr 1 3\n" ++
    "      txt = \"hello\"\n" ++
    "      sv = String.asSlice &txt\n" ++
    "  in sumView sl + strLenView sv\n"
  let progS6Ir <-
    match compileToCore srcStage6Ir with
    | .ok p => pure p
    | .error e => throw <| IO.userError s!"FAIL [stage6_slice_ir]: {e.message}"
  let llS6Ir <-
    match emitLlvmModule progS6Ir true with
    | .ok s => pure s
    | .error err => throw <| IO.userError s!"FAIL [stage6_slice_ir]: emitLlvmModule failed: {err}"
  expect "Stage 6: Slice Int compiles to zero-cost `{ ptr, i64 }` param with no slice drop helper"
    (containsSubstr llS6Ir "define i64 @xy_fn_SliceIr_M_sumView({ ptr, i64 } " &&
     containsSubstr llS6Ir "define i64 @xy_fn_SliceIr_M_strLenView({ ptr, i64 } " &&
     !(containsSubstr llS6Ir "define void @xy_drop_Slc_") &&
     !(containsSubstr llS6Ir "define void @xy_drop_StrSlice"))

  let srcStage6FfiIr :=
    "ffi module Ffi.ViewIr exposing (Vtx(..), upload, uploadSlice, checkStr)\n\n" ++
    "record Vtx = { pos : Vec3, uv : Vec2, color : UInt32 }\n" ++
    "foreign upload \"xy_c_upload\" : &Array Vtx -> Int\n" ++
    "foreign uploadSlice \"xy_c_upload_sl\" : Slice Vtx -> Int\n" ++
    "foreign checkStr \"xy_c_check_str\" : StrSlice -> Int\n"
  let srcStage6ShellIr :=
    "shell module Main exposing (main)\n" ++
    "import Ffi.ViewIr\n\n" ++
    "main : Console -> Console\n" ++
    "main c =\n" ++
    "  let vs = [ViewIr.Vtx { pos = Vec3.new 1.0f32 2.0f32 3.0f32, uv = Vec2.new 0.0f32 1.0f32, color = 0xFFu32 }]\n" ++
    "      n1 = ViewIr.upload &vs\n" ++
    "      n2 = ViewIr.uploadSlice (Array.asSlice &vs)\n" ++
    "      s = \"hi\"\n" ++
    "      n3 = ViewIr.checkStr (String.asSlice &s)\n" ++
    "  in Console.print c &(String.fromInt (n1 + n2 + n3))\n"
  let progS6FfiIr <-
    match compileModulesToCore [("FfiViewIr.xy", srcStage6FfiIr), ("Main.xy", srcStage6ShellIr)] with
    | .ok p => pure p
    | .error e => throw <| IO.userError s!"FAIL [stage6_ffi_ir]: {e.message}"
  let llS6FfiIr <-
    match emitLlvmModule progS6FfiIr true with
    | .ok s => pure s
    | .error err => throw <| IO.userError s!"FAIL [stage6_ffi_ir]: emitLlvmModule failed: {err}"
  expect "Stage 6: decoupled FFI views emit `{ ptr, i64 }` C declarations and non-null empty sentinel"
    (containsSubstr llS6FfiIr "declare i64 @xy_c_upload({ ptr, i64 })" &&
     containsSubstr llS6FfiIr "declare i64 @xy_c_upload_sl({ ptr, i64 })" &&
     containsSubstr llS6FfiIr "declare i64 @xy_c_check_str({ ptr, i64 })" &&
     containsSubstr llS6FfiIr "call ptr @xylem_arr_data_ptr(" &&
     containsSubstr llS6FfiIr "declare ptr @xylem_empty_buf_ptr()")

  -- Inline XyArray hot-loop IR check: Array.length / Array.get / Array.set / Array.replace / Par.map
  -- emit direct `load`/`icmp uge`/`getelementptr inbounds` with zero `@xylem_arr_len`/`@xylem_arr_slot_ptr` calls!
  let srcInlineArr :=
    "core module InlineArrIr exposing (main)\n\n" ++
    "import Std.Par\n\nmain : Int\n" ++
    "main =\n" ++
    "  let xs = [10, 20, 30, 40]\n" ++
    "      n = Array.length &xs\n" ++
    "      v0 = copy (Array.get &xs 1)\n" ++
    "      xs = Array.set xs 1 99\n" ++
    "      (xs, old2) = Array.replace xs 2 77\n" ++
    "      ys = Par.map &xs (\\x -> copy x + 1)\n" ++
    "  in n + v0 + old2 + copy (Array.get &ys 1)\n"
  let progInlineArr <-
    match compileModulesToCore [("InlineArrIr.xy", srcInlineArr)] with
    | .ok p => pure p
    | .error e => throw <| IO.userError s!"FAIL [inline_arr_ir]: {e.message}"
  let llInlineArr <-
    match emitLlvmModule progInlineArr true with
    | .ok s => pure s
    | .error err => throw <| IO.userError s!"FAIL [inline_arr_ir]: emitLlvmModule failed: {err}"
  expect "Inline XyArray access: Array.{length,get,set,replace} & Par.map emit zero runtime slot/len calls"
    (containsSubstr llInlineArr "icmp uge i64" &&
     containsSubstr llInlineArr "getelementptr inbounds { i64, i64, i64, ptr }" &&
     !(containsSubstr llInlineArr "call i64 @xylem_arr_len(") &&
     !(containsSubstr llInlineArr "call ptr @xylem_arr_slot_ptr("))

private def testRejections : IO Unit := do
  -- === Milestone 1 rejections ===
  assertReject "tab_rejected"
    "format module M exposing (main)\n\nmain : Int\nmain =\n\t1\n"
    "tab characters are not allowed"

  assertReject "int_lit_overflow"
    "format module M exposing (main)\n\nmain : Int\nmain = 9223372036854775808\n"
    "exceeds signed 64-bit range"

  assertReject "non_assoc_eq"
    "format module M exposing (main)\n\nmain : Bool\nmain = 1 == 1 == True\n"
    "non-associative"

  assertReject "non_assoc_lt"
    "format module M exposing (main)\n\nmain : Bool\nmain = 1 < 2 < 3\n"
    "non-associative"

  assertReject "unannot_2_borrow_return_requires_sig"
    "core module M exposing (main)\n\npick x y =\n  let _ = String.length x\n      _ = String.length y\n  in x\n\nmain = 0\n"
    "explicit type signature with named lifetimes"

  assertReject "unannot_higher_ranked_borrow_requires_sig"
    "core module M exposing (main)\n\nwithTemp f =\n  let s = \"hi\"\n  in f &s\n\nmain = 0\n"
    "higher-ranked borrow lifetime"

  assertReject "unused_let"
    "format module M exposing (main)\n\nmain : Int\nmain =\n  let x = 1\n  in 2\n"
    "unused binding `x`"

  assertReject "unused_param"
    "format module M exposing (main)\n\nf : Int -> Int\nf x = 42\n\nmain : Int\nmain = f 1\n"
    "unused binding `x`"

  assertReject "refutable_let_bool"
    "format module M exposing (main)\n\nmain : Int\nmain =\n  let True = True\n  in 1\n"
    "refutable boolean pattern"

  assertReject "refutable_param_int"
    "format module M exposing (main)\n\nf : Int -> Int\nf 0 = 1\n\nmain : Int\nmain = f 0\n"
    "refutable integer pattern"

  assertReject "non_exhaustive_bool"
    "format module M exposing (main)\n\nmain : Int\nmain =\n  case True\n    | True -> 1\n"
    "missing pattern `False`"

  assertReject "non_exhaustive_int"
    "format module M exposing (main)\n\nmain : Int\nmain =\n  case 1\n    | 0 -> 10\n    | 1 -> 20\n"
    "missing pattern `_`"

  assertReject "guard_missing_otherwise"
    "format module M exposing (main)\n\nmain : Int\nmain =\n  case\n    | 1 < 2 -> 10\n"
    "final branch must be `| otherwise -> ...`"

  assertReject "guard_early_otherwise"
    "format module M exposing (main)\n\nmain : Int\nmain =\n  case\n    | otherwise -> 10\n    | 1 < 2 -> 20\n"
    "`otherwise` must be the final guard branch"

  assertReject "no_partial_application"
    "format module M exposing (main)\n\nadd : Int -> Int -> Int\nadd a b = a + b\n\nmain : Int\nmain = add 1\n"
    "no implicit partial application"

  assertReject "typed_hole_reports_type"
    "format module M exposing (main)\n\nmain : Int\nmain =\n  let n = 7\n  in n + _?gap\n"
    "expected type: Int"

  assertReject "ffi_rejects_fn"
    "ffi module Native exposing (main)\n\nmain : Int\nmain = 1\n"
    "may only contain `foreign`"

  assertReject "type_mismatch"
    "format module M exposing (main)\n\nmain : Int\nmain = True + 1\n"
    "type mismatch"

  -- === Milestone 2 rejections ===
  assertReject "maranget_nested_maybe_missing"
    "core module M exposing (main)\n\nf : Maybe (Maybe Int) -> Int\nf x =\n  case x\n    | Nothing -> 0\n    | Just (Just n) -> n\n\nmain : Int\nmain = f Nothing\n"
    "missing pattern `Just Nothing`"

  assertReject "maranget_tuple_missing"
    "core module M exposing (main)\n\ndata Color = Red | Blue\n\nf : (Bool, Color) -> Int\nf p =\n  case p\n    | (True, _) -> 1\n    | (False, Red) -> 2\n\nmain : Int\nmain = f (True, Red)\n"
    "missing pattern `(False, Blue)`"

  assertReject "maranget_redundant_arm"
    "core module M exposing (main)\n\nf : Maybe Int -> Int\nf m =\n  case m\n    | Nothing -> 0\n    | _ -> 1\n    | Just n -> n\n\nmain : Int\nmain = f Nothing\n"
    "unreachable / redundant"

  assertReject "refutable_adt_let"
    "format module M exposing (main)\n\nmain : Int\nmain =\n  let Just x = Just 1\n  in x\n"
    "refutable constructor pattern `Just`"

  assertReject "refutable_adt_lambda"
    "format module M exposing (main)\n\napply : (Maybe Int -> Int) -> Maybe Int -> Int\napply f x = f x\n\nmain : Int\nmain = apply (\\(Just n) -> n) (Just 5)\n"
    "refutable constructor pattern `Just`"

  assertReject "eq_without_deriving"
    "core module M exposing (main)\n\ndata Secret = Secret Int\n\nmain : Bool\nmain = Secret 1 == Secret 1\n"
    "does not opt in to `Eq`"

  assertReject "eq_on_function_direct"
    "format module M exposing (main)\n\nmain : Bool\nmain = (\\x -> x + 1) == (\\y -> y + 1)\n"
    "function types do not satisfy `Eq`"

  assertReject "eq_missing_on_written_sig_rejected"
    "core module M exposing (main)\n\nsame : a -> a -> Bool\nsame x y = x == y\n\nmain : Bool\nmain = same 1 1\n"
    "requires `Eq` in `same`"

  assertReject "eq_on_function_via_generic"
    "core module M exposing (main)\n\nsame : Eq a => a -> a -> Bool\nsame x y = x == y\n\nmain : Bool\nmain = same (\\x -> x + 1) (\\y -> y + 1)\n"
    "do not satisfy `Eq`"

  assertReject "ord_without_deriving"
    "core module M exposing (main)\n\ndata Secret = Secret Int\n\nmain : Ordering\nmain = Secret.compare (Secret 1) (Secret 2)\n"
    "does not derive `Ord`"

  assertReject "polymorphic_recursion_rejected"
    "core module PolyRec exposing (main)\n\nbad : Int -> a -> Int\nbad n x decreases n =\n  case n <= 0\n    | True -> 0\n    | False -> bad (n - 1) (Just x)\n\nmain : Int\nmain = bad 3 1\n"
    "polymorphic recursion detected on `bad`"

  assertReject "no_partial_app_via_hof"
    "core module Hof exposing (main)\n\nadd : Int -> Int -> Int\nadd a b = a + b\n\napply : (a -> b) -> a -> b\napply f x = f x\n\nmain : Int\nmain = apply add 1\n"
    "no implicit partial application"

  assertReject "non_finite_float_literal"
    "format module M exposing (main)\n\nmain : Float\nmain = 1.0e500\n"
    "not finite"

  assertReject "record_missing_field_lit"
    "core module M exposing (main)\n\nrecord Point = { x : Int, y : Int }\n\nmain : Int\nmain =\n  let p = Point { x = 1 }\n  in p.x\n"
    "missing field `y`"

  assertReject "record_missing_field_pat_without_rest"
    "core module M exposing (main)\n\nrecord Point = { x : Int, y : Int }\n\nmain : Int\nmain =\n  let Point { x } = Point { x = 1, y = 2 }\n  in x\n"
    "missing field `y`"

  assertReject "record_duplicate_update_path"
    "core module M exposing (main)\n\nrecord Point = { x : Int, y : Int }\n\nmain : Int\nmain =\n  let p = Point { x = 1, y = 2 }\n      q = { p | x = 3, x = 4 }\n  in q.x\n"
    "duplicate field update path `x`"

  assertReject "rigid_type_param_to_concrete"
    "core module M exposing (main)\n\nbad : a -> Int\nbad x = x + 1\n\nmain : Int\nmain = bad 1\n"
    "rigid type parameter"

  assertReject "rigid_distinct_type_params"
    "core module M exposing (main)\n\nbad : a -> b\nbad x = x\n\nmain : Int\nmain = bad 1\n"
    "distinct rigid type parameters"

  -- === Milestone 3 rejections: Ownership, Lifetimes, Linearity, 4 Layers ===
  assertReject "m3_use_after_move_string"
    "core module M exposing (main)\n\nmain : Int\nmain =\n  let s = \"hello\"\n      t = String.append s \"!\"\n  in String.length &s + String.length &t\n"
    "cannot borrow moved value `s`"

  assertReject "m3_use_after_move_record"
    "core module M exposing (main)\n\nrecord Point = { x : Int, y : Int }\n\nmain : Int\nmain =\n  let p = Point { x = 1, y = 2 }\n      q = { p | x = 3 }\n  in p.x + q.x\n"
    "cannot borrow moved value `p`"

  assertReject "m3_use_after_move_array"
    "core module M exposing (main)\n\nmain : Int\nmain =\n  let a = [1, 2, 3]\n      b = Array.push a 4\n      c = Array.push a 5\n  in Array.length &b + Array.length &c\n"
    "use of moved value `a`"

  assertReject "m3_move_while_borrowed"
    "core module M exposing (main)\n\nmain : Int\nmain =\n  let s = \"hello\"\n      r = &s\n      t = String.append s \"!\"\n  in String.length r + String.length &t\n"
    "while borrow `r` is still live"

  assertReject "m3_move_while_borrowed_same_expr"
    "core module M exposing (main)\n\ntakeBoth : &String -> String -> Int\ntakeBoth r s = String.length r + String.length &s\n\nmain : Int\nmain =\n  let s = \"hi\"\n  in takeBoth &s s\n"
    "borrowed in the same expression"

  assertReject "m3_dangling_borrow_let"
    "core module M exposing (main)\n\nmain : Int\nmain =\n  let r =\n        let s = \"temp\"\n        in &s\n  in String.length r\n"
    "would dangle after scope exit"

  assertReject "m3_dangling_borrow_return_local"
    "core module M exposing (main)\n\nbad : Int -> &String\nbad _n =\n  let s = \"temp\"\n  in &s\n\nmain : Int\nmain = String.length (bad 0)\n"
    "cannot elide returned borrow lifetime"

  assertReject "m3_dangling_borrow_return_explicit_lt"
    "core module M exposing (main)\n\nbad : &'a String -> &'a String\nbad _x =\n  let local = \"temp\"\n  in &local\n\nmain : Int\nmain =\n  let s = \"ok\"\n  in String.length (bad &s)\n"
    "would dangle"

  assertReject "m3_dangling_borrow_owned_param"
    "core module M exposing (main)\n\nbad : &'a String -> String -> &'a String\nbad _x owned = &owned\n\nmain : Int\nmain =\n  let s = \"ok\"\n  in String.length (bad &s \"owned\")\n"
    "would dangle after return"

  assertReject "m3_dangling_borrow_field_of_local"
    "core module M exposing (main)\n\nrecord User = { name : String }\n\nbad : &'a String -> &'a String\nbad _x =\n  let u = User { name = \"local\" }\n  in (&u).name\n\nmain : Int\nmain =\n  let s = \"ok\"\n  in String.length (bad &s)\n"
    "would dangle"

  assertReject "m3_wrong_return_lifetime"
    "core module M exposing (main)\n\nbad : &'a String -> &'b String -> &'a String\nbad _x y = y\n\nmain : Int\nmain =\n  let a = \"a\"\n      b = \"b\"\n  in String.length (bad &a &b)\n"
    "does not match declared return lifetime"

  assertReject "m3_ambiguous_elided_return_lifetime"
    "core module M exposing (main)\n\nbad : &String -> &String -> &String\nbad x _y = x\n\nmain : Int\nmain = 0\n"
    "cannot elide returned borrow lifetime"

  assertReject "m3_borrow_in_data_without_lifetime"
    "core module M exposing (main)\n\ndata View = View (&String)\n\nmain : Int\nmain = 0\n"
    "must name an explicit lifetime"

  assertReject "m3_update_borrowed_record"
    "core module M exposing (main)\n\nrecord Point = { x : Int, y : Int }\n\nbad : &Point -> Point\nbad p = { p | x = 1 }\n\nmain : Int\nmain = 0\n"
    "cannot update a borrowed record"

  assertReject "m3_linear_not_discharged"
    "core module M exposing (main)\n\nlinear data Tx = Tx Int\n\nmain : Int\nmain =\n  let tx = Tx 1\n  in 42\n"
    "unused binding `tx`"

  assertReject "m3_linear_not_discharged_borrowed"
    "core module M exposing (main)\n\nlinear data Tx = Tx Int\n\npeek : &Tx -> Int\npeek tx =\n  case tx\n    | Tx n -> n\n\nmain : Int\nmain =\n  let tx = Tx 7\n  in peek &tx\n"
    "linear value `tx` must be explicitly discharged"

  assertReject "m3_linear_branch_mismatch"
    "core module M exposing (main)\n\nlinear data Tx = Tx Int\n\ncommit : Tx -> Int\ncommit (Tx n) = n\n\nmain : Int\nmain =\n  let tx = Tx 7\n  in case True\n    | True -> commit tx\n    | False -> 0\n"
    "linear value `tx` is discharged in some branches"

  assertReject "m3_linear_ignored_wild"
    "core module M exposing (main)\n\nlinear data Tx = Tx Int\n\nmain : Int\nmain =\n  let _ = Tx 1\n  in 0\n"
    "cannot ignore a `linear` value with `_`"

  assertReject "m3_linear_ignored_underscore_name"
    "core module M exposing (main)\n\nlinear data Tx = Tx Int\n\nmain : Int\nmain =\n  let _tx = Tx 1\n  in 0\n"
    "cannot ignore linear binding `_tx`"

  assertReject "m3_linear_record_rest_omit"
    "core module M exposing (main)\n\nlinear data Tx = Tx Int\nlinear record LBox = { id : Int, tx : Tx }\n\nmain : Int\nmain =\n  let LBox { id, .. } = LBox { id = 1, tx = Tx 2 }\n  in id\n"
    "cannot ignore linear field `tx` with `..`"

  assertReject "m3_linear_closure_capture"
    "core module M exposing (main)\n\nlinear data Tx = Tx Int\n\ncommit : Tx -> Int\ncommit (Tx n) = n\n\nmain : Int\nmain =\n  let tx = Tx 1\n      f = \\_n -> commit tx\n  in f 0\n"
    "closures may not capture linear value `tx`"

  assertReject "m3_linear_copy_rejected"
    "core module M exposing (main)\n\nlinear data Tx = Tx Int\n\ncommit : Tx -> Int\ncommit (Tx n) = n\n\nmain : Int\nmain =\n  let tx = Tx 1\n      tx2 = copy tx\n  in commit tx + commit tx2\n"
    "cannot `copy` linear type"

  assertReject "m3_linear_passed_to_affine_generic"
    "core module M exposing (main)\n\nlinear data Tx = Tx Int\n\nidVal : a -> a\nidVal x = x\n\ncommit : Tx -> Int\ncommit (Tx n) = n\n\nmain : Int\nmain = commit (idVal (Tx 5))\n"
    "cannot pass linear type"

  assertReject "m3_closure_move_captured_affine"
    "core module M exposing (main)\n\nmain : Int\nmain =\n  let s = \"hi\"\n      f = \\_n -> String.length &(String.append s \"!\")\n  in f 0\n"
    "cannot move captured variable `s` out of closure"

  assertReject "m3_console_in_core_rejected"
    "core module M exposing (main)\n\nmain : Console -> Console\nmain c = Console.print c \"hi\"\n"
    "only permitted in `shell` modules"

  assertReject "m3_console_in_pure_rejected"
    "format module M exposing (main)\n\nf c = Console.print c \"hi\"\n\nmain : Int\nmain = 0\n"
    "only permitted in a `shell` module"

  assertReject "m3_partial_in_core_rejected"
    "core module M exposing (main)\n\nloop : Int -> Int\npartial loop n = loop n\n\nmain : Int\nmain = 0\n"
    "`partial` function `loop` is only allowed in a `shell` module"

  assertReject "m3_partial_in_pure_rejected"
    "format module M exposing (main)\n\nloop : Int -> Int\npartial loop n = loop n\n\nmain : Int\nmain = 0\n"
    "`partial` function `loop` is only allowed in a `shell` module"

  assertReject "m3_foreign_in_shell_rejected"
    "shell module M exposing (main)\n\nforeign cPuts \"puts\" : &String -> Int\n\nmain : Int\nmain = 0\n"
    "`foreign` declaration `cPuts` is only allowed in an `ffi` module"

  assertRejectModules "m3_ffi_import_rejected"
    [ ("Core.xy", "core module Core.Base exposing (one)\n\none : Int\none = 1\n")
    , ("Native.xy", "ffi module Native exposing (cAdd)\nimport Core.Base\nforeign cAdd \"xy_add\" : Int -> Int -> Int\n")
    ]
    "strict leaf layer"

  assertReject "m3_ffi_bad_type_rejected"
    "ffi module Native exposing (bad)\n\nforeign bad \"bad_fn\" : Maybe Int -> Int\n"
    "primitive C-safe type"

  assertReject "stage6_ffi_owned_array_without_array_ret_rejected"
    "ffi module Native exposing (bad)\n\nforeign bad \"bad_fn\" : Array Int -> Int\n"
    "must return `Array T` or `(Array T, PrimRet)`"

  assertRejectModules "m3_layer_core_imports_pure"
    [ ("Pure.xy", "format module Pure.Util exposing (one)\n\none : Int\none = 1\n")
    , ("Core.xy", "core module Core.App exposing (main)\nimport Pure.Util\nmain : Int\nmain = Util.one\n")
    ]
    "layer violation: `core` module `Core.App` cannot import `format`"

  assertRejectModules "m3_layer_pure_imports_shell"
    [ ("Shell.xy", "shell module Shell.Io exposing (one)\n\none : Int\none = 1\n")
    , ("Pure.xy", "format module Pure.App exposing (main)\nimport Shell.Io\nmain : Int\nmain = Io.one\n")
    ]
    "layer violation: `format` module `Pure.App` cannot import `shell`"

  assertRejectModules "m3_layer_pure_imports_ffi"
    [ ("Ffi.xy", "ffi module Ffi.Native exposing (cAdd)\nforeign cAdd \"xy_add\" : Int -> Int -> Int\n")
    , ("Pure.xy", "format module Pure.App exposing (main)\nimport Ffi.Native\nmain : Int\nmain = Native.cAdd 1 2\n")
    ]
    "layer violation: `format` module `Pure.App` cannot import `ffi`"

  assertRejectModules "m3_module_cycle_rejected"
    [ ("A.xy", "core module A exposing (fa)\nimport B\nfa : Int -> Int\nfa x = B.fb x\n")
    , ("B.xy", "core module B exposing (fb)\nimport A\nfb : Int -> Int\nfb x = A.fa x\n")
    ]
    "cyclic module import"

  assertRejectModules "m3_opaque_ctor_rejected"
    [ ("Secret.xy", "core module Core.Secret exposing (Secret, make)\ndata Secret = Secret Int\nmake : Int -> Secret\nmake n = Secret n\n")
    , ("App.xy", "core module App exposing (main)\nimport Core.Secret exposing (Secret)\nmain : Int\nmain =\n  let Secret n = Secret.make 5\n  in n\n")
    ]
    "unknown constructor `Secret`"

  assertRejectModules "m3_opaque_field_rejected"
    [ ("Secret.xy", "core module Core.Secret exposing (Secret, make)\nrecord Secret = { val : Int }\nmake : Int -> Secret\nmake n = Secret { val = n }\n")
    , ("App.xy", "core module App exposing (main)\nimport Core.Secret\nmain : Int\nmain = (Secret.make 5).val\n")
    ]
    "cannot access field `.val` on opaque record `Secret`"

  assertRejectModules "m3_unused_import_rejected"
    [ ("Helper.xy", "core module Core.Helper exposing (one)\none : Int\none = 1\n")
    , ("App.xy", "core module App exposing (main)\nimport Core.Helper\nmain : Int\nmain = 42\n")
    ]
    "unused import `Core.Helper`"

  -- === Milestone 4 rejections: Unconditional Totality Checker ===
  assertReject "m4_totality_non_structural_no_decreases_core"
    "core module M exposing (main)\n\ncount : Int -> Int\ncount n =\n  case n <= 0\n    | True -> 0\n    | False -> count (n - 1)\n\nmain : Int\nmain = count 5\n"
    "requires an explicit `decreases <expr>` clause"

  assertReject "m4_totality_non_structural_no_decreases_pure"
    "format module M exposing (main)\n\ncount : Int -> Int\ncount n =\n  case n <= 0\n    | True -> 0\n    | False -> count (n - 1)\n\nmain : Int\nmain = count 5\n"
    "requires an explicit `decreases <expr>` clause"

  assertReject "m4_totality_non_decreasing_same"
    "core module M exposing (main)\n\nspin : Int -> Int\nspin n decreases n =\n  case n <= 0\n    | True -> 0\n    | False -> spin n\n\nmain : Int\nmain = spin 5\n"
    "does not strictly decrease"

  assertReject "m4_totality_non_decreasing_grow"
    "format module M exposing (main)\n\ngrow : Int -> Int\ngrow n decreases n =\n  case n <= 0\n    | True -> 0\n    | False -> grow (n + 1)\n\nmain : Int\nmain = grow 5\n"
    "does not strictly decrease"

  assertReject "m4_totality_unguarded_negative_pure"
    "format module M exposing (main)\n\nbadCount : Int -> Int\nbadCount n decreases n =\n  case n == 0\n    | True -> 0\n    | False -> badCount (n - 1)\n\nmain : Int\nmain = badCount 5\n"
    "must be guarded non-negative"

  assertReject "m4_totality_mutual_no_decreases"
    "core module M exposing (main)\n\nisEven : Int -> Bool\nisEven n =\n  case n <= 0\n    | True -> True\n    | False -> isOdd (n - 1)\n\nisOdd : Int -> Bool\nisOdd n =\n  case n <= 0\n    | True -> False\n    | False -> isEven (n - 1)\n\nmain : Bool\nmain = isEven 4\n"
    "mutually recursive function"

  assertReject "m4_totality_non_int_decreases"
    "core module M exposing (main)\n\nf : Int -> Int\nf n decreases True = n\n\nmain : Int\nmain = f 1\n"
    "type mismatch"

  assertReject "m4_totality_partial_with_decreases"
    "shell module M exposing (main)\n\nloop : Int -> Int\npartial loop n decreases n = loop (n - 1)\n\nmain : Int\nmain = 0\n"
    "cannot also carry a `decreases`"

  assertReject "m4_totality_hof_self_recursion"
    "core module M exposing (main)\n\napply : (Int -> Int) -> Int -> Int\napply f x = f x\n\nloop : Int -> Int\nloop n decreases n = apply loop n\n\nmain : Int\nmain = loop 1\n"
    "unapplied higher-order value"

  -- === Milestone 5 Audit Batch 1 Rejections (Totality shadowing, self-call decreases, strict positivity) ===
  assertReject "m5_totality_structural_shadow_loop"
    "core module M exposing (main)\n\ndata MyNat = Z | S (Box MyNat)\n\nloop : MyNat -> Int\nloop n =\n  case n\n    | Z -> 0\n    | S k ->\n      let k = S k\n      in loop k\n\nmain : Int\nmain = loop (S (Box.new Z))\n"
    "requires an explicit `decreases <expr>` clause"

  assertReject "m5_totality_div_decrease_shadow_loop"
    "format module M exposing (main)\n\nloop : Int -> Int\nloop n decreases n =\n  case n <= 1\n    | True -> 0\n    | False ->\n      let n = n * 2\n      in loop (n / 2)\n\nmain : Int\nmain = loop 4\n"
    "cannot statically verify `decreases` measure"

  assertReject "m5_totality_linear_alias_shadow_loop"
    "format module M exposing (main)\n\nloop : Int -> Int\nloop n decreases n =\n  case n <= 0\n    | True -> 0\n    | False ->\n      let n = n + 1\n      in loop (n - 1)\n\nmain : Int\nmain = loop 4\n"
    "cannot statically verify `decreases` measure"

  assertReject "m5_totality_self_call_in_decreases"
    "core module M exposing (main)\n\nbad : Int -> Int\nbad n decreases (bad n) =\n  case n <= 0\n    | True -> 0\n    | False -> bad (n - 1)\n\nmain : Int\nmain = bad 1\n"
    "cannot call recursive function"

  assertReject "m5_strict_positivity_negative_adt"
    "core module M exposing (main)\n\ndata Bad = Mk (Bad -> Int)\n\nmain : Int\nmain = 0\n"
    "violates strict positivity"

  assertReject "m5_strict_positivity_negative_record"
    "core module M exposing (main)\n\nrecord BadR = { f : BadR -> Int }\n\nmain : Int\nmain = 0\n"
    "violates strict positivity"

  -- === Milestone 5 Audit Batch 2 Rejections (Ownership, Lifetimes, TypeCheck, ModuleGraph) ===
  assertReject "m5_own_closure_captures_borrow_uaf"
    "core module M exposing (main)\n\nmain : Int\nmain =\n  let s = \"hi\"\n      r = &s\n      f = \\_n -> String.length r\n      t = String.append s \"!\"\n  in f 0 + String.length &t\n"
    "while borrow `f` is still live"

  assertReject "m5_own_closure_returns_borrow_uaf"
    "core module M exposing (main)\n\nmain : Int\nmain =\n  let s = \"hi\"\n      r0 = &s\n      f = \\_n -> r0\n      r = f 0\n      t = String.append s \"!\"\n  in String.length r + String.length &t\n"
    "while borrow `r` is still live"

  assertReject "m5_own_return_borrow_capturing_closure"
    "core module M exposing (main)\n\nmakeBad : &'a String -> (Int -> Int)\nmakeBad s = \\_n -> String.length s\n\nmain : Int\nmain =\n  let s = \"hi\"\n      f = makeBad &s\n  in f 0\n"
    "returned closure captures borrow lifetime `'a` not declared"

  assertReject "m5_own_non_place_borrow_drops_inner_origin"
    "core module M exposing (main)\n\nrecord View 'a = { text : &'a String, tag : Int }\n\nmain : Int\nmain =\n  let s = \"hi\"\n      v = &(View { text = &s, tag = 0 })\n      t = String.append s \"!\"\n  in String.length v.text + String.length &t\n"
    "while borrow `v` is still live"

  assertReject "m5_own_copy_view_preserves_borrow_origin"
    "core module M exposing (main)\n\nrecord View 'a = { text : &'a String, tag : Int }\n\nmain : Int\nmain =\n  let s = \"hi\"\n      v = View { text = &s, tag = 0 }\n      v2 = copy v\n      t = String.append s \"!\"\n  in String.length v2.text + String.length &t\n"
    "while borrow `v2` is still live"

  assertReject "m5_own_array_of_views_move_while_borrowed"
    "core module M exposing (main)\n\nrecord View 'a = { text : &'a String, tag : Int }\n\nmain : Int\nmain =\n  let s = \"hi\"\n      arr = [View { text = &s, tag = 0 }]\n      r = Array.get &arr 0\n      arr2 = Array.push arr (View { text = &s, tag = 1 })\n  in String.length r.text + Array.length &arr2\n"
    "while borrow `r` is still live"

  assertReject "m5_own_linear_record_field_extract_leaks_sibling"
    "core module M exposing (main)\n\nlinear data Tx = Tx Int\nlinear record LBox = { name : String, tx : Tx }\n\nmain : Int\nmain =\n  let b = LBox { name = \"a\", tx = Tx 1 }\n      n = b.name\n  in String.length &n\n"
    "sibling field `tx` is linear"

  assertReject "m5_own_linear_record_rvalue_copy_field_leaks_sibling"
    "core module M exposing (main)\n\nlinear data Tx = Tx Int\nlinear record LBox = { id : Int, tx : Tx }\n\nmain : Int\nmain = (LBox { id = 1, tx = Tx 2 }).id\n"
    "sibling field `tx` is linear"

  assertReject "m5_tc_record_update_linear_field_rejected"
    "core module M exposing (main)\n\nlinear data Tx = Tx Int\nlinear record LBox = { id : Int, tx : Tx }\n\nmain : Int\nmain =\n  let b = LBox { id = 1, tx = Tx 2 }\n      b2 = { b | tx = Tx 3 }\n      LBox { id, tx = Tx n } = b2\n  in id + n\n"
    "cannot overwrite linear field"

  assertReject "m5_tc_record_update_through_borrowed_field"
    "core module M exposing (main)\n\nrecord Inner = { n : Int }\nrecord Outer 'a = { inner : &'a Inner }\n\nmain : Int\nmain =\n  let i = Inner { n = 1 }\n      o = Outer { inner = &i }\n      o2 = { o | inner.n = 2 }\n  in o2.inner.n\n"
    "through a read-only borrow"

  assertReject "m5_tc_forward_eq_vars_propagation"
    "core module M exposing (main)\n\ncaller x y = eqLater x y\n\neqLater u v = u == v\n\nmain : Bool\nmain = caller (\\x -> x + 1) (\\y -> y + 1)\n"
    "function types do not satisfy `Eq`"

  assertReject "stage1_written_sig_missing_transitive_eq"
    "core module M exposing (main)\n\ncaller : a -> a -> Bool\ncaller x y = eqLater x y\n\neqLater : Eq b => b -> b -> Bool\neqLater u v = u == v\n\nmain : Bool\nmain = caller 1 1\n"
    "type variable `a` requires `Eq` in `caller`"

  assertReject "stage1_written_sig_missing_unannot_callee_eq"
    "core module M exposing (main)\n\ncaller : a -> a -> Bool\ncaller x y = eqLater x y\n\neqLater u v = u == v\n\nmain : Bool\nmain = caller 1 1\n"
    "type variable `a` requires `Eq` in `caller`"

  assertReject "m5_tc_undeclared_return_lifetime"
    "core module M exposing (main)\n\nbad : Int -> &'a String\nbad _n = &\"hi\"\n\nmain : Int\nmain = 0\n"
    "undeclared return lifetime"

  assertReject "m5_tc_undeclared_data_con_lifetime"
    "core module M exposing (main)\n\nrecord View 'a = { text : &'a String }\ndata Bad = Bad (View 'z)\n\nmain : Int\nmain = 0\n"
    "undeclared lifetime `'z`"

  assertReject "m5_tc_io_cap_in_core_data_rejected"
    "core module M exposing (main)\n\nlinear data Leak = Leak Console\n\nmain : Int\nmain = 0\n"
    "only permitted in `shell` modules"

  assertRejectModules "m5_tc_import_alias_shadows_builtin"
    [ ("Helper.xy", "core module Helper exposing (one)\none : Int\none = 1\n")
    , ("App.xy", "core module App exposing (main)\nimport Helper as Int\nmain : Int\nmain = Int.one\n")
    ]
    "cannot shadow built-in module `Int`"

  assertReject "m5_tc_overlapping_record_update_paths"
    "core module M exposing (main)\n\nrecord Inner = { x : Int }\nrecord Outer = { inner : Inner }\n\nmain : Int\nmain =\n  let o = Outer { inner = Inner { x = 1 } }\n      o2 = { o | inner = Inner { x = 2 }, inner.x = 3 }\n  in o2.inner.x\n"
    "overlapping record update path"

  assertReject "m5_tc_duplicate_type_param"
    "core module M exposing (main)\n\ndata Dup a a = Dup a\n\nmain : Int\nmain = 0\n"
    "duplicate type parameter"

  assertReject "m5_ffi_invalid_csymbol_injection"
    "ffi module Native exposing (bad)\n\nforeign bad \"foo() ; bar\" : Int -> Int\n"
    "invalid or reserved C symbol"

  assertReject "m5_ffi_reserved_csymbol_system"
    "ffi module Native exposing (bad)\n\nforeign bad \"system\" : &String -> Int\n"
    "invalid or reserved C symbol"

  assertReject "m5_ffi_zero_arg_rejected"
    "ffi module Native exposing (bad)\n\nforeign bad \"my_c_val\" : Int\n"
    "must have a function type"

  -- === Milestone 5 Audit Batch 3 Rejections (Duplicate main, conflicting FFI symbols) ===
  assertRejectModules "m5_b3_duplicate_main_across_modules"
    [ ("M1.xy", "core module M1 exposing (main)\n\nmain : Int\nmain = 1\n")
    , ("M2.xy", "core module M2 exposing (main)\n\nmain : Int\nmain = 2\n")
    ]
    "duplicate `main` entry point"

  assertRejectModules "m5_b3_conflicting_ffi_csymbol_sigs"
    [ ("F1.xy", "ffi module F1 exposing (a)\nforeign a \"shared_sym\" : Int -> Int\n")
    , ("F2.xy", "ffi module F2 exposing (b)\nforeign b \"shared_sym\" : Int -> Int -> Int\n")
    , ("App.xy", "shell module App exposing (main)\nimport F1\nimport F2\nmain : Console -> Console\nmain c = Console.print c &(String.fromInt (F1.a 1 + F2.b 1 2))\n")
    ]
    "conflicting `foreign` signatures for C symbol `shared_sym`"

  -- === Milestone 5 Audit Batch 4 Rejections (Lexer, Layout, Parser, Qualified Ctors) ===
  assertReject "m5_b4_qual_ctor_unknown_alias"
    "core module M exposing (main)\n\nmain : Maybe Int\nmain = NonExistentMod.Just 1\n"
    "unknown module alias `NonExistentMod`"

  assertRejectModules "m5_b4_qual_ctor_opaque_type"
    [ ("Secret.xy", "core module Secret exposing (Tok)\n\ndata Tok = MkTok Int\n")
    , ("App.xy", "core module App exposing (main)\nimport Secret\n\nmain : Int\nmain =\n  let _t = Secret.MkTok 1\n  in 0\n")
    ]
    "not exported openly"

  assertReject "m5_b4_lex_trailing_ident_on_int"
    "core module M exposing (main)\n\nmain : Int\nmain = 123abc\n"
    "unknown numeric literal suffix"

  assertReject "m5_b4_lex_hex_leading_underscore"
    "core module M exposing (main)\n\nmain : Int\nmain = 0x_FF\n"
    "leading underscore"

  assertReject "m5_b4_lex_double_underscore_int"
    "core module M exposing (main)\n\nmain : Int\nmain = 1__2\n"
    "malformed underscore"

  assertReject "m5_b4_lex_trailing_underscore_int"
    "core module M exposing (main)\n\nmain : Int\nmain = 1_\n"
    "underscore in numeric literal"

  assertReject "m5_b4_lex_exp_without_fraction"
    "core module M exposing (main)\n\nmain : Float\nmain = 1e5\n"
    "require a decimal fractional part"

  assertReject "m5_b4_lex_huge_float_exp_fast"
    "format module M exposing (main)\n\nmain : Float\nmain = 1.0e999999999999999999\n"
    "is not finite"

  assertReject "m5_b4_layout_underindented_inner_case"
    "core module M exposing (main)\n\nmain : Int\nmain =\n  let x = case True\n      | y = 2\n  in y\n"
    "must contain at least one arm"

  -- === Milestone 5 SPEC_REGRESSION Round 1 Fixes (REG1-2, REG1-4, REG1-7) ===
  assertReject "m5_reg1_2_indirect_negative_adt"
    ("core module IndNeg exposing (Neg(..), Bad(..), main)\n\n" ++
     "data Neg a = MkNeg (a -> Int)\n" ++
     "data Bad = MkBad (Neg Bad)\n\n" ++
     "main : Int\nmain = 0\n")
    "violates strict positivity"

  assertReject "m5_reg1_2_mutual_negative_adt"
    ("core module MutNeg exposing (A(..), B(..), main)\n\n" ++
     "data A = MkA (B -> Bool)\n" ++
     "data B = MkB A\n\n" ++
     "main : Int\nmain = 0\n")
    "violates strict positivity"

  -- Positive control for REG1-2: Rose tree & non-recursive same-module Callback over Point MUST compile!
  match compileToCore
      ("core module PosControls exposing (MyList(..), Rose(..), Point, Callback, getX, main)\n\n" ++
       "data MyList a = Nil | Cons a (Box (MyList a))\n" ++
       "data Rose a = Rose a (Box (MyList (Rose a)))\n" ++
       "record Point = { x : Int }\n" ++
       "record Callback = { f : Point -> Int }\n\n" ++
       "getX : Point -> Int\ngetX pt = pt.x\n\n" ++
       "main : Int\nmain =\n  let p = Point { x = 7 }\n  in let cb = Callback { f = getX }\n  in let r = Rose 1 (Box.new Nil)\n  in case r\n    | Rose n _ -> n + cb.f p\n") with
  | .ok _ => pure ()
  | .error e =>
    throw <| IO.userError s!"FAIL [m5_reg1_2_positive_controls]: expected compile success, got:\n  {e.message}"

  -- REG1-4 / REG2A-3: Closure returning borrow of `.copy` capture passed to an `Int`-returning
  -- callee (so outer return does NOT catch it — discriminates `lamScope` assignment directly!).
  assertReject "m5_reg1_4_closure_copy_capture_return_borrow"
    ("core module CloBorrowEsc exposing (useEsc, main)\n\n" ++
     "useEsc : (&Int -> &Int) -> Int\n" ++
     "useEsc _ = 0\n\n" ++
     "main : Int\nmain =\n  let x = 42\n  in useEsc (\\_ -> &x)\n")
    "would dangle after scope exit"

  match compileModulesToCore
      [("BadFfi.xy", "ffi module BadFfi exposing (bad)\n\n\nforeign bad \"c_bad\" : Int\n")] with
  | .ok _ =>
    throw <| IO.userError "FAIL [m5_reg1_7_ffi_diag_line]: expected FFI rejection, got ok"
  | .error e =>
    if containsSubstr e.message "Unit -> 4" || !containsSubstr e.message "use `Unit -> T` for 0-arg C functions" then
      throw <| IO.userError s!"FAIL [m5_reg1_7_ffi_diag_line]: unexpected FFI message:\n  {e.message}"

  -- === Deep S1 Batch S1-2 (C1-S1-1..12, C4-S1-2..3, SEAM-S1-1, S1-BONUS-1) ===
  -- S1-BONUS-1: `(Int, Int)` is affine (heap-allocated), NOT implicitly Copy (prevents UAF/double-free!)
  assertReject "s1_bonus_1_tuple_no_implicit_copy"
    ("format module TupMove exposing (usePair, main)\n\n" ++
     "usePair : (Int, Int) -> Int\nusePair p = let (a, b) = p in a + b\n\n" ++
     "main : Int\nmain =\n  let p = (1, 2)\n  in usePair p + usePair p\n")
    "use of moved value `p`"

  -- C1-S1-1: closure capturing `&local` passed alongside matching borrow param (directly OR inside
  -- a wrapper with an unrelated lifetime `'b`) must NOT lose `.localOwner`!
  assertReject "s1_c1_1_call_closure_local_borrow_escape"
    ("format module C1S1_1 exposing (run, escape, main)\n\n" ++
     "run : &'a String -> (Int -> Int) -> (&'a String, Int -> Int)\n" ++
     "run s f = (s, f)\n\n" ++
     "escape : &'a String -> (&'a String, Int -> Int)\n" ++
     "escape s =\n" ++
     "  let localStr = \"boom\"\n" ++
     "      r = &localStr\n" ++
     "      f = \\_n -> String.length r\n" ++
     "  in run s f\n\n" ++
     "main : Int\nmain =\n  let s = \"ok\"\n      (p, f) = escape &s\n  in String.length p + f 0\n")
    "would dangle after scope exit"
  assertReject "s1_c1_1_wrapped_closure_unrelated_lifetime_escape"
    ("format module C1S1_1b exposing (Wrap(..), sneak, escape, main)\n\n" ++
     "record Wrap 'b = { s : &'b String, f : Int -> Int }\n\n" ++
     "sneak : &'a String -> Wrap 'b -> (&'a String, Int -> Int)\n" ++
     "sneak a (Wrap { s = _, f }) = (a, f)\n\n" ++
     "escape : &'a String -> (&'a String, Int -> Int)\n" ++
     "escape a =\n" ++
     "  let other = \"x\"\n" ++
     "      localStr = \"boom\"\n" ++
     "      r = &localStr\n" ++
     "      f = \\_n -> String.length r\n" ++
     "  in sneak a (Wrap { s = &other, f = f })\n\n" ++
     "main : Int\nmain =\n  let s = \"ok\"\n      (p, f) = escape &s\n  in String.length p + f 0\n")
    "would dangle after scope exit"

  -- C1-S1-2: `foreign` with parenthesized arrow return `Int -> (Int -> Int)` rejected
  match compileModulesToCore
      [("BadFfi2.xy", "ffi module BadFfi2 exposing (f)\nforeign f \"c_f\" : Int -> (Int -> Int)\n")] with
  | .ok _ => throw <| IO.userError "FAIL [s1_c1_2_ffi_paren_arrow]: expected rejection, got ok"
  | .error e =>
    if !containsSubstr e.message "return type must be a primitive C-safe type" then
      throw <| IO.userError s!"FAIL [s1_c1_2_ffi_paren_arrow]: unexpected error: {e.message}"

  -- C1-S1-3: lifetime elision with preceding nested arrow parameter `(&String -> Int) -> &String -> &String`
  match compileToCore
      ("format module ElidNested exposing (pick, main)\n\n" ++
       "pick : (&String -> Int) -> &String -> &String\n" ++
       "pick _f s = s\n\n" ++
       "main : Int\nmain =\n  let s = \"hello\"\n  in String.length (pick (\\x -> String.length x) &s)\n") with
  | .ok _ => pure ()
  | .error e =>
    throw <| IO.userError s!"FAIL [s1_c1_3_elision_nested_arrow]: expected compile success, got:\n  {e.message}"

  -- C1-S1-4: positionally swapped explicit return lifetimes must be rejected
  assertReject "s1_c1_4_swapped_tuple_return_lifetimes"
    ("format module SwapLt exposing (swap, main)\n\n" ++
     "swap : &'a String -> &'b String -> (&'a String, &'b String)\n" ++
     "swap a b = (b, a)\n\n" ++
     "main : Int\nmain =\n  let x = \"a\"\n      y = \"b\"\n      (p, q) = swap &x &y\n  in String.length p + String.length q\n")
    "does not match declared return lifetime position"
  assertReject "s1_c1_4_swapped_record_return_lifetimes"
    ("format module SwapRecLt exposing (Pair(..), swap, main)\n\n" ++
     "record Pair 'a 'b = { fst : &'a String, snd : &'b String }\n\n" ++
     "swap : &'a String -> &'b String -> Pair 'a 'b\n" ++
     "swap a b = Pair { fst = b, snd = a }\n\n" ++
     "main : Int\nmain =\n  let x = \"a\"\n      y = \"b\"\n      Pair { fst, snd } = swap &x &y\n  in String.length fst + String.length snd\n")
    "does not match declared return lifetime position"

  -- C1-S1-5: `Unit -> Int` emits 0-arg C declaration/call `@c_seed()`; `Int -> Unit -> Int` rejected
  match compileModulesToCore
      [("BadUnitFfi.xy", "ffi module BadUnitFfi exposing (f)\nforeign f \"c_f\" : Int -> Unit -> Int\n")] with
  | .ok _ => throw <| IO.userError "FAIL [s1_c1_5_non_sole_unit_ffi]: expected rejection, got ok"
  | .error e =>
    if !containsSubstr e.message "may only use `Unit` as the sole parameter" then
      throw <| IO.userError s!"FAIL [s1_c1_5_non_sole_unit_ffi]: unexpected error: {e.message}"
  match compileModulesToCore
      [ ("SeedFfi.xy", "ffi module SeedFfi exposing (getSeed)\nforeign getSeed \"c_get_seed\" : Unit -> Int\n")
      , ("MainSeed.xy", "shell module MainSeed exposing (main)\nimport SeedFfi\nmain : Int\nmain = SeedFfi.getSeed ()\n")
      ] with
  | .error e => throw <| IO.userError s!"FAIL [s1_c1_5_unit_ffi_compile]: {e.message}"
  | .ok prog =>
    match emitLlvmModule prog with
    | .error e => throw <| IO.userError s!"FAIL [s1_c1_5_unit_ffi_llvm]: {e}"
    | .ok ll =>
      if !containsSubstr ll "declare i64 @c_get_seed()" || !containsSubstr ll "call i64 @c_get_seed()" then
        throw <| IO.userError s!"FAIL [s1_c1_5_unit_ffi_abi]: expected 0-arg C ABI `@c_get_seed()`, got:\n{ll}"

  -- C1-S1-6: nested borrowed linear record `..` must be accepted (TPat.record preserves `.borrow`)
  match compileToCore
      ("format module NestedBorrowLin exposing (Inner(..), Outer(..), readTag, main)\n\n" ++
       "linear data Tok = Tok Int\n" ++
       "linear record Inner = { tok : Tok, tag : Int }\n" ++
       "record Outer 'a = { inner : &'a Inner }\n\n" ++
       "readTag : Outer 'a -> Int\n" ++
       "readTag (Outer { inner = Inner { tag, .. } }) = tag\n\n" ++
       "discharge : Inner -> Int\n" ++
       "discharge (Inner { tok = Tok n, tag }) = n + tag\n\n" ++
       "main : Int\nmain =\n  let inn = Inner { tok = Tok 3, tag = 4 }\n      r = readTag (Outer { inner = &inn })\n  in r + discharge inn\n") with
  | .ok _ => pure ()
  | .error e =>
    throw <| IO.userError s!"FAIL [s1_c1_6_nested_borrowed_linear_rest]: expected compile success, got:\n  {e.message}"

  -- C1-S1-7 & C1-S1-8: shadowed exposed import must NOT suppress unused-import or duplicate localFnSchemes
  match compileModulesToCore
      [ ("LibShad.xy", "format module LibShad exposing (foo)\nfoo : Int\nfoo = 1\n")
      , ("MainShad.xy", "format module MainShad exposing (foo, main)\nimport LibShad exposing (foo)\nfoo : Int\nfoo = 2\nmain : Int\nmain = foo\n")
      ] with
  | .ok _ => throw <| IO.userError "FAIL [s1_c1_8_shadowed_exposed_unused]: expected unused import rejection, got ok"
  | .error e =>
    if !containsSubstr e.message "unused import `LibShad`" then
      throw <| IO.userError s!"FAIL [s1_c1_8_shadowed_exposed_unused]: unexpected error: {e.message}"

  -- C1-S1-12: per-item unused `exposing (...)` check
  match compileModulesToCore
      [ ("LibTwo.xy", "format module LibTwo exposing (usedFn, unusedFn)\nusedFn : Int\nusedFn = 1\nunusedFn : Int\nunusedFn = 2\n")
      , ("MainTwo.xy", "format module MainTwo exposing (main)\nimport LibTwo exposing (usedFn, unusedFn)\nmain : Int\nmain = usedFn\n")
      ] with
  | .ok _ => throw <| IO.userError "FAIL [s1_c1_12_unused_exposed_item]: expected rejection, got ok"
  | .error e =>
    if !containsSubstr e.message "unused exposed import `unusedFn`" then
      throw <| IO.userError s!"FAIL [s1_c1_12_unused_exposed_item]: unexpected error: {e.message}"

  -- C1-S1-10: import alias cannot shadow prelude `Maybe` / `Ordering` / `Result`
  match compileModulesToCore
      [ ("DummyM.xy", "format module DummyM exposing (x)\nx : Int\nx = 1\n")
      , ("MainAlias.xy", "format module MainAlias exposing (main)\nimport DummyM as Maybe\nmain : Int\nmain = Maybe.x\n")
      ] with
  | .ok _ => throw <| IO.userError "FAIL [s1_c1_10_shadow_maybe_alias]: expected rejection, got ok"
  | .error e =>
    if !containsSubstr e.message "cannot shadow built-in module `Maybe`" then
      throw <| IO.userError s!"FAIL [s1_c1_10_shadow_maybe_alias]: unexpected error: {e.message}"

  -- C1-S1-11: `linear a` rejected in `data` and `record` declarations
  assertReject "s1_c1_11_linear_var_in_data"
    "format module LinData exposing (Wrap(..), main)\ndata Wrap a = Wrap (linear a)\nmain : Int\nmain = 0\n"
    "only allowed in top-level function type signatures"
  assertReject "s1_c1_11_linear_var_in_record"
    "format module LinRec exposing (Wrap(..), main)\nrecord Wrap a = { v : linear a }\nmain : Int\nmain = 0\n"
    "only allowed in top-level function type signatures"

  -- C4-S1-2: qualified `Mod.Type`, `Mod.Ctor`, `Mod.Rec` in signatures, patterns, and literals (and opaque rejected!)
  let modDataSrc :=
    "format module Geo exposing (Shape(..), Pt(..), Secret, mkSecret)\n\n" ++
    "data Shape = Circle Int | Square Int\n" ++
    "record Pt = { x : Int, y : Int }\n" ++
    "record Secret = { v : Int }\n\n" ++
    "mkSecret : Int -> Secret\nmkSecret n = Secret { v = n }\n"
  let modUserSrc :=
    "format module GeoUser exposing (area, sumPt, keepSec, main)\nimport Geo\n\n" ++
    "area : Geo.Shape -> Int\n" ++
    "area s =\n  case s\n    | Geo.Circle r -> r * r\n    | Geo.Square w -> w * w\n\n" ++
    "sumPt : Geo.Pt -> Int\n" ++
    "sumPt (Geo.Pt { x, y }) = x + y\n\n" ++
    "keepSec : Geo.Secret -> Int\n" ++
    "keepSec _s = 1\n\n" ++
    "main : Int\n" ++
    "main = area (Geo.Circle 3) + sumPt (Geo.Pt { x = 4, y = 5 }) + keepSec (Geo.mkSecret 9)\n"
  match compileModulesToCore [("Geo.xy", modDataSrc), ("GeoUser.xy", modUserSrc)] with
  | .error e => throw <| IO.userError s!"FAIL [s1_c4_2_qual_types_ctors_records]: {e.message}"
  | .ok prog =>
    match evalMain prog with
    | .ok (.int 19) => pure ()
    | other => throw <| IO.userError s!"FAIL [s1_c4_2_qual_types_ctors_records]: expected 19, got {repr other}"
  match compileModulesToCore
      [ ("Geo.xy", modDataSrc)
      , ("GeoBad.xy", "format module GeoBad exposing (main)\nimport Geo\nmain : Int\nmain = let Geo.Secret { v } = Geo.mkSecret 1 in v\n")
      ] with
  | .ok _ => throw <| IO.userError "FAIL [s1_c4_2_qual_opaque_rec_rejected]: expected rejection, got ok"
  | .error e =>
    if !containsSubstr e.message "opaque record" then
      throw <| IO.userError s!"FAIL [s1_c4_2_qual_opaque_rec_rejected]: unexpected error: {e.message}"

  -- C4-S1-3: `&Array Int` and `&'a Maybe Int` parse without extra parentheses
  match compileToCore
      ("format module BorrowAppTy exposing (lenArr, peekMaybe, main)\n\n" ++
       "lenArr : &Array Int -> Int\nlenArr xs = Array.length xs\n\n" ++
       "peekMaybe : &'a Maybe Int -> Int\n" ++
       "peekMaybe m =\n  case m\n    | Nothing -> 0\n    | Just n -> n\n\n" ++
       "main : Int\nmain =\n  let xs = [1, 2, 3]\n      m = Just 10\n  in lenArr &xs + peekMaybe &m\n") with
  | .error e => throw <| IO.userError s!"FAIL [s1_c4_3_borrow_tyapp]: {e.message}"
  | .ok prog =>
    match evalMain prog with
    | .ok (.int 13) => pure ()
    | other => throw <| IO.userError s!"FAIL [s1_c4_3_borrow_tyapp]: expected 13, got {repr other}"

  -- SEAM-S1-1: invalid `main` signatures rejected at compile time (wrong arity or linear return!)
  assertReject "s1_seam_1_main_with_int_param"
    "format module BadMain1 exposing (main)\nmain : Int -> Int\nmain x = x\n"
    "invalid `main` entry-point signature"
  assertReject "s1_seam_1_main_returns_linear_file"
    "shell module BadMain2 exposing (main)\nmain : Result IoError File\nmain = File.openRead &\"/dev/null\"\n"
    "`main` cannot return a linear type"
  assertReject "s1_c4_6_main_nonprintable_tuple"
    "format module BadMain3 exposing (main)\nmain : (Int, Int)\nmain = (1, 2)\n"
    "not a printable entry-point type"

  -- REG-S1A-3: positional explicit return lifetime checks cover `.call`, `.arrayLit`, `.lambda`,
  -- nested `.letIn`, AND accept valid destructuring `let (x, y) = (a, b) in (x, y)`!
  assertReject "reg_s1a_3_swap_via_id_call"
    ("format module SwapCall exposing (idStr, swap, main)\n\n" ++
     "idStr : &'x String -> &'x String\nidStr s = s\n\n" ++
     "swap : &'a String -> &'b String -> (&'a String, &'b String)\n" ++
     "swap a b = (idStr b, idStr a)\n\nmain : Int\nmain = 0\n")
    "does not match declared return lifetime position"
  assertReject "reg_s1a_3_swap_via_lambda_capture"
    ("format module SwapLam exposing (swap, main)\n\n" ++
     "swap : &'a String -> &'b String -> (&'a String, &'b String)\n" ++
     "swap a b = ((\\_x -> b) 0, a)\n\nmain : Int\nmain = 0\n")
    "does not match declared return lifetime position"
  assertReject "reg_s1a_3_swap_via_array_lit"
    ("format module SwapArr exposing (swap, main)\n\n" ++
     "swap : &'a String -> &'b String -> (Array (&'a String), Array (&'b String))\n" ++
     "swap a b = ([b], [a])\n\nmain : Int\nmain = 0\n")
    "does not match declared return lifetime position"
  assertReject "reg_s1a_3_swap_via_nested_let"
    ("format module SwapLet exposing (swap, main)\n\n" ++
     "swap : &'a String -> &'b String -> (&'a String, &'b String)\n" ++
     "swap a b =\n  let x =\n        let _ = 0\n        in b\n  in (x, a)\n\nmain : Int\nmain = 0\n")
    "does not match declared return lifetime position"
  match compileToCore
      ("format module ValidDestrLt exposing (selectFirst, idPair, main)\n\n" ++
       "selectFirst : &'x String -> &'y String -> &'x String\nselectFirst x _y = x\n\n" ++
       "idPair : &'a String -> &'b String -> (&'a String, &'b String)\n" ++
       "idPair a b =\n  let (x, y) = (a, b)\n  in (selectFirst x y, y)\n\n" ++
       "main : Int\nmain =\n  let s1 = \"hi\"\n      s2 = \"bye\"\n      (r1, r2) = idPair &s1 &s2\n  in String.length r1 + String.length r2\n") with
  | .error e => throw <| IO.userError s!"FAIL [reg_s1a_3_valid_destructure_and_selectFirst]: {e.message}"
  | .ok prog =>
    match evalMain prog with
    | .ok (.int 5) => pure ()
    | other => throw <| IO.userError s!"FAIL [reg_s1a_3_valid_destructure_and_selectFirst]: expected 5, got {repr other}"

  -- REG-S1R2-2 & REG-S1R2-3: PosOrigins.fn closure-capture soundness, polymorphic tvBinds,
  -- checkExpr outer-borrow-only stripping, recordUpdate/caseOf, and higher-order acceptance!
  assertReject "reg_s1r2_2_scalar_lambda_captures_borrow"
    ("format module ScalarCap exposing (makeClos, main)\n\n" ++
     "makeClos : &'a String -> (&'a String, Int -> Int)\n" ++
     "makeClos a = (a, \\_x -> String.length a)\n\nmain : Int\nmain = 0\n")
    "returned closure captures borrow lifetime"
  assertReject "reg_s1r2_2_poly_pair_closure_capture_other_lt"
    ("format module PolyPairCap exposing (pairPoly, bad, main)\n\n" ++
     "pairPoly : &'x String -> t -> (&'x String, t)\n" ++
     "pairPoly x y = (x, y)\n\n" ++
     "bad : &'a String -> &'b String -> (&'b String, Int -> Int)\n" ++
     "bad a b = pairPoly b (\\_x -> String.length a)\n\nmain : Int\nmain = 0\n")
    "returned closure captures borrow lifetime `'a` not declared"
  assertReject "reg_s1r2_2_poly_pair_closure_capture_same_lt"
    ("format module PolyPairCap2 exposing (pairPoly, bad, main)\n\n" ++
     "pairPoly : &'x String -> t -> (&'x String, t)\n" ++
     "pairPoly x y = (x, y)\n\n" ++
     "bad : &'a String -> (&'a String, Int -> Int)\n" ++
     "bad a = pairPoly a (\\_x -> String.length a)\n\nmain : Int\nmain = 0\n")
    "returned closure captures borrow lifetime"
  assertReject "reg_s1r2_2_dropFirst_closure_launder_uaf"
    ("format module DropFirstUaf exposing (dropFirst, bad, main)\n\n" ++
     "dropFirst : (&'a String, Int -> Int) -> (Int -> Int)\n" ++
     "dropFirst (_, g) = g\n\n" ++
     "bad : &'a String -> &'b String -> (&'b String, Int -> Int)\n" ++
     "bad a b = (b, dropFirst (a, \\_x -> String.length a))\n\nmain : Int\nmain = 0\n")
    "returned closure captures borrow lifetime `'a` not declared"
  assertReject "reg_s1r2_2_idFn_closure_capture"
    ("format module IdFnCap exposing (idFn, bad, main)\n\n" ++
     "idFn : (Int -> Int) -> (Int -> Int)\n" ++
     "idFn g = g\n\n" ++
     "bad : &'a String -> (&'a String, Int -> Int)\n" ++
     "bad a = (a, idFn (\\_x -> String.length a))\n\nmain : Int\nmain = 0\n")
    "returned closure captures borrow lifetime"
  assertReject "reg_s1r2_2_swap_via_record_update"
    ("format module SwapRecUpd exposing (Pair(..), swap, main)\n\n" ++
     "record Pair 'a 'b = { x : &'a String, y : &'b String }\n\n" ++
     "swap : &'a String -> &'b String -> Pair 'a 'b\n" ++
     "swap a b =\n  let p = Pair { x = a, y = b }\n  in { p | x = b, y = a }\n\nmain : Int\nmain = 0\n")
    "does not match declared return lifetime position"
  assertReject "reg_s1r2_2_swap_via_case_of"
    ("format module SwapCase exposing (swap, main)\n\n" ++
     "swap : &'a String -> &'b String -> (&'a String, &'b String)\n" ++
     "swap a b =\n  case True\n    | True -> (b, a)\n    | False -> (a, b)\n\nmain : Int\nmain = 0\n")
    "does not match declared return lifetime position"
  assertReject "reg_s1r2_3_reject_swapped_local_clos"
    ("format module SwapLocalClos exposing (bad, main)\n\n" ++
     "bad : &'a String -> &'b String -> (&'a String, &'b String)\n" ++
     "bad a b =\n  let f = \\_x -> (b, a)\n  in f 0\n\nmain : Int\nmain = 0\n")
    "does not match declared return lifetime position"
  assertReject "reg_s1r2_3_reject_swapped_par_join"
    ("format module SwapParJoin exposing (bad, main)\n\n" ++
     "import Std.Par\n\nbad : &'a String -> &'b String -> (&'a String, &'b String)\n" ++
     "bad a b = Par.join (\\_u -> b) (\\_u -> a)\n\nmain : Int\nmain = 0\n")
    "does not match declared return lifetime position"
  match compileToCore
      ("format module ValidHigherOrderLt exposing (useFn, useBorrowFn, useLocalClos, useParJoin, main)\n\n" ++
       "import Std.Par\n\nuseFn : (Int -> (&'a String, &'b String)) -> (&'a String, &'b String)\n" ++
       "useFn f = f 0\n\n" ++
       "useBorrowFn : &'r (Int -> (&'a String, &'b String)) -> (&'a String, &'b String)\n" ++
       "useBorrowFn f = f 0\n\n" ++
       "useLocalClos : &'a String -> &'b String -> (&'a String, &'b String)\n" ++
       "useLocalClos a b =\n  let f = \\_x -> (a, b)\n  in f 0\n\n" ++
       "useParJoin : &'a String -> &'b String -> (&'a String, &'b String)\n" ++
       "useParJoin a b = Par.join (\\_u -> a) (\\_u -> b)\n\n" ++
       "main : Int\nmain =\n" ++
       "  let s1 = \"hi\"\n" ++
       "      s2 = \"bye\"\n" ++
       "      r1 = &s1\n" ++
       "      r2 = &s2\n" ++
       "      (a1, b1) = useFn (\\_n -> (r1, r2))\n" ++
       "      g = \\_n -> (r1, r2)\n" ++
       "      (a2, b2) = useBorrowFn &g\n" ++
       "      (a3, b3) = useLocalClos r1 r2\n" ++
       "      (a4, b4) = useParJoin r1 r2\n" ++
       "  in String.length a1 + String.length b1 + String.length a2 + String.length b2 +\n" ++
       "     String.length a3 + String.length b3 + String.length a4 + String.length b4\n") with
  | .error e => throw <| IO.userError s!"FAIL [reg_s1r2_3_valid_higher_order_lt]: {e.message}"
  | .ok prog =>
    match evalMain prog with
    | .ok (.int 20) => pure ()
    | other => throw <| IO.userError s!"FAIL [reg_s1r2_3_valid_higher_order_lt]: expected 20, got {repr other}"

  -- REG-S1R3-1..6: Directed Region-Flow lifetime & closure-capture regression suite!
  -- REG-S1R3-1: polymorphic identity lambda, multi-ctor ADT (`Maybe`), Arena, Array (zero `.leaf` flattening!)
  assertReject "reg_s1r3_1_id_lambda_swap_pair"
    ("format module IdLamSwap exposing (bad, main)\n\n" ++
     "bad : &'a String -> &'b String -> (&'a String, &'b String)\n" ++
     "bad a b = (\\p -> p) (b, a)\n\nmain : Int\nmain = 0\n")
    "does not match declared return lifetime position"
  assertReject "reg_s1r3_1_id_lambda_closure_capture"
    ("format module IdLamCap exposing (bad, main)\n\n" ++
     "bad : &'a String -> (&'a String, Int -> Int)\n" ++
     "bad a = (\\p -> p) (a, \\_x -> String.length a)\n\nmain : Int\nmain = 0\n")
    "returned closure captures borrow lifetime"
  assertReject "reg_s1r3_1_maybe_multi_ctor_swap"
    ("format module MaybeSwap exposing (idMaybe, bad, main)\n\n" ++
     "idMaybe : Maybe t -> Maybe t\n" ++
     "idMaybe m = m\n\n" ++
     "bad : &'a String -> &'b String -> Maybe (&'a String, &'b String)\n" ++
     "bad a b = idMaybe (Just (b, a))\n\nmain : Int\nmain = 0\n")
    "does not match declared return lifetime position"
  assertReject "reg_s1r3_1_arena_get_swap"
    ("format module ArenaSwap exposing (bad, main)\n\n" ++
     "import Std.Arena exposing (Arena, ArenaId)\n\nbad : &'a (Arena (&'b String, &'a String)) -> ArenaId (&'b String, &'a String) -> (&'a String, &'b String)\n" ++
     "bad ar id = copy (Arena.get ar id)\n\nmain : Int\nmain = 0\n")
    "does not match declared return lifetime position"
  assertReject "reg_s1r3_1_slotmap_get_swap"
    ("format module SlotMapSwap exposing (bad, main)\n\n" ++
     "import Std.SlotMap exposing (SlotMap, SlotId)\n\nbad : &'a (SlotMap (&'b String, &'a String)) -> SlotId (&'b String, &'a String) -> Maybe (&'a String, &'b String)\n" ++
     "bad sm id =\n" ++
     "  case SlotMap.get sm id\n" ++
     "    | Just p -> Just (copy p)\n" ++
     "    | Nothing -> Nothing\n\nmain : Int\nmain = 0\n")
    "does not match declared return lifetime position"
  assertReject "reg_s1r3_1_gcarena_tryget_swap"
    ("format module GcArenaSwap exposing (bad, main)\n\n" ++
     "import Std.GcArena exposing (GcArena, GcId)\n\nbad : &'a (GcArena (&'b String, &'a String)) -> GcId (&'b String, &'a String) -> Maybe (&'a String, &'b String)\n" ++
     "bad gc id =\n" ++
     "  case GcArena.tryGet gc id\n" ++
     "    | Just p -> Just (copy p)\n" ++
     "    | Nothing -> Nothing\n\nmain : Int\nmain = 0\n")
    "does not match declared return lifetime position"
  assertReject "reg_s1r3_1_array_lit_swap"
    ("format module ArrSwap exposing (bad, main)\n\n" ++
     "bad : &'a String -> &'b String -> Array (&'a String, &'b String)\n" ++
     "bad a b = [(b, a)]\n\nmain : Int\nmain = 0\n")
    "does not match declared return lifetime position"
  -- REG-S1R3-2: curried closures (`idCurried`, `makePair` curried bypass)
  assertReject "reg_s1r3_2_idCurried_nested_fn_cap"
    ("format module IdCurriedCap exposing (idCurried, bad, main)\n\n" ++
     "idCurried : (Int -> (Int -> Int)) -> (Int -> (Int -> Int))\n" ++
     "idCurried f = f\n\n" ++
     "bad : &'a String -> (&'a String, Int -> Int)\n" ++
     "bad a =\n  let cur = idCurried (\\_x -> \\_y -> String.length a)\n  in (a, cur 0)\n\nmain : Int\nmain = 0\n")
    "returned closure captures borrow lifetime"
  assertReject "reg_s1r3_2_curried_return_swap"
    ("format module CurriedSwap exposing (bad, main)\n\n" ++
     "bad : &'a String -> &'b String -> (Int -> (Int -> (&'a String, &'b String)))\n" ++
     "bad a b = \\_x -> \\_y -> (b, a)\n\nmain : Int\nmain = 0\n")
    "does not match declared return lifetime position"
  -- REG-S1R3-3: higher-order callback param swaps & callback closure captures (`Par.map`, `applyWith*`)
  assertReject "reg_s1r3_3_callback_param_swap"
    ("format module CbSwap exposing (applyWithPair, bad, main)\n\n" ++
     "applyWithPair : t1 -> t2 -> (t1 -> t2 -> r) -> r\n" ++
     "applyWithPair x y f = f x y\n\n" ++
     "bad : &'a String -> &'b String -> (&'a String, &'b String)\n" ++
     "bad a b = applyWithPair a b (\\x y -> (y, x))\n\nmain : Int\nmain = 0\n")
    "does not match declared return lifetime position"
  assertReject "reg_s1r3_3_callback_closure_capture"
    ("format module CbCap exposing (applyWith, bad, main)\n\n" ++
     "applyWith : t -> (t -> r) -> r\n" ++
     "applyWith x f = f x\n\n" ++
     "bad : &'a String -> (&'a String, Int -> Int)\n" ++
     "bad a = (a, applyWith a (\\x -> \\_n -> String.length x))\n\nmain : Int\nmain = 0\n")
    "returned closure captures borrow lifetime"
  assertReject "reg_s1r3_3_par_map_callback_capture"
    ("format module ParMapCap exposing (bad, main)\n\n" ++
     "import Std.Par\n\nbad : &'a (Array String) -> (&'a (Array String), Array (Int -> Int))\n" ++
     "bad xs = (xs, Par.map xs (\\x -> \\_n -> String.length x))\n\nmain : Int\nmain = 0\n")
    "returned closure captures borrow lifetime"
  -- REG-S1R3-4: multi-segment nested `recordUpdate` swaps & nested closure-field captures
  assertReject "reg_s1r3_4_nested_record_update_swap"
    ("format module NestedRecSwap exposing (Inner(..), Outer(..), bad, main)\n\n" ++
     "record Inner 'a 'b = { x : &'a String, y : &'b String }\n" ++
     "record Outer 'a 'b = { inner : Inner 'a 'b }\n\n" ++
     "bad : &'a String -> &'b String -> Outer 'a 'b\n" ++
     "bad a b =\n" ++
     "  let o = Outer { inner = Inner { x = a, y = b } }\n" ++
     "  in { o | inner.x = b, inner.y = a }\n\nmain : Int\nmain = 0\n")
    "does not match declared return lifetime position"
  assertReject "reg_s1r3_4_nested_record_update_closure_cap"
    ("format module NestedRecCap exposing (Inner(..), Outer(..), bad, main)\n\n" ++
     "record Inner 'a = { s : &'a String, f : Int -> Int }\n" ++
     "record Outer 'a = { inner : Inner 'a }\n\n" ++
     "bad : &'a String -> Outer 'a\n" ++
     "bad a =\n" ++
     "  let o = Outer { inner = Inner { s = a, f = \\_x -> 0 } }\n" ++
     "  in { o | inner.f = \\_x -> String.length a }\n\nmain : Int\nmain = 0\n")
    "returned closure captures borrow lifetime"
  -- Additional adversarial soundness tests: polymorphic capture smuggling, contravariant closure
  -- smuggling, Dual record closure fields, and invariant Channel endpoint swap!
  assertReject "reg_s1r3_capture_poly_into_monomorphic_fn"
    ("format module CapPoly exposing (capturePoly, bad, main)\n\n" ++
     "capturePoly : t -> (Int -> Int)\n" ++
     "capturePoly x = \\_z -> let _ = copy x in 0\n\n" ++
     "bad : &'a String -> (&'a String, Int -> Int)\n" ++
     "bad a = (a, capturePoly a)\n\nmain : Int\nmain = 0\n")
    "returned closure captures borrow lifetime"
  assertReject "reg_s1r3_smuggle_contravariant_fn_cap"
    ("format module SmuggleFn exposing (smuggleFn, main)\n\n" ++
     "smuggleFn : &'a String -> (&'a String -> Int) -> (&'a String, Int -> Int)\n" ++
     "smuggleFn a g = (a, \\_z -> let s = \"hi\" in g &s)\n\nmain : Int\nmain = 0\n")
    "returned closure captures borrow lifetime"
  assertReject "reg_s1r3_smuggle_contravariant_record_cap"
    ("format module SmuggleRec exposing (ContraWrap(..), smuggle, main)\n\n" ++
     "record ContraWrap 'a = { f : &'a String -> Int }\n\n" ++
     "smuggle : &'a String -> &'b String -> ContraWrap 'a -> (&'a String, ContraWrap 'b)\n" ++
     "smuggle a _b c =\n  let g = c.f\n  in (a, ContraWrap { f = \\x -> g x })\n\nmain : Int\nmain = 0\n")
    "returned closure captures borrow lifetime"
  assertReject "reg_s1r3_dual_record_bad_pure_field"
    ("format module DualBad exposing (Dual(..), bad, main)\n\n" ++
     "record Dual 'a = { f : Int -> Int, g : Int -> &'a String }\n\n" ++
     "bad : &'a String -> Dual 'a\n" ++
     "bad a = Dual { f = \\_x -> String.length a, g = \\_x -> a }\n\nmain : Int\nmain = 0\n")
    "returned closure captures borrow lifetime"
  assertReject "reg_s1r3_channel_invariant_swap"
    ("shell module ChanSwap exposing (bad, main)\n\n" ++
     "import Std.Channel\n\nbad : &'a String -> &'b String -> (&'a String, &'b String)\n" ++
     "bad a b =\n" ++
     "  let (tx, rx) = Channel.new ()\n" ++
     "      (tx, _) = Channel.send tx (b, a)\n" ++
     "      _ = Channel.closeSender tx\n" ++
     "      (rx, m) = Channel.recv rx\n" ++
     "      _ = Channel.closeReceiver rx\n" ++
     "  in case m\n" ++
     "       | Just p -> p\n" ++
     "       | Nothing -> (a, b)\n\nmain : Console -> Console\nmain c = c\n")
    "does not match declared return lifetime position"
  -- REG-S1R3-5 & REG-S1R3-6 positive acceptance tests (zero false positives!):
  -- `selectFirst b a`, `Par.join` pure sibling closure, `pairClos`, `Task.scope` pure sibling,
  -- `Dual` record valid field capture, `fixSwap` full overwrite, `applyWithPair` valid order,
  -- local `case` borrow join!
  match compileToCore
      ("shell module ValidRegionFlow exposing (Pair(..), Dual(..), selectFirst, pairClos, applyWithPair, okSelect, okParJoin, okPairClos, okTaskScope, okDual, okFixSwap, okApply, okLocalJoin, main)\n\n" ++
       "import Std.Par\nimport Std.Task\n\nrecord Pair 'a 'b = { x : &'a String, y : &'b String }\n" ++
       "record Dual 'a = { f : Int -> Int, g : Int -> &'a String }\n\n" ++
       "selectFirst : &'a String -> t -> &'a String\n" ++
       "selectFirst x _y = x\n\n" ++
       "pairClos : (Int -> &'a String) -> (Int -> (Int -> Int)) -> (&'a String, Int -> Int)\n" ++
       "pairClos f g = (f 0, g 0)\n\n" ++
       "applyWithPair : t1 -> t2 -> (t1 -> t2 -> r) -> r\n" ++
       "applyWithPair x y f = f x y\n\n" ++
       "okSelect : &'a String -> &'b String -> &'b String\n" ++
       "okSelect a b = selectFirst b a\n\n" ++
       "okParJoin : &'a String -> (&'a String, Int -> Int)\n" ++
       "okParJoin a = Par.join (\\_u -> a) (\\_u -> \\_y -> 7)\n\n" ++
       "okPairClos : &'a String -> (&'a String, Int -> Int)\n" ++
       "okPairClos a = pairClos (\\_x -> a) (\\_y -> \\_z -> 11)\n\n" ++
       "okTaskScope : &'a String -> (&'a String, Int -> Int)\n" ++
       "okTaskScope a = Task.scope (\\sc -> (sc, (a, \\_x -> 13)))\n\n" ++
       "okDual : &'a String -> Dual 'a\n" ++
       "okDual a = Dual { f = \\_x -> 5, g = \\_x -> a }\n\n" ++
       "okFixSwap : &'a String -> &'b String -> Pair 'a 'b\n" ++
       "okFixSwap a b =\n" ++
       "  let p = Pair { x = b, y = a }\n" ++
       "  in { p | x = a, y = b }\n\n" ++
       "okApply : &'a String -> &'b String -> (&'a String, &'b String)\n" ++
       "okApply a b = applyWithPair a b (\\x y -> (x, y))\n\n" ++
       "okLocalJoin : &'a String -> &'b String -> Int\n" ++
       "okLocalJoin a b =\n" ++
       "  let s = case True\n" ++
       "            | True -> a\n" ++
       "            | False -> b\n" ++
       "  in String.length s\n\n" ++
       "main : Console -> Console\nmain c =\n" ++
       "  let s1 = \"hi\"\n" ++
       "      s2 = \"bye\"\n" ++
       "      r1 = okSelect &s1 &s2\n" ++
       "      (r2, f2) = okParJoin &s1\n" ++
       "      (r3, f3) = okPairClos &s1\n" ++
       "      (r4, f4) = okTaskScope &s1\n" ++
       "      d = okDual &s1\n" ++
       "      p = okFixSwap &s1 &s2\n" ++
       "      (a5, b5) = okApply &s1 &s2\n" ++
       "      lj = okLocalJoin &s1 &s2\n" ++
       "      tot = String.length r1 + String.length r2 + f2 0 + String.length r3 + f3 0 +\n" ++
       "            String.length r4 + f4 0 + (d.f) 0 + String.length ((d.g) 0) +\n" ++
       "            String.length p.x + String.length p.y + String.length a5 + String.length b5 + lj\n" ++
       "  in Console.print c &(String.fromInt tot)\n") with
  | .error e => throw <| IO.userError s!"FAIL [reg_s1r3_valid_region_flow]: {e.message}"
  | .ok _ => pure ()

  -- === Stage 1 rejections: explicit `Eq a =>` syntax, strict written contracts, principal Affine/Linear inference ===
  assertReject "stage1_eq_unknown_typeclass"
    "core module M exposing (main)\n\nf : Show a => a -> Bool\nf _x = True\n\nmain = 0\n"
    "no user-defined type classes"
  assertReject "stage1_eq_paren_unknown_typeclass"
    "core module M exposing (main)\n\nf : (Eq a, Num b) => a -> b -> Bool\nf x _y = x == x\n\nmain = 0\n"
    "no user-defined type classes"
  assertReject "stage1_eq_unused_constraint"
    "core module M exposing (main)\n\nf : Eq z => a -> a\nf x = x\n\nmain = f 1\n"
    "unused `Eq` constraint on `z`"
  assertReject "stage1_eq_linear_conflict"
    "core module M exposing (main)\n\nf : Eq a => linear a -> Bool\nf _x = True\n\nmain = 0\n"
    "cannot combine `Eq` and `linear`"
  assertReject "stage1_eq_duplicate_constraint"
    "core module M exposing (main)\n\nf : (Eq a, Eq a) => a -> a -> Bool\nf x y = x == y\n\nmain = f 1 1\n"
    "duplicate `Eq a` constraint"
  assertReject "stage1_eq_empty_constraint_list"
    "core module M exposing (main)\n\nf : () => Int -> Int\nf x = x\n\nmain = f 1\n"
    "empty constraint list"
  assertReject "stage1_unannot_drop_param_rejects_linear"
    "core module M exposing (main)\n\nlinear data Tx = Tx Int\n\ndropIt _x = 0\n\nmain = dropIt (Tx 5)\n"
    "where a non-linear (affine) type is required"
  assertReject "stage1_unannot_branch_drop_rejects_linear"
    "core module M exposing (main)\n\nlinear data Tx = Tx Int\n\npick b x y =\n  case b\n    | True -> x\n    | False -> y\n\ncommit (Tx n) = n\n\nmain = commit (pick True (Tx 1) (Tx 2))\n"
    "where a non-linear (affine) type is required"
  assertReject "stage1_unannot_closure_capture_rejects_linear"
    "core module M exposing (main)\n\nlinear data Tx = Tx Int\n\nmkConst x = \\_u -> x\n\ncommit (Tx n) = n\n\nmain =\n  let f = mkConst (Tx 5)\n  in commit (f 0)\n"
    "where a non-linear (affine) type is required"
  assertReject "stage1_unannot_copy_rejects_linear"
    "core module M exposing (main)\n\nlinear data Tx = Tx Int\n\ndupCopy x = (copy x, x)\n\nmain =\n  let (Tx a, Tx b) = dupCopy (Tx 1)\n  in a + b\n"
    "where a non-linear (affine) type is required"
  assertReject "stage1_unannot_eq_rejects_linear"
    "core module M exposing (main)\n\nlinear data Tx = Tx Int\n\nisEq x y = x == y\n\nmain = isEq (Tx 1) (Tx 1)\n"
    "does not opt in to `Eq`"
  assertReject "stage1_unannot_local_borrow_escape_rejected"
    "format module M exposing (main)\n\nbad _n =\n  let s = \"hi\"\n  in &s\n\nmain = String.length (bad 0)\n"
    "cannot return borrow referencing local variable"

  -- === Stage 2 rejections: typed heap handles prevent cross-type handle confusion ===
  assertReject "stage2_arena_id_type_mismatch"
    ("format module M exposing (main)\n\n" ++
     "import Std.Arena\n\nmain : Int\nmain =\n" ++
     "  let (a1, id1) = Arena.alloc (Arena.new ()) 42\n" ++
     "      (a2, _id2) = Arena.alloc (Arena.new ()) \"hi\"\n" ++
     "      _ = a1\n" ++
     "  in String.length (Arena.get &a2 id1)\n")
    "type mismatch"
  assertReject "stage2_slot_id_type_mismatch"
    ("format module M exposing (main)\n\n" ++
     "import Std.SlotMap\n\nmain : Int\nmain =\n" ++
     "  let (m1, id1) = SlotMap.insert (SlotMap.new ()) 42\n" ++
     "      (m2, _id2) = SlotMap.insert (SlotMap.new ()) \"hi\"\n" ++
     "      _ = m1\n" ++
     "  in case SlotMap.get &m2 id1\n" ++
     "    | Just s -> String.length s\n" ++
     "    | Nothing -> 0\n")
    "type mismatch"
  assertReject "stage2_gc_id_type_mismatch"
    ("format module M exposing (main)\n\n" ++
     "import Std.GcArena\n\nmain : Int\nmain =\n" ++
     "  let (g1, id1) = GcArena.alloc (GcArena.new ()) 42\n" ++
     "      (g2, _id2) = GcArena.alloc (GcArena.new ()) \"hi\"\n" ++
     "      _ = g1\n" ++
     "  in String.length (GcArena.get &g2 id1)\n")
    "type mismatch"

  -- === Stage 3 rejections: layer confinement, linear channel/scope discipline, scoped borrow safety ===
  assertReject "stage3_task_scope_forbidden_in_pure"
    "format module M exposing (main)\n\nmain : Int\nmain = Task.scope (\\sc -> (sc, 1))\n"
    "only permitted in a `shell` module"
  assertReject "stage3_channel_forbidden_in_core"
    ("core module M exposing (main)\n\n" ++
     "main : Int\nmain =\n" ++
     "  let (tx, rx) = Channel.new ()\n" ++
     "      _ = Channel.closeSender tx\n" ++
     "      _ = Channel.closeReceiver rx\n" ++
     "  in 0\n")
    "only permitted in a `shell` module"
  assertReject "stage3_oneshot_forbidden_in_pure"
    ("format module M exposing (main)\n\n" ++
     "main : Int\nmain =\n" ++
     "  let (rep, aw) = Oneshot.new ()\n" ++
     "      _ = Oneshot.send rep 1\n" ++
     "  in Oneshot.recv aw\n")
    "only permitted in a `shell` module"
  assertReject "stage3_reqchannel_forbidden_in_pure"
    ("format module M exposing (main)\n\n" ++
     "main : Int\nmain =\n" ++
     "  let (tx, rx) = ReqChannel.new ()\n" ++
     "      _ = ReqChannel.closeSender tx\n" ++
     "      _ = ReqChannel.closeReceiver rx\n" ++
     "  in 0\n")
    "only permitted in a `shell` module"
  assertReject "stage3_linear_sender_undischarged"
    ("shell module M exposing (main)\n\n" ++
     "import Std.Channel\n\nmain : Console -> Console\nmain c =\n" ++
     "  let (_tx, rx) = Channel.new ()\n" ++
     "      (rx, _m) = Channel.tryRecv rx\n" ++
     "      _ = Channel.closeReceiver rx\n" ++
     "  in c\n")
    "linear value"
  assertReject "stage3_linear_receiver_undischarged"
    ("shell module M exposing (main)\n\n" ++
     "import Std.Channel\n\nmain : Console -> Console\nmain c =\n" ++
     "  let (tx, _rx) = Channel.new ()\n" ++
     "      (tx, _ok) = Channel.send tx 1\n" ++
     "      _ = Channel.closeSender tx\n" ++
     "  in c\n")
    "linear value"
  assertReject "stage3_linear_sender_double_close"
    ("shell module M exposing (main)\n\n" ++
     "import Std.Channel\n\nmain : Console -> Console\nmain c =\n" ++
     "  let (tx, rx) = Channel.new ()\n" ++
     "      (tx, _ok) = Channel.send tx 1\n" ++
     "      _ = Channel.closeSender tx\n" ++
     "      _ = Channel.closeSender tx\n" ++
     "      _ = Channel.closeReceiver rx\n" ++
     "  in c\n")
    "use of moved value `tx`"
  assertReject "stage3_linear_reply_undischarged"
    ("shell module M exposing (main)\n\n" ++
     "import Std.Oneshot\n\nmain : Console -> Console\nmain c =\n" ++
     "  let (_rep, aw) = Oneshot.new ()\n" ++
     "      n = Oneshot.recv aw\n" ++
     "  in Console.print c &(String.fromInt n)\n")
    "linear value"
  assertReject "stage3_linear_awaiter_undischarged"
    ("shell module M exposing (main)\n\n" ++
     "import Std.Oneshot\n\nmain : Console -> Console\nmain c =\n" ++
     "  let (rep, _aw) = Oneshot.new ()\n" ++
     "      _ = Oneshot.send rep 1\n" ++
     "  in c\n")
    "linear value"
  assertReject "stage3_linear_req_sender_undischarged"
    ("shell module M exposing (main)\n\n" ++
     "import Std.ReqChannel\n\nmain : Console -> Console\nmain c =\n" ++
     "  let (_tx, rx) = ReqChannel.new ()\n" ++
     "      (rx, _m) = ReqChannel.accept rx\n" ++
     "      _ = ReqChannel.closeReceiver rx\n" ++
     "  in c\n")
    "linear value"
  assertReject "stage3_linear_scope_undischarged"
    ("shell module M exposing (main)\n\n" ++
     "import Std.Task exposing (Scope)\n\nbad : Scope -> Int\nbad _sc = 1\n\n" ++
     "main : Console -> Console\nmain c = c\n")
    "linear value"
  assertReject "stage3_spawn_borrow_inner_local_rejected"
    ("shell module M exposing (main)\n\n" ++
     "import Std.Task\n\nmain : Console -> Console\nmain c =\n" ++
     "  let n = Task.scope (\\sc ->\n" ++
     "    let inner = \"dangling\"\n" ++
     "        r = &inner\n" ++
     "        sc = Task.spawn sc () (\\_u -> let _ = String.length r in ())\n" ++
     "    in (sc, 1))\n" ++
     "  in Console.print c &(String.fromInt n)\n")
    "spawned task cannot borrow local variable `inner` declared inside `Task.scope`"
  assertReject "stage3_spawn_via_helper_borrow_inner_local_rejected"
    ("shell module M exposing (main)\n\n" ++
     "import Std.Task exposing (Scope)\n\nspawnReader : Scope -> &'a String -> Scope\n" ++
     "spawnReader sc s = Task.spawn sc () (\\_u -> let _ = String.length s in ())\n\n" ++
     "main : Console -> Console\nmain c =\n" ++
     "  let n = Task.scope (\\sc ->\n" ++
     "    let inner = \"dangling_via_helper\"\n" ++
     "        sc = spawnReader sc &inner\n" ++
     "    in (sc, 1))\n" ++
     "  in Console.print c &(String.fromInt n)\n")
    "spawned task cannot borrow local variable `inner` declared inside `Task.scope`"
  assertReject "stage3_spawn_helper_borrows_own_local_rejected"
    ("shell module M exposing (main)\n\n" ++
     "import Std.Task exposing (Scope)\n\nbadHelper : Scope -> Scope\n" ++
     "badHelper sc =\n" ++
     "  let local = \"boom\"\n" ++
     "      r = &local\n" ++
     "  in Task.spawn sc () (\\_u -> let _ = String.length r in ())\n\n" ++
     "main : Console -> Console\nmain c = c\n")
    "spawned task cannot borrow local variable `local` inside a `Scope`-receiving function"
  assertReject "stage3_spawn_helper_borrows_owned_param_rejected"
    ("shell module M exposing (main)\n\n" ++
     "import Std.Task exposing (Scope)\n\nbadHelperParam : Scope -> String -> Scope\n" ++
     "badHelperParam sc ownedStr =\n" ++
     "  let r = &ownedStr\n" ++
     "  in Task.spawn sc () (\\_u -> let _ = String.length r in ())\n\n" ++
     "main : Console -> Console\nmain c = c\n")
    "spawned task cannot borrow local variable `ownedStr` inside a `Scope`-receiving function"
  assertReject "stage3_closure_cannot_capture_linear_sender"
    ("shell module M exposing (main)\n\n" ++
     "import Std.Task\nimport Std.Channel\n\nmain : Console -> Console\nmain c =\n" ++
     "  let (tx, rx) = Channel.new ()\n" ++
     "      _ = Task.scope (\\sc ->\n" ++
     "        let sc = Task.spawn sc () (\\_u -> Channel.closeSender tx)\n" ++
     "        in (sc, ()))\n" ++
     "      (rx, _m) = Channel.tryRecv rx\n" ++
     "      _ = Channel.closeReceiver rx\n" ++
     "  in c\n")
    "closures may not capture linear value `tx`"
  assertReject "stage3_chan_recv_timeout_forbidden_in_core"
    ("core module M exposing (main)\n\n" ++
     "main : Int\nmain =\n" ++
     "  let (tx, rx) = Channel.new ()\n" ++
     "      (rx, _r) = Channel.recvTimeout rx 10\n" ++
     "      _ = Channel.closeSender tx\n" ++
     "      _ = Channel.closeReceiver rx\n" ++
     "  in 0\n")
    "only permitted in a `shell` module"
  assertReject "stage3_chan_select2_forbidden_in_format"
    ("format module M exposing (main)\n\n" ++
     "main : Int\nmain =\n" ++
     "  let (tx1, rx1) = Channel.new ()\n" ++
     "      (tx2, rx2) = Channel.new ()\n" ++
     "      (rx1, rx2, _s) = Channel.select2 rx1 rx2\n" ++
     "      _ = Channel.closeSender tx1\n" ++
     "      _ = Channel.closeSender tx2\n" ++
     "      _ = Channel.closeReceiver rx1\n" ++
     "      _ = Channel.closeReceiver rx2\n" ++
     "  in 0\n")
    "only permitted in a `shell` module"
  assertReject "stage3_chan_select2_same_receiver_rejected"
    ("shell module M exposing (main)\n\n" ++
     "import Std.Channel\n\nmain : Console -> Console\nmain c =\n" ++
     "  let (tx, rx) = Channel.new ()\n" ++
     "      (tx, _ok) = Channel.send tx 1\n" ++
     "      (rx1, rx2, _s) = Channel.select2 rx rx\n" ++
     "      _ = Channel.closeSender tx\n" ++
     "      _ = Channel.closeReceiver rx1\n" ++
     "      _ = Channel.closeReceiver rx2\n" ++
     "  in c\n")
    "use of moved value `rx`"
  assertReject "stage3_reqchan_accept_timeout_linear_reply_undischarged"
    ("shell module M exposing (main)\n\n" ++
     "import Std.Channel exposing (RecvTimeout(..))\nimport Std.ReqChannel\n\nmain : Console -> Console\nmain c =\n" ++
     "  let (tx, rx) = ReqChannel.new ()\n" ++
     "      (rx, res) = ReqChannel.acceptTimeout rx 5\n" ++
     "      _ = case res\n" ++
     "        | RecvOk (_req, _rep) -> 1\n" ++
     "        | RecvTimedOut -> 0\n" ++
     "        | RecvClosed -> 0\n" ++
     "      _ = ReqChannel.closeSender tx\n" ++
     "      _ = ReqChannel.closeReceiver rx\n" ++
     "  in c\n")
    "linear"
  assertReject "stage3_cancel_forbidden_in_core"
    ("core module M exposing (main)\n\n" ++
     "main : Int\nmain =\n" ++
     "  let (trig, tok) = Cancel.new ()\n" ++
     "      _ = Cancel.closeTrigger trig\n" ++
     "      _ = Cancel.closeToken tok\n" ++
     "  in 0\n")
    "only permitted in a `shell` module"
  assertReject "stage3_cancel_trigger_undischarged"
    ("shell module M exposing (main)\n\n" ++
     "import Std.Cancel\n\nmain : Console -> Console\nmain c =\n" ++
     "  let (_trig, tok) = Cancel.new ()\n" ++
     "      _ = Cancel.closeToken tok\n" ++
     "  in c\n")
    "linear"
  assertReject "stage3_cancel_token_undischarged"
    ("shell module M exposing (main)\n\n" ++
     "import Std.Cancel\n\nmain : Console -> Console\nmain c =\n" ++
     "  let (trig, _tok) = Cancel.new ()\n" ++
     "      _ = Cancel.closeTrigger trig\n" ++
     "  in c\n")
    "linear"
  assertReject "stage3_cancel_trigger_double_fire"
    ("shell module M exposing (main)\n\n" ++
     "import Std.Cancel\n\nmain : Console -> Console\nmain c =\n" ++
     "  let (trig, tok) = Cancel.new ()\n" ++
     "      _ = Cancel.trigger trig\n" ++
     "      _ = Cancel.trigger trig\n" ++
     "      _ = Cancel.closeToken tok\n" ++
     "  in c\n")
    "use of moved value `trig`"
  assertReject "stage3_scope_with_borrow_env_param_rejected"
    ("shell module M exposing (main)\n\n" ++
     "import Std.Task\n\nmain : Console -> Console\nmain c =\n" ++
     "  let owned = \"moved_in\"\n" ++
     "      _ = Task.scopeWith owned (\\sc s ->\n" ++
     "        let r = &s\n" ++
     "            sc = Task.spawn sc () (\\_u -> let _ = String.length r in ())\n" ++
     "        in (sc, ()))\n" ++
     "  in c\n")
    "spawned task cannot borrow local variable `s` declared inside `Task.scope`"
  assertReject "stage9_trap_catch_pure_forbidden_in_core"
    ("core module M exposing (main)\n\n" ++
     "main : Int\nmain =\n" ++
     "  case Trap.catchPure &1 (\\x -> copy x + 1)\n" ++
     "    | Ok n -> n\n" ++
     "    | Err _ -> 0\n")
    "only permitted in a `shell` module"
  assertReject "stage9_trap_catch_pure_rejects_shell_io"
    ("shell module M exposing (main)\n\n" ++
     "import Std.Trap\n\nmain : Console -> Console\nmain c =\n" ++
     "  let _ = Trap.catchPure &1 (\\_x -> File.exists &\"/tmp\")\n" ++
     "  in c\n")
    "`Trap.catchPure` callback cannot invoke Layer 3 `shell`"
  assertReject "stage9_trap_catch_pure_rejects_shell_fn"
    ("shell module M exposing (main)\n\n" ++
     "import Std.Trap\n\nhelper : &Int -> Int\nhelper x = copy x + 1\n\n" ++
     "main : Console -> Console\nmain c =\n" ++
     "  let _ = Trap.catchPure &1 helper\n" ++
     "  in c\n")
    "`Trap.catchPure` callback must be a `core`/`format` function"
  assertReject "stage9_trap_catch_pure_rejects_affine_capture"
    ("shell module M exposing (main)\n\n" ++
     "import Std.Trap\n\nmain : Console -> Console\nmain c =\n" ++
     "  let owned = \"affine_val\"\n" ++
     "      _ = Trap.catchPure &1 (\\_x ->\n" ++
     "        let s2 = String.append owned \"!\"\n" ++
     "        in String.length &s2)\n" ++
     "  in c\n")
    "`Trap.catchPure` callback cannot capture owned affine value `owned` by move"
  assertReject "stage9_trap_catch_pure_rejects_fn_env"
    ("shell module M exposing (main)\n\n" ++
     "import Std.Trap\n\nrecord BadEnv = { cb : Int -> Bool }\n\n" ++
     "main : Console -> Console\nmain c =\n" ++
     "  let env = BadEnv { cb = \\_n -> File.exists &\"/tmp\" }\n" ++
     "      _ = Trap.catchPure &env (\\e -> (e.cb) 1)\n" ++
     "  in c\n")
    "`Trap.catchPure` environment cannot contain function values"
  assertReject "stage9_trap_catch_pure_rejects_bare_ref"
    ("shell module M exposing (main)\n\n" ++
     "import Std.Trap\n\nmain : Console -> Console\nmain c =\n" ++
     "  let f = Trap.catchPure\n" ++
     "      _ = f &1 (\\_x -> File.exists &\"/tmp\")\n" ++
     "  in c\n")
    "`Trap.catchPure` must be called directly"
  assertReject "stage9_crash_snapshot_undischarged_rejected"
    ("shell module M exposing (main)\n\n" ++
     "import Std.CrashSnapshot\n\nmain : Console -> Console\nmain c =\n" ++
     "  let _ = case CrashSnapshot.open &\"out/unused.snap\"\n" ++
     "        | Ok _snap -> 1\n" ++
     "        | Err _ -> 0\n" ++
     "  in c\n")
    "linear"
  assertReject "stage9_process_child_undischarged_rejected"
    ("shell module M exposing (main)\n\n" ++
     "import Std.Process\n\nmain : Console -> Console\nmain c =\n" ++
     "  let _ = case Process.spawn &\"true\" &[] &\"\" &[]\n" ++
     "        | Ok _ch -> 1\n" ++
     "        | Err _ -> 0\n" ++
     "  in c\n")
    "linear"
  assertReject "stage9_process_run_bytes_forbidden_in_core"
    ("core module M exposing (main)\n\n" ++
     "main : Int\nmain =\n" ++
     "  let _ = Process.spawn &\"true\" &[] &\"\" &[]\n" ++
     "  in 0\n")
    "only permitted in a `shell` module"
  assertReject "stage9_dir_cwd_forbidden_in_core"
    ("core module M exposing (main)\n\n" ++
     "main : Int\nmain =\n" ++
     "  let _ = Dir.cwd ()\n" ++
     "  in 0\n")
    "only permitted in a `shell` module"
  -- Stage 2 (linear SlotMap + SlotMap.drain) rejections
  assertReject "stage2_linear_slotmap_undischarged_rejected"
    ("shell module M exposing (main)\n\n" ++
     "import Std.SlotMap\nimport Std.Channel\n\nmain : Console -> Console\nmain c =\n" ++
     "  let (tx, rx) = Channel.new ()\n" ++
     "      (sm, _id) = SlotMap.insert (SlotMap.new ()) tx\n" ++
     "      _ = SlotMap.len &sm\n" ++
     "      _ = Channel.closeReceiver rx\n" ++
     "  in c\n")
    "linear"
  assertReject "stage2_linear_slotmap_underscore_ignore_rejected"
    ("shell module M exposing (main)\n\n" ++
     "import Std.SlotMap\nimport Std.Channel\n\nmain : Console -> Console\nmain c =\n" ++
     "  let (tx, rx) = Channel.new ()\n" ++
     "      (_sm, _id) = SlotMap.insert (SlotMap.new ()) tx\n" ++
     "      _ = Channel.closeReceiver rx\n" ++
     "  in c\n")
    "linear"
  assertReject "stage2_linear_slotmap_copy_rejected"
    ("shell module M exposing (main)\n\n" ++
     "import Std.SlotMap\nimport Std.Channel\n\nmain : Console -> Console\nmain c =\n" ++
     "  let (tx, rx) = Channel.new ()\n" ++
     "      (sm, _id) = SlotMap.insert (SlotMap.new ()) tx\n" ++
     "      sm2 = copy sm\n" ++
     "      _ = SlotMap.drain sm () (\\_u s -> Channel.closeSender s)\n" ++
     "      _ = SlotMap.drain sm2 () (\\_u s -> Channel.closeSender s)\n" ++
     "      _ = Channel.closeReceiver rx\n" ++
     "  in c\n")
    "cannot `copy` linear type"
  assertReject "stage2_linear_slotmap_drain_drops_elem_rejected"
    ("shell module M exposing (main)\n\n" ++
     "import Std.SlotMap\nimport Std.Channel\n\nmain : Console -> Console\nmain c =\n" ++
     "  let (tx, rx) = Channel.new ()\n" ++
     "      (sm, _id) = SlotMap.insert (SlotMap.new ()) tx\n" ++
     "      _ = SlotMap.drain sm () (\\_u _s -> ())\n" ++
     "      _ = Channel.closeReceiver rx\n" ++
     "  in c\n")
    "linear"
  assertReject "stage2_linear_slotmap_remove_drops_maybe_linear_rejected"
    ("shell module M exposing (main)\n\n" ++
     "import Std.SlotMap\nimport Std.Channel\n\nmain : Console -> Console\nmain c =\n" ++
     "  let (tx, rx) = Channel.new ()\n" ++
     "      (sm, id) = SlotMap.insert (SlotMap.new ()) tx\n" ++
     "      (sm, _mb) = SlotMap.remove sm id\n" ++
     "      _ = SlotMap.drain sm () (\\_u s -> Channel.closeSender s)\n" ++
     "      _ = Channel.closeReceiver rx\n" ++
     "  in c\n")
    "linear"
  assertReject "stage2_linear_slotmap_borrow_during_drain_rejected"
    ("format module M exposing (main)\n\n" ++
     "import Std.SlotMap\n\nmain : Int\nmain =\n" ++
     "  let (sm, _id) = SlotMap.insert (SlotMap.new ()) 42\n" ++
     "      r = &sm\n" ++
     "  in SlotMap.drain sm 0 (\\acc x -> acc + x + SlotMap.len r)\n")
    "while borrow"
  assertReject "stage2_slotid_index_removed_opaque"
    ("format module M exposing (main)\n\n" ++
     "import Std.SlotMap exposing (SlotId)\n\nmain : Int\nmain =\n" ++
     "  let (_sm, id) = SlotMap.insert (SlotMap.new ()) 42\n" ++
     "  in SlotId.index id\n")
    "unknown qualified identifier `SlotId.index`"
  assertReject "stage2_secmap_key_type_mismatch_rejected"
    ("format module M exposing (main)\n\n" ++
     "import Std.SlotMap\nimport Std.SecondaryMap\n\nmain : Int\nmain =\n" ++
     "  let (sm1, _id1) = SlotMap.insert (SlotMap.new ()) 42\n" ++
     "      (_sm2, id2) = SlotMap.insert (SlotMap.new ()) \"hi\"\n" ++
     "      sec = SecondaryMap.new &sm1\n" ++
     "  in case SecondaryMap.get &sec id2\n" ++
     "    | Just n -> n + 0\n" ++
     "    | Nothing -> 0\n")
    "type mismatch"
  assertReject "stage2_secmap_linear_value_rejected"
    ("shell module M exposing (main)\n\n" ++
     "import Std.SlotMap\nimport Std.SecondaryMap\nimport Std.Channel\n\nmain : Console -> Console\nmain c =\n" ++
     "  let (sm, id) = SlotMap.insert (SlotMap.new ()) 1\n" ++
     "      (tx, rx) = Channel.new ()\n" ++
     "      sec = SecondaryMap.set (SecondaryMap.new &sm) id tx\n" ++
     "      _ = SecondaryMap.len &sec\n" ++
     "      _ = Channel.closeReceiver rx\n" ++
     "  in c\n")
    "cannot pass linear type"
  -- `!token` linear/state threading sugar negative rejections
  assertReject "bang_outside_let_rejected"
    ("shell module M exposing (main)\n\n" ++
     "main : Console -> Console\nmain c = Console.print !c &\"hi\"\n")
    "`!var` linear/state threading is only permitted"
  assertReject "bang_nested_in_array_lit_rejected"
    ("format module M exposing (main)\n\n" ++
     "main : Int\nmain =\n" ++
     "  let xs = [1]\n" ++
     "      _ = [Array.push !xs 2]\n" ++
     "  in Array.length &xs\n")
    "`!var` linear/state threading is only permitted"
  assertReject "bang_nested_non_tuple_return_rejected"
    ("format module M exposing (main)\n\n" ++
     "id : a -> a\nid x = x\n\n" ++
     "main : Int\nmain =\n" ++
     "  let xs = [1]\n" ++
     "      _ = id (Array.push !xs 2)\n" ++
     "  in Array.length &xs\n")
    "type mismatch"
  assertReject "bang_with_binop_rejected"
    ("format module M exposing (main)\n\n" ++
     "inc : Int -> (Int, Int)\ninc n = (n + 1, n)\n\n" ++
     "main : Int\nmain =\n" ++
     "  let n = 1\n" ++
     "      _ = inc !n + 1\n" ++
     "  in n\n")
    "cannot combine `!var` threading with binary operator"
  assertReject "bang_duplicate_var_rejected"
    ("format module M exposing (main)\n\n" ++
     "swap : Int -> Int -> (Int, Int)\nswap a b = (b, a)\n\n" ++
     "main : Int\nmain =\n" ++
     "  let a = 1\n" ++
     "      swap !a !a\n" ++
     "  in a\n")
    "duplicate threaded variable `!a`"
  assertReject "bang_ignored_var_rejected"
    ("format module M exposing (main)\n\n" ++
     "bump : Int -> Int\nbump x = x + 1\n\n" ++
     "main : Int\nmain =\n" ++
     "  let _a = 1\n" ++
     "      bump !_a\n" ++
     "  in 0\n")
    "cannot thread ignored binding `!_a`"
  assertReject "bang_bare_stmt_without_eq_or_bang_rejected"
    ("format module M exposing (main)\n\n" ++
     "bump : Int -> Int\nbump x = x + 1\n\n" ++
     "main : Int\nmain =\n" ++
     "  let a = 1\n" ++
     "      bump a\n" ++
     "  in a\n")
    "expected `=` in `let` binding"
  -- Odin/Zig built-in numeric/vector operators + assert + Console.readLine negative rejections
  assertReject "odin_zig_ambiguous_unannotated_num_op_rejected"
    ("format module M exposing (main)\n\n" ++
     "main : Int\nmain =\n" ++
     "  let _f = \\x y -> x + y\n" ++
     "  in 0\n")
    "ambiguous numeric type"
  assertReject "odin_zig_polymorphic_num_op_rejected"
    ("format module M exposing (add)\n\n" ++
     "add : a -> a -> a\nadd x y = x + y\n")
    "ambiguous numeric type"
  assertReject "odin_zig_no_struct_operator_overload_rejected"
    ("format module M exposing (addPts)\n\n" ++
     "record Point = { x : Int, y : Int }\n\n" ++
     "addPts : Point -> Point -> Point\naddPts a b = a + b\n")
    "user-defined operator overloading is not supported"
  assertReject "odin_zig_no_adt_operator_overload_rejected"
    ("format module M exposing (addM)\n\n" ++
     "data Meter = Meter Int\n\n" ++
     "addM : Meter -> Meter -> Meter\naddM a b = a + b\n")
    "user-defined operator overloading is not supported"
  assertReject "odin_zig_unsigned_uint32_neg_rejected"
    ("format module M exposing (negU)\n\n" ++
     "negU : UInt32 -> UInt32\nnegU x = -x\n")
    "unary `-`"
  assertReject "odin_zig_unsigned_byte_neg_rejected"
    ("format module M exposing (negB)\n\n" ++
     "negB : Byte -> Byte\nnegB x = -x\n")
    "unary `-`"
  assertReject "odin_zig_float_mod_rejected"
    ("format module M exposing (fmod)\n\n" ++
     "fmod : Float -> Float -> Float\nfmod a b = a % b\n")
    "`%`"
  assertReject "odin_zig_vec3_ordering_rejected"
    ("format module M exposing (vlt)\n\n" ++
     "vlt : Vec3 -> Vec3 -> Bool\nvlt a b = a < b\n")
    "`<`"
  -- Stage 4: Compile-time range-checked typed numeric literal suffixes & bit-shift rejections
  assertReject "stage4_i32_overflow_lit"
    "format module M exposing (main)\n\nmain : Int\nmain =\n  let _x = 2147483648i32\n  in 0\n"
    "exceeds signed 32-bit range"
  assertReject "stage4_i32_underflow_lit"
    "format module M exposing (main)\n\nmain : Int\nmain =\n  let _x = -2147483649i32\n  in 0\n"
    "exceeds signed 32-bit range"
  assertReject "stage4_u32_overflow_lit"
    "format module M exposing (main)\n\nmain : Int\nmain =\n  let _x = 4294967296u32\n  in 0\n"
    "exceeds unsigned 32-bit range"
  assertReject "stage4_u64_overflow_lit"
    "format module M exposing (main)\n\nmain : Int\nmain =\n  let _x = 0x10000000000000000u64\n  in 0\n"
    "exceeds unsigned 64-bit range"
  assertReject "stage4_u8_overflow_lit"
    "format module M exposing (main)\n\nmain : Int\nmain =\n  let _x = 300u8\n  in 0\n"
    "exceeds unsigned 8-bit range"
  assertReject "stage4_u8_hex_overflow_lit"
    "format module M exposing (main)\n\nmain : Int\nmain =\n  let _x = 0x100u8\n  in 0\n"
    "exceeds unsigned 8-bit range"
  assertReject "stage4_neg_unsigned_u32_lit"
    "format module M exposing (main)\n\nmain : Int\nmain =\n  let _x = -1u32\n  in 0\n"
    "cannot negate unsigned literal"
  assertReject "stage4_neg_unsigned_u8_lit"
    "format module M exposing (main)\n\nmain : Int\nmain =\n  let _x = -1u8\n  in 0\n"
    "cannot negate unsigned literal"
  assertReject "stage4_f32_nonfinite_lit"
    "format module M exposing (main)\n\nmain : Int\nmain =\n  let _x = 1.0e50f32\n  in 0\n"
    "is not finite"
  assertReject "stage4_unknown_int_suffix"
    "format module M exposing (main)\n\nmain : Int\nmain =\n  let _x = 42i16\n  in 0\n"
    "unknown numeric literal suffix"
  assertReject "stage4_unknown_float_suffix"
    "format module M exposing (main)\n\nmain : Int\nmain =\n  let _x = 1.5f64\n  in 0\n"
    "unknown numeric literal suffix"
  assertReject "stage4_mixed_i32_int_no_defaulting"
    "format module M exposing (main)\n\nmain : Int\nmain =\n  let _x = 42i32 + 1\n  in 0\n"
    "type mismatch"
  assertReject "stage4_mixed_f32_f64_no_defaulting"
    "format module M exposing (main)\n\nmain : Int\nmain =\n  let _x = 1.5f32 + 1.5\n  in 0\n"
    "type mismatch"
  assertReject "stage4_uint32_ashr_forbidden"
    "format module M exposing (f)\n\nf : UInt32 -> Int -> UInt32\nf x n = UInt32.ashr x n\n"
    "unknown qualified identifier `UInt32.ashr`"
  assertReject "stage4_uint64_ashr_forbidden"
    "format module M exposing (f)\n\nf : UInt64 -> Int -> UInt64\nf x n = UInt64.ashr x n\n"
    "unknown qualified identifier `UInt64.ashr`"
  assertReject "stage4_byte_ashr_forbidden"
    "format module M exposing (f)\n\nf : Byte -> Int -> Byte\nf x n = Byte.ashr x n\n"
    "unknown qualified identifier `Byte.ashr`"
  assertReject "stage4_fixed_int_pat_non_exhaustive"
    ("format module M exposing (f)\n\n" ++
     "f : Byte -> Int\n" ++
     "f b = case b\n  | 0u8 -> 1\n")
    "non-exhaustive `case`"
  assertReject "stage4_fixed_int_pat_duplicate"
    ("format module M exposing (f)\n\n" ++
     "f : Byte -> Int\n" ++
     "f b = case b\n  | 0u8 -> 1\n  | 0u8 -> 2\n  | _ -> 3\n")
    "redundant `case` arm"
  -- Stage 5 rejections: unboxed recursive cycles, Box affine/linear rules, built-in shadowing
  assertReject "stage5_reject_direct_recursive_unboxed_adt"
    "core module M exposing (main)\n\ndata BadList a = Nil | Cons a (BadList a)\n\nmain : Int\nmain = 0\n"
    "has infinite unboxed size"
  assertReject "stage5_reject_mutual_recursive_unboxed_adt"
    "core module M exposing (main)\n\ndata CycA = CycA CycB\ndata CycB = CycB CycA\n\nmain : Int\nmain = 0\n"
    "has infinite unboxed size"
  assertReject "stage5_reject_recursive_record_via_maybe"
    "core module M exposing (main)\n\nrecord BadNode = { val : Int, next : Maybe BadNode }\n\nmain : Int\nmain = 0\n"
    "has infinite unboxed size"
  assertReject "stage5_reject_box_implicit_copy"
    "format module M exposing (main)\n\nmain : Int\nmain =\n  let b = Box.new 10\n      a = Box.unbox b\n      c = Box.unbox b\n  in a + c\n"
    "moved"
  assertReject "stage5_reject_linear_box_dropped"
    "format module M exposing (main)\n\nlinear data Tx = Tx Int\n\nmain : Int\nmain =\n  let _b = Box.new (Tx 1)\n  in 0\n"
    "linear"
  assertReject "stage5_reject_linear_compact_slotmap_dropped"
    "format module M exposing (main)\n\nimport Std.CompactSlotMap\n\nlinear data Tx = Tx Int\n\nmain : Int\nmain =\n  let (sm, _id) = CompactSlotMap.insert (CompactSlotMap.new ()) (Tx 1)\n  in CompactSlotMap.len &sm\n"
    "linear"
  assertReject "stage5_reject_redefine_builtin_box"
    "format module M exposing (main)\n\ndata Box = MkBox Int\n\nmain : Int\nmain = 0\n"
    "cannot redefine built-in type `Box`"
  assertReject "odin_zig_vec2_bad_field_z_rejected"
    ("format module M exposing (badZ)\n\n" ++
     "badZ : Vec2 -> Float32\nbadZ v = v.z\n")
    "`Vec2` has no field"
  assertReject "odin_zig_vec3_bad_field_w_rejected"
    ("format module M exposing (badW)\n\n" ++
     "badW : Vec3 -> Float32\nbadW v = v.w\n")
    "`Vec3` has no field"
  assertReject "console_readline_forbidden_in_pure_rejected"
    ("format module M exposing (main)\n\n" ++
     "main : Int\nmain =\n" ++
     "  let _f = Console.readLine\n" ++
     "  in 0\n")
    "shell"
  assertReject "assert_non_bool_rejected"
    ("format module M exposing (main)\n\n" ++
     "main : Unit\nmain = assert 1\n")
    "type mismatch"
  -- Stage 6 rejections: dangling Slice/StrSlice, elision rules, HRTB escapes, and FFI view constraints
  assertReject "stage6_reject_dangling_slice"
    ("core module M exposing (bad)\n\n" ++
     "bad : &'a Array Int -> Slice 'a Int\n" ++
     "bad _xs =\n" ++
     "  let a = [1, 2, 3]\n" ++
     "  in Array.asSlice &a\n")
    "cannot return borrow referencing local variable"
  assertReject "stage6_reject_dangling_strslice"
    ("core module M exposing (bad)\n\n" ++
     "bad : &'a String -> StrSlice 'a\n" ++
     "bad _s =\n" ++
     "  let s = \"temp\"\n" ++
     "  in String.asSlice &s\n")
    "cannot return borrow referencing local variable"
  assertReject "stage6_reject_elided_slice_in_record"
    ("core module M exposing (main)\n\n" ++
     "record BadView = { xs : Slice Int }\n\n" ++
     "main : Int\nmain = 0\n")
    "lifetime"
  assertReject "stage6_reject_elided_strslice_in_record"
    ("core module M exposing (main)\n\n" ++
     "record BadText = { s : StrSlice }\n\n" ++
     "main : Int\nmain = 0\n")
    "lifetime"
  assertReject "stage6_reject_ambiguous_elided_strslice_return"
    ("core module M exposing (pick)\n\n" ++
     "pick : StrSlice -> StrSlice -> StrSlice\n" ++
     "pick a _b = a\n")
    "cannot elide returned borrow lifetime"
  assertReject "stage6_reject_hrtb_wrong_skolem_return"
    ("format module M exposing (main)\n\n" ++
     "runPick : (forall 'a 'b. &'a String -> &'b String -> &'a String) -> Int\n" ++
     "runPick f =\n" ++
     "  let x = \"hi\"\n" ++
     "      y = \"world\"\n" ++
     "  in String.length (f &x &y)\n\n" ++
     "main : Int\nmain = runPick (\\_x y -> y)\n")
    "higher-ranked lifetime"
  assertReject "stage6_reject_hrtb_skolem_escapes_to_outer_return"
    ("format module M exposing (main)\n\n" ++
     "bad : &'b String -> (forall 'a. &'a String -> &'b String) -> Int\n" ++
     "bad _outer f =\n" ++
     "  let loc = \"temp\"\n" ++
     "  in String.length (f &loc)\n\n" ++
     "main : Int\nmain =\n" ++
     "  let s = \"outer\"\n" ++
     "  in bad &s (\\x -> x)\n")
    "higher-ranked lifetime"
  assertReject "stage6_reject_hrtb_callee_returns_local_borrow"
    ("format module M exposing (bad)\n\n" ++
     "bad : &'b String -> (forall 'a. &'a String -> &'a String) -> &'b String\n" ++
     "bad _outer f =\n" ++
     "  let loc = \"local\"\n" ++
     "  in f &loc\n")
    "cannot return borrow referencing local variable"
  assertReject "stage6_reject_hrtb_escape_to_tvar"
    ("format module M exposing (main)\n\n" ++
     "escapeGeneric : (forall 'a. &'a String -> r) -> r\n" ++
     "escapeGeneric f =\n" ++
     "  let loc = \"dead\"\n" ++
     "  in f &loc\n\n" ++
     "main : Int\n" ++
     "main = String.length (escapeGeneric (\\x -> x))\n")
    "higher-ranked lifetime"
  assertReject "stage6_reject_hrtb_caller_escape_to_tvar"
    ("format module M exposing (main)\n\n" ++
     "useGeneric : r -> (forall 'a. &'a String -> r) -> Int\n" ++
     "useGeneric _seed f =\n" ++
     "  let loc = \"dead\"\n" ++
     "      _r = f &loc\n" ++
     "  in 0\n\n" ++
     "main : Int\n" ++
     "main =\n" ++
     "  let outer = \"alive\"\n" ++
     "  in useGeneric &outer (\\x -> x)\n")
    "higher-ranked lifetime"
  assertReject "stage6_reject_hrtb_escape_to_channel"
    ("shell module M exposing (main)\n\n" ++
     "import Std.Channel exposing (Sender)\n\nwithLocal : Sender r -> (forall 'a. Sender r -> &'a String -> Unit) -> Unit\n" ++
     "withLocal tx f =\n" ++
     "  let loc = \"dead\"\n" ++
     "  in f tx &loc\n\n" ++
     "main : Console -> Console\n" ++
     "main c =\n" ++
     "  let (tx, rx) = Channel.new ()\n" ++
     "      () = withLocal tx (\\t s -> let (t, _ok) = Channel.send t s in Channel.closeSender t)\n" ++
     "      (rx, m) = Channel.recv rx\n" ++
     "      () = Channel.closeReceiver rx\n" ++
     "      n = case m\n" ++
     "        | Just s -> String.length s\n" ++
     "        | Nothing -> 0\n" ++
     "  in Console.print c &(String.fromInt n)\n")
    "higher-ranked lifetime"
  assertReject "stage6_reject_ffi_nonflat_record"
    ("ffi module Ffi.Bad exposing (BadRec(..))\n\n" ++
     "record BadRec = { label : String, count : Int }\n")
    "flat C-layout"
  assertReject "stage6_reject_ffi_mismatched_owned_array_return"
    ("ffi module Ffi.Bad exposing (fillBad)\n\n" ++
     "foreign fillBad \"xy_c_fill_bad\" : Array Float -> Array Int\n")
    "must match its input owned `Array` element type"
  assertReject "stage6_reject_ffi_two_owned_arrays"
    ("ffi module Ffi.Bad exposing (fillTwo)\n\n" ++
     "foreign fillTwo \"xy_c_fill_two\" : Array Float -> Array Float -> Array Float\n")
    "at most one uniquely owned `Array T`"

  -- === Stage 7 rejections: closed Ord/Hash constraints, Debug deriving, manifest, callback-flow soundness ===
  assertReject "stage7_ord_undeclared_on_written_sig"
    "core module M exposing (cmp)\n\ncmp : a -> a -> Ordering\ncmp x y = Ord.compare &x &y\n"
    "requires `Ord` in"
  assertReject "stage7_hash_undeclared_on_written_sig"
    "core module M exposing (h)\n\nh : a -> UInt64\nh x = Hash.hash &x\n"
    "requires `Hash` in"
  assertReject "stage7_ord_linear_conflict"
    "core module M exposing (f)\n\nf : Ord a => linear a -> Ordering\nf x = Ord.compare &x &x\n"
    "cannot combine `Ord` and `linear`"
  assertReject "stage7_hash_linear_conflict"
    "core module M exposing (f)\n\nf : Hash a => linear a -> UInt64\nf x = Hash.hash &x\n"
    "cannot combine `Hash` and `linear`"
  assertReject "stage7_ord_unused_constraint"
    "core module M exposing (f)\n\nf : Ord z => a -> a\nf x = x\n"
    "unused `Ord` constraint on `z`"
  assertReject "stage7_hash_unused_constraint"
    "core module M exposing (f)\n\nf : Hash z => a -> a\nf x = x\n"
    "unused `Hash` constraint on `z`"
  assertReject "stage7_ord_duplicate_constraint"
    "core module M exposing (f)\n\nf : (Ord a, Ord a) => a -> a -> Ordering\nf x y = Ord.compare &x &y\n"
    "duplicate `Ord a` constraint"
  assertReject "stage7_hash_duplicate_constraint"
    "core module M exposing (f)\n\nf : (Hash a, Hash a) => a -> UInt64\nf x = Hash.hash &x\n"
    "duplicate `Hash a` constraint"
  assertReject "stage7_ord_vec2_rejected"
    "core module M exposing (main)\n\nmain : Ordering\nmain =\n  let a = Vec2.new 1.0f32 2.0f32\n      b = Vec2.new 3.0f32 4.0f32\n  in Ord.compare &a &b\n"
    "does not satisfy `Ord`"
  assertReject "stage7_ord_non_ord_record_rejected"
    "core module M exposing (main)\n\nrecord Plain = { x : Int }\n\nmain : Ordering\nmain =\n  let a = Plain { x = 1 }\n      b = Plain { x = 2 }\n  in Ord.compare &a &b\n"
    "does not satisfy `Ord`"
  assertReject "stage7_hash_non_hash_record_rejected"
    "core module M exposing (main)\n\nrecord Plain = { x : Int }\n\nmain : UInt64\nmain =\n  let a = Plain { x = 1 }\n  in Hash.hash &a\n"
    "does not satisfy `Hash`"
  assertReject "stage7_hash_fn_rejected"
    "core module M exposing (main)\n\nf : Int -> Int\nf x = x\n\nmain : UInt64\nmain =\n  let g = f\n  in Hash.hash &g\n"
    "do not satisfy `Hash`"
  assertReject "stage7_linear_deriving_hash_rejected"
    "core module M exposing (Tok(..))\n\nlinear data Tok = Tok Int deriving (Hash)\n"
    "cannot derive `Eq`, `Ord`, or `Hash`"
  assertReject "stage7_missing_deriving_debug_rejected"
    "core module M exposing (main)\n\nrecord Pt = { x : Int }\n\nmain : String\nmain =\n  let p = Pt { x = 1 }\n  in Pt.debug &p\n"
    "does not derive `Debug`"
  assertReject "stage7_dangling_apply_ref_still_rejected"
    ("format module M exposing (bad)\n\n" ++
     "applyRef : (a -> &'r b) -> a -> &'r b\n" ++
     "applyRef f x = f x\n\n" ++
     "bad : &'r String -> &'r String\n" ++
     "bad _outer =\n" ++
     "  let loc = \"temp\"\n" ++
     "  in applyRef (\\s -> s) &loc\n")
    "cannot return borrow referencing local"
  assertReject "stage7_dangling_callback_capture_through_fold"
    ("format module M exposing (bad)\n\n" ++
     "applyCb : &(Int -> b) -> b\n" ++
     "applyCb f = f 1\n\n" ++
     "bad : &'r String -> &'r String\n" ++
     "bad _outer =\n" ++
     "  let loc = \"dead\"\n" ++
     "      f = \\_n -> &loc\n" ++
     "  in applyCb &f\n")
    "cannot return borrow referencing local"
  -- Manifest parser rejection checks
  match parseManifest "[package]\nversion = \"0.1.0\"\n" with
  | .ok _ => throw <| IO.userError "FAIL [stage7_manifest_missing_name]: expected error"
  | .error e =>
    if !containsSubstr e.message "missing required `name`" then
      throw <| IO.userError s!"FAIL [stage7_manifest_missing_name]: unexpected `{e.message}`"
  match parseManifest "[package]\nname = \"app\"\n[verify]\nno_traps_in_core = \"yes\"\n" with
  | .ok _ => throw <| IO.userError "FAIL [stage7_manifest_bad_bool]: expected error"
  | .error e =>
    if !containsSubstr e.message "expected `true` or `false`" then
      throw <| IO.userError s!"FAIL [stage7_manifest_bad_bool]: unexpected `{e.message}`"
  match parseManifest "[package]\nname = \"app\"\n[bogus]\nx = 1\n" with
  | .ok _ => throw <| IO.userError "FAIL [stage7_manifest_unknown_section]: expected error"
  | .error e =>
    if !containsSubstr e.message "unknown section" then
      throw <| IO.userError s!"FAIL [stage7_manifest_unknown_section]: unexpected `{e.message}`"
  -- Block A manifest parser positive & negative tests (dependencies + OS-scoped flags/shims)
  let blockAMfSrc :=
    "[package]\nname = \"my_game\"\nc_flags = [\"-Wall\"]\nlink_flags = [\"-lm\"]\n\n" ++
    "[package.macos]\nc_shims = [\"c/plat.m\"]\nc_flags = [\"-fobjc-arc\"]\nlink_flags = [\"-framework\", \"Cocoa\", \"-framework\", \"Metal\"]\n\n" ++
    "[package.linux]\nc_shims = [\"c/plat.c\"]\nlink_flags = [\"-lX11\"]\n\n" ++
    "[dependencies]\nplatform = \"../../libs/platform\"\nui = \"../../libs/ui\"\n\n" ++
    "[verify]\nno_traps_in_core = true\n"
  match parseManifest blockAMfSrc with
  | .error e => throw <| IO.userError s!"FAIL [block_a_manifest_ok]: {e.message}"
  | .ok mf =>
    if mf.name != "my_game" || mf.cFlags != ["-Wall"] || mf.linkFlags != ["-lm"]
        || mf.macosCShims != ["c/plat.m"] || mf.macosCFlags != ["-fobjc-arc"]
        || mf.macosLinkFlags != ["-framework", "Cocoa", "-framework", "Metal"]
        || mf.linuxCShims != ["c/plat.c"] || mf.linuxLinkFlags != ["-lX11"]
        || mf.dependencies != [("platform", "../../libs/platform"), ("ui", "../../libs/ui")]
        || !mf.noTrapsInCore then
      throw <| IO.userError s!"FAIL [block_a_manifest_ok]: unexpected parsed manifest: {repr mf}"
  match parseManifest "[package]\nname = \"a\"\n[dependencies]\nfoo = \"../a\"\nfoo = \"../b\"\n" with
  | .ok _ => throw <| IO.userError "FAIL [block_a_manifest_dup_dep]: expected error"
  | .error e =>
    if !containsSubstr e.message "duplicate dependency" then
      throw <| IO.userError s!"FAIL [block_a_manifest_dup_dep]: unexpected `{e.message}`"
  match parseManifest "[package]\nname = \"a\"\n[package.macos]\nbogus = []\n" with
  | .ok _ => throw <| IO.userError "FAIL [block_a_manifest_bad_macos_key]: expected error"
  | .error e =>
    if !containsSubstr e.message "unknown key" then
      throw <| IO.userError s!"FAIL [block_a_manifest_bad_macos_key]: unexpected `{e.message}`"

  -- === Stage 8 rejections: `format` layer rename, `try` rules, `defer`/`errdefer` layer & linearity ===
  assertReject "stage8_reject_old_pure_module_header"
    "pure module M exposing (main)\n\nmain : Int\nmain = 0\n"
    "layer keyword (`core`, `format`, `shell`, or `ffi`)"
  assertReject "stage8_reject_defer_in_core"
    "core module M exposing (main)\n\nmain : Int\nmain =\n  let x = 1\n      defer ()\n  in x\n"
    "`defer` is only permitted in Layer 3 `shell`"
  assertReject "stage8_reject_errdefer_in_format"
    "format module M exposing (main)\n\nmain : Int\nmain =\n  let x = 1\n      errdefer ()\n  in x\n"
    "`errdefer` is only permitted in Layer 3 `shell`"
  assertReject "stage8_reject_try_outside_let"
    "core module M exposing (f)\n\nf : Maybe Int -> Maybe Int\nf m = try m\n"
    "`try` on `Maybe` requires enclosing `let` to return `Maybe`"
  assertReject "stage9_b3_reject_try_unparenthesized_arg"
    "core module M exposing (f)\n\nf : Maybe Int -> Maybe Int\nf m = Just try m\n"
    "`try` in an argument position must be parenthesized"
  assertReject "stage9_b3_reject_bang_bool_negation_hint"
    "core module M exposing (f)\n\nf : Bool -> Bool\nf flag = !flag\n"
    "use `not x` for boolean negation"
  assertReject "stage9_b3_reject_bang_app_outside_let_hint"
    "core module M exposing (f)\n\ng : Bool -> Bool\ng x = x\nf : Bool -> Bool\nf flag = g !flag\n"
    "use `not x` for boolean negation"
  assertReject "stage9_b3_reject_dup_bang_nested_parens"
    "core module M exposing (f)\n\nop : Int -> (Int, Int)\nop x = (x, x)\npair : Int -> Int -> Int\npair a b = a + b\nf : Int -> Int\nf x =\n  let r = pair (op !x) (op !x)\n  in x + r\n"
    "duplicate threaded variable `!x`"
  assertReject "stage9_b3_reject_bang_inside_lambda_parens"
    "core module M exposing (f)\n\nop : Int -> (Int, Int)\nop x = (x, x)\nwrap : (Int -> (Int, Int)) -> Int\nwrap _ = 0\nf : Int -> Int\nf x =\n  let r = wrap (\\y -> op !x)\n  in x + r\n"
    "use `not x` for boolean negation"
  assertReject "stage9_b3_reject_try_rhs_short_circuit_and"
    "core module M exposing (f)\n\nf : Result Int Bool -> Result Int Bool\nf r = Ok (True && (try r))\n"
    "short-circuit `&&`/`||`"
  assertReject "stage9_b3_reject_try_in_guard_cond"
    "core module M exposing (f)\n\nf : Result Int Bool -> Result Int Int\nf r = case\n  | try r -> Ok 1\n  | otherwise -> Ok 0\n"
    "guard condition"
  assertReject "stage9_b3_reject_try_in_defer"
    "shell module M exposing (f)\n\nclean : Unit -> Result Int Unit\nclean () = Ok ()\nf : Result Int Int\nf =\n  let defer try clean ()\n  in Ok 1\n"
    "cleanup expression"
  assertReject "stage9_b3_reject_try_escape_closure"
    "core module M exposing (f)\n\nparseOne : Int -> Result Int Int\nparseOne x = Ok x\nf : Result Int (Int -> Int)\nf = Ok (\\x -> try parseOne x)\n"
    "`try` on `Result` requires enclosing `let` to return `Result`"
  assertReject "stage9_b3_reject_try_case_mix_result_maybe"
    "core module M exposing (f)\n\nf : Bool -> Result Int Int -> Maybe Int -> Result Int Int\nf flag r m =\n  let x = case flag\n        | True -> try r\n        | False -> try m\n  in Ok x\n"
    "cannot use `try` on `Result` inside an expression returning `Maybe`"
  assertReject "stage9_b3_reject_compact_secmap_wrong_id_type"
    "core module M exposing (f)\n\nimport Std.SlotMap exposing (SlotId)\nimport Std.CompactSecondaryMap exposing (CompactSecondaryMap)\n\nf : &CompactSecondaryMap Int Int -> SlotId Int -> Maybe (&Int)\nf m id = CompactSecondaryMap.get m id\n"
    "type mismatch"
  assertReject "stage9_b3_reject_tuple_nll_move_still_borrowed_snd"
    "core module M exposing (f)\n\nf : String -> String -> Int\nf s1 s2 =\n  let (_, b) = (&s1, &s2)\n      s2Next = String.append s2 \"!\"\n  in String.length &s2Next + String.length b\n"
    "cannot move `s2`"
  assertReject "stage9_b3_reject_tuple_nll_move_while_tuple_live"
    "core module M exposing (f)\n\nf : String -> String -> Int\nf s1 s2 =\n  let t = (&s1, &s2)\n      s1Next = String.append s1 \"!\"\n      (_, b) = t\n  in String.length &s1Next + String.length b\n"
    "cannot move `s1`"
  assertReject "stage9_b3_reject_tuple_nll_branch_merged_snd"
    "core module M exposing (f)\n\nf : Bool -> String -> String -> String -> Int\nf flag s1 s2 s3 =\n  let t = case flag\n        | True -> (&s1, &s2)\n        | False -> (&s1, &s3)\n      (_, b) = t\n      s3Next = String.append s3 \"!\"\n  in String.length &s3Next + String.length b\n"
    "cannot move `s3`"
  assertReject "stage8_reject_try_mix_result_in_maybe"
    "core module M exposing (f)\n\nf : Result Int Int -> Maybe Int\nf r =\n  let x = try r\n  in Just x\n"
    "cannot use `try` on `Result` inside an expression returning `Maybe`"
  assertReject "stage8_reject_try_mix_maybe_in_result"
    "core module M exposing (f)\n\nf : Maybe Int -> Result Int Int\nf m =\n  let x = try m\n  in Ok x\n"
    "cannot use `try` on `Maybe` inside an expression returning `Result`"
  assertReject "stage8_reject_try_error_mismatch"
    "core module M exposing (f)\n\nf : Result Int Int -> Result String Int\nf r =\n  let x = try r\n  in Ok x\n"
    "type mismatch: expected `String`, got `Int`"
  assertReject "stage8_reject_try_on_non_result_maybe"
    "core module M exposing (f)\n\nf : Int -> Maybe Int\nf n =\n  let x = try n\n  in Just x\n"
    "`try` requires a `Result` or `Maybe` expression"
  assertReject "stage8_reject_try_leaks_linear_file_without_errdefer"
    ("shell module M exposing (bad)\n\n" ++
     "bad : &String -> Result IoError String\n" ++
     "bad path =\n" ++
     "  let f = try File.openRead path\n" ++
     "      text = try File.readAll !f\n" ++
     "      _ = File.close f\n" ++
     "  in Ok text\n")
    "linear"
  assertReject "stage8_reject_defer_double_close_when_returned"
    ("shell module M exposing (bad)\n\n" ++
     "bad : &String -> Result IoError File\n" ++
     "bad path =\n" ++
     "  let f = try File.openRead path\n" ++
     "      defer File.close f\n" ++
     "  in Ok f\n")
    "moved"
  assertReject "stage8_reject_defer_drops_linear_result"
    ("shell module M exposing (bad)\n\n" ++
     "linear data Res = Res Int\n" ++
     "mk : Unit -> Res\nmk () = Res 1\n\n" ++
     "bad : Int -> Int\n" ++
     "bad x =\n" ++
     "  let defer mk ()\n" ++
     "  in x\n")
    "linear"

  -- === Block 6 Stress-Test Compiler Bugfix Regressions ===
  -- 1. `copyExpr` outer-borrow precision: copying `StrSlice 'a` out of `Array (StrSlice 'a)` or local place preserves `'a`
  --    while STILL rejecting escaping inner borrows to local `String`!
  match compileModulesToCore <| <- withStdSources
      [("CopyOk.xy",
        "core module CopyOk exposing (firstField, dupSlice)\n\n" ++
        "firstField : StrSlice 'a -> StrSlice 'a\n" ++
        "firstField raw =\n" ++
        "  let parts = StrSlice.split raw '|'\n" ++
        "  in copy (Array.get &parts 0)\n\n" ++
        "dupSlice : StrSlice 'a -> (StrSlice 'a, StrSlice 'a)\n" ++
        "dupSlice raw =\n" ++
        "  let s = raw\n" ++
        "  in (copy s, s)\n")] with
  | .ok _ => pure ()
  | .error e => throw <| IO.userError s!"FAIL [block6_reg_copy_strslice_from_array_borrow_ok]: {e.message}"

  assertReject "block6_reg_copy_strslice_from_local_string_array_rejected"
    ("core module CopyBad exposing (bad)\n\n" ++
     "bad : StrSlice 'a -> StrSlice 'a\n" ++
     "bad _raw =\n" ++
     "  let localS = \"a|b\"\n" ++
     "      parts = StrSlice.split (String.asSlice &localS) '|'\n" ++
     "  in copy (Array.get &parts 0)\n")
    "cannot return borrow referencing local variable `localS`"

  -- 2. Transitive opaque types propagated into downstream `tenv`: no false `Scope` error when importing wrapper of opaque type!
  let transModA :=
    "core module TransA exposing (Inner, makeInner)\n\n" ++
    "record Inner = { val : Int }\n" ++
    "makeInner : Int -> Inner\nmakeInner n = Inner { val = n }\n"
  let transModB :=
    "core module TransB exposing (Outer, makeOuter)\n" ++
    "import TransA\n\n" ++
    "record Outer = { inner : TransA.Inner }\n" ++
    "makeOuter : Int -> Outer\nmakeOuter n = Outer { inner = TransA.makeInner n }\n"
  let transModC :=
    "core module TransC exposing (useOuter)\n" ++
    "import TransB\n\n" ++
    "helper : &Array Int -> TransB.Outer -> Int\n" ++
    "helper xs _o = Array.length xs\n\n" ++
    "useOuter : Int -> Int\n" ++
    "useOuter n =\n" ++
    "  let arr = [n, n + 1]\n" ++
    "  in helper &arr (TransB.makeOuter n)\n"
  match compileModulesToCore [("TransA.xy", transModA), ("TransB.xy", transModB), ("TransC.xy", transModC)] with
  | .ok _ => pure ()
  | .error e => throw <| IO.userError s!"FAIL [block6_reg_transitive_opaque_type_no_false_scope]: {e.message}"

  assertRejectModules "block6_reg_transitive_opaque_type_still_opaque"
    [("TransA.xy", transModA), ("TransB.xy", transModB),
     ("TransCBad.xy",
      "core module TransCBad exposing (bad)\n" ++
      "import TransB\n\n" ++
      "bad : TransB.Outer -> Int\n" ++
      "bad o = o.inner\n")]
    "opaque"

  -- === CLI OS Shell Confinement & Diagnostic Pretty-Printing Regressions ===
  assertReject "cli_reject_process_args_in_core"
    "core module BadOs1 exposing (f)\n\nf : Unit -> Result IoError (Array String)\nf () = Process.args ()\n"
    "shell"
  assertReject "cli_reject_env_get_in_format"
    "format module BadOs2 exposing (f)\n\nf : Unit -> Result IoError (Maybe String)\nf () = Env.get &\"HOME\"\n"
    "shell"
  assertReject "cli_reject_dir_list_in_core"
    "core module BadOs3 exposing (f)\n\nf : Unit -> Result IoError (Array String)\nf () = Dir.list &\".\"\n"
    "shell"
  assertReject "cli_reject_time_in_format"
    "format module BadOs4 exposing (f)\n\nf : Unit -> Int\nf () = Time.nowMs ()\n"
    "shell"
  assertReject "block_a_reject_monotonic_ns_in_core"
    "core module BadTimeNs exposing (f)\n\nf : Unit -> Int\nf () = Time.monotonicNs ()\n"
    "shell"
  assertReject "block_a_reject_sleep_ms_in_format"
    "format module BadSleep exposing (f)\n\nf : Int -> Unit\nf n = Time.sleepMs n\n"
    "shell"
  assertReject "cli_reject_file_exists_in_core"
    "core module BadOs5 exposing (f)\n\nf : Unit -> Bool\nf () = File.exists &\"a\"\n"
    "shell"
  assertReject "cli_diag_unescapes_canonical_module_type"
    ("format module Format.Sub exposing (Thing(..), bad)\n\n" ++
     "record Thing = { x : Int }\n" ++
     "bad : Int -> Thing\n" ++
     "bad n = n\n")
    "Format.Sub.Thing"
  assertReject "slotmap_set_rejects_linear_elem"
    ("core module SmLinSet exposing (Tok(..), bad)\n\n" ++
     "import Std.SlotMap exposing (SlotMap, SlotId)\n\nlinear record Tok = { n : Int }\n" ++
     "bad : SlotMap Tok -> SlotId Tok -> Tok -> (SlotMap Tok, Bool)\n" ++
     "bad sm id t = SlotMap.set sm id t\n")
    "linear"
  assertReject "compact_slotmap_set_rejects_linear_elem"
    ("core module CsmLinSet exposing (Tok(..), bad)\n\n" ++
     "import Std.CompactSlotMap exposing (CompactSlotMap, CompactSlotId)\n\nlinear record Tok = { n : Int }\n" ++
     "bad : CompactSlotMap Tok -> CompactSlotId Tok -> Tok -> (CompactSlotMap Tok, Bool)\n" ++
     "bad sm id t = CompactSlotMap.set sm id t\n")
    "linear"

private def testDifferentialSuite (tc : Toolchain) : IO Unit := do
  -- === Milestone 1 differential suite (now also leak-checked!) ===
  runDifferentialCase tc "arith_basic"
    "core module Arith exposing (main)\n\n-- line comment\n{- nested {- block -} comment -}\nsub : Int -> Int -> Int\nsub a b = a - b\n\nmain : Int\nmain = 0xFF + 1_000 - 2 * 3 + sub 10 (-5)\n"
    (.ok (.int (255 + 1000 - 6 + 15)))

  runDifferentialCase tc "euclid_neg_div_pos"
    "core module Euclid1 exposing (main)\n\nmain : Int\nmain = ((-7) / 2) * 100 + ((-7) % 2) * 10 + ((-1) % 10)\n"
    (.ok (.int (-400 + 10 + 9)))

  runDifferentialCase tc "euclid_neg_div_neg"
    "core module Euclid2 exposing (main)\n\nmain : Int\nmain = ((-7) / (-2)) * 10 + ((-7) % (-2))\n"
    (.ok (.int 41))

  runDifferentialCase tc "euclid_i64min_divisor_neg1"
    "core module EuclidMin1 exposing (main)\n\nmain : Int\nmain =\n  let m = -9223372036854775808\n      q = (-1) / m\n      r = (-1) % m\n  in case q == 1 && r == 9223372036854775807\n    | True -> 1\n    | False -> 0\n"
    (.ok (.int 1))

  runDifferentialCase tc "euclid_i64min_self_and_plus1"
    "core module EuclidMin2 exposing (main)\n\nmain : Int\nmain =\n  let m = -9223372036854775808\n      ok1 = (m / m == 1) && (m % m == 0)\n      ok2 = ((m + 1) / m == 1) && ((m + 1) % m == 1)\n      ok3 = (9223372036854775807 / m == 0) && (9223372036854775807 % m == 9223372036854775807)\n  in case ok1 && ok2 && ok3\n    | True -> 7\n    | False -> 0\n"
    (.ok (.int 7))

  runDifferentialCase tc "short_circuit"
    "format module Sc exposing (main)\n\nmain : Bool\nmain =\n  let a = False && (1 / 0 == 0)\n      b = True || (1 / 0 == 0)\n      c = not a && b\n  in c\n"
    (.ok (.bool true))

  runDifferentialCase tc "nested_let_and_hm_helper"
    "format module Nested exposing (main)\n\nscale x k = x * k + 0\n\nmain : Int\nmain =\n  let _unused = 999\n      _ = 123\n      a =\n        let b = 3\n            b = b + 4\n        in scale b 2\n      c = a + 6\n  in c\n"
    (.ok (.int 20))

  runDifferentialCase tc "pipe_data_first"
    "core module Pipe exposing (main)\n\nsub : Int -> Int -> Int\nsub a b = a - b\n\nmul : Int -> Int -> Int\nmul a b = a * b\n\nmain : Bool\nmain = (10 |> sub 3 |> mul 4) == 28 && (10 |> sub 3 == 7) && (False |> not)\n"
    (.ok (.bool true))

  runDifferentialCase tc "case_i64min_and_nontaken_trap"
    "format module CaseEdge exposing (main)\n\ncheck : Int -> Int\ncheck x =\n  case x\n    | -9223372036854775808 -> 42\n    | 0 -> 1 / 0\n    | _ -> 99\n\nmain : Int\nmain = check (-9223372036854775808)\n"
    (.ok (.int 42))

  runDifferentialCase tc "case_and_guards"
    "core module Guards exposing (main)\n\nclassify : Int -> Int\nclassify x =\n  let d = x - 10\n  in case\n    | d < 0     -> -1\n    | d == 0    -> 0\n    | otherwise -> 1\n\nscore : Int -> Int\nscore n =\n  case n\n    | -1 -> 100\n    | 0  -> 200\n    | k\n      | k > 10    -> k * 2 + classify k\n      | otherwise -> k + classify k\n\nmain : Int\nmain = score (-1) + score 0 + score 5 + score 15\n"
    (.ok (.int (100 + 200 + (5 + (-1)) + (30 + 1))))

  runDifferentialCase tc "unit_main"
    "format module UnitMod exposing (main)\n\nmain : Unit\nmain =\n  case () == ()\n    | True -> ()\n    | False -> ()\n"
    (.ok .unit)

  runDifferentialCase tc "recursion_and_mutual"
    "core module Rec exposing (main)\n\nfib : Int -> Int\nfib n decreases n =\n  case n <= 1\n    | True ->\n      case n <= 0\n        | True -> 0\n        | False -> 1\n    | False -> fib (n - 1) + fib (n - 2)\n\nisEven : Int -> Bool\nisEven n decreases n =\n  case n <= 0\n    | True -> True\n    | False -> isOdd (n - 1)\n\nisOdd : Int -> Bool\nisOdd n decreases n =\n  case n <= 0\n    | True -> False\n    | False -> isEven (n - 1)\n\nsumTo : Int -> Int -> Int\nsumTo n acc decreases n =\n  case n <= 0\n    | True  -> acc\n    | False -> sumTo (n - 1) (acc + n)\n\nmain : Int\nmain =\n  let f = fib 15\n      s = sumTo 100 0\n  in case isEven 20 && not (isOdd 20)\n    | True  -> f + s\n    | False -> 0\n"
    (.ok (.int (610 + 5050)))

  -- === Milestone 2 differential suite (updated for M3 affine ownership & Stage 5 explicit Box!) ===
  runDifferentialCase tc "m2_generic_tree_and_eq"
    ("core module Trees exposing (main)\n\n" ++
     "data Tree a\n" ++
     "  = Leaf\n" ++
     "  | Node (Box (Tree a)) a (Box (Tree a))\n" ++
     "  deriving (Eq)\n\n" ++
     "mapTree : Tree a -> &(a -> b) -> Tree b\n" ++
     "mapTree t f =\n" ++
     "  case t\n" ++
     "    | Leaf -> Leaf\n" ++
     "    | Node l v r -> Node (Box.new (mapTree (Box.unbox l) f)) (f v) (Box.new (mapTree (Box.unbox r) f))\n\n" ++
     "sumTree : Tree Int -> Int\n" ++
     "sumTree t =\n" ++
     "  case t\n" ++
     "    | Leaf -> 0\n" ++
     "    | Node l v r -> sumTree (Box.unbox l) + v + sumTree (Box.unbox r)\n\n" ++
     "main : Int\n" ++
     "main =\n" ++
     "  let t1 = Node (Box.new (Node (Box.new Leaf) 1 (Box.new Leaf))) 2 (Box.new (Node (Box.new Leaf) 3 (Box.new Leaf)))\n" ++
     "      f10 = \\x -> x * 10\n" ++
     "      fgt = \\x -> x > 1\n" ++
     "      t2 = copy t1 |> mapTree &f10\n" ++
     "      t3 = Node (Box.new (Node (Box.new Leaf) 10 (Box.new Leaf))) 20 (Box.new (Node (Box.new Leaf) 30 (Box.new Leaf)))\n" ++
     "      t4 = copy t1 |> mapTree &fgt\n" ++
     "      eqOk = (t2 == t3) && (t1 != t2) && (t4 == Node (Box.new (Node (Box.new Leaf) False (Box.new Leaf))) True (Box.new (Node (Box.new Leaf) True (Box.new Leaf))))\n" ++
     "  in case eqOk\n" ++
     "    | True -> sumTree t2\n" ++
     "    | False -> -1\n")
    (.ok (.int 60))

  runDifferentialCase tc "m2_records_nested_updates"
    ("core module Records exposing (main)\n\n" ++
     "record Point =\n" ++
     "  { x : Int\n" ++
     "  , y : Int\n" ++
     "  } deriving (Eq, Ord)\n\n" ++
     "record Player =\n" ++
     "  { pos : Point\n" ++
     "  , score : Int\n" ++
     "  } deriving (Eq)\n\n" ++
     "record GameState =\n" ++
     "  { player : Player\n" ++
     "  , level : Int\n" ++
     "  } deriving (Eq)\n\n" ++
     "record Entry k v =\n" ++
     "  { key : k\n" ++
     "  , val : v\n" ++
     "  } deriving (Eq)\n\n" ++
     "main : Int\n" ++
     "main =\n" ++
     "  let x = 3\n" ++
     "      y = 4\n" ++
     "      p0 = Point { x, y }\n" ++
     "      st0 = GameState { player = Player { pos = p0, score = 10 }, level = 1 }\n" ++
     "      st1 = { st0 | player.pos.x = st0.player.pos.x + 7, player.score = st0.player.score + 90 }\n" ++
     "      okMeta = st1.player.pos.y == 4 && st1.level == 1\n" ++
     "      Player { pos = Point { x = nx, .. }, score } = st1.player\n" ++
     "      e1 = Entry { key = 1, val = True }\n" ++
     "      e2 = { copy e1 | val = False }\n" ++
     "  in case e1 != e2 && okMeta\n" ++
     "    | True -> nx + score\n" ++
     "    | False -> -1\n")
    (.ok (.int 110))

  runDifferentialCase tc "m2_unboxed_and_deriving_ord"
    ("core module OrdTest exposing (main)\n\n" ++
     "data NodeId = NodeId Int deriving (Eq, Ord)\n" ++
     "data Color = Red | Green | Blue deriving (Eq, Ord)\n" ++
     "record Tag = { color : Color, id : NodeId } deriving (Eq, Ord)\n\n" ++
     "ordCode : Ordering -> Int\n" ++
     "ordCode o =\n" ++
     "  case o\n" ++
     "    | LT -> -1\n" ++
     "    | EQ -> 0\n" ++
     "    | GT -> 1\n\n" ++
     "main : Int\n" ++
     "main =\n" ++
     "  let t1 = Tag { color = Red, id = NodeId 5 }\n" ++
     "      t2 = Tag { color = Red, id = NodeId 9 }\n" ++
     "      t3 = Tag { color = Green, id = NodeId 1 }\n" ++
     "      c1 = ordCode (Tag.compare &t1 &t2)\n" ++
     "      c2 = ordCode (Tag.compare &t2 &t2)\n" ++
     "      c3 = ordCode (Tag.compare &t3 &t2)\n" ++
     "      c4 = ordCode (Color.compare &Blue &Red)\n" ++
     "  in c1 * 1000 + c2 * 100 + c3 * 10 + c4\n")
    (.ok (.int (-1000 + 0 + 10 + 1)))

  runDifferentialCase tc "m2_closures_hof_tuples"
    ("core module Closures exposing (main)\n\n" ++
     "makeAffine : Int -> Int -> (Int -> Int)\n" ++
     "makeAffine m b = \\x -> m * x + b\n\n" ++
     "applyTwice : (a -> a) -> a -> a\n" ++
     "applyTwice f x = f (f x)\n\n" ++
     "inc : Int -> Int\n" ++
     "inc n = n + 1\n\n" ++
     "swap : (a, b) -> (b, a)\n" ++
     "swap (a, b) = (b, a)\n\n" ++
     "mapMaybe : Maybe a -> (a -> b) -> Maybe b\n" ++
     "mapMaybe m f =\n" ++
     "  case m\n" ++
     "    | Nothing -> Nothing\n" ++
     "    | Just v -> Just (f v)\n\n" ++
     "main : Int\n" ++
     "main =\n" ++
     "  let f = makeAffine 3 2\n" ++
     "      a = applyTwice f 4\n" ++
     "      b = applyTwice inc 10\n" ++
     "      (flag, n) = swap (b, True)\n" ++
     "      m = Just 5 |> mapMaybe (\\v -> v + n)\n" ++
     "  in case (flag, m)\n" ++
     "    | (True, Just k) -> a + k\n" ++
     "    | _ -> -1\n")
    (.ok (.int (44 + 17)))

  runDifferentialCase tc "m2_nested_patterns_result"
    ("core module NestedPats exposing (main)\n\n" ++
     "record Cell = { tag : Int, inner : Maybe Int }\n\n" ++
     "evalRes : Result Int Cell -> Int\n" ++
     "evalRes r =\n" ++
     "  case r\n" ++
     "    | Err code -> -code\n" ++
     "    | Ok (Cell { tag = 0, inner = Nothing }) -> 100\n" ++
     "    | Ok (Cell { tag = 0, inner = Just v }) -> 200 + v\n" ++
     "    | Ok (Cell { tag, inner = Just v }) -> tag * 10 + v\n" ++
     "    | Ok (Cell { tag, inner = Nothing }) -> tag * 10\n\n" ++
     "main : Int\n" ++
     "main =\n" ++
     "  evalRes (Err 5)\n" ++
     "    + evalRes (Ok (Cell { tag = 0, inner = Nothing }))\n" ++
     "    + evalRes (Ok (Cell { tag = 0, inner = Just 7 }))\n" ++
     "    + evalRes (Ok (Cell { tag = 3, inner = Just 4 }))\n" ++
     "    + evalRes (Ok (Cell { tag = 2, inner = Nothing }))\n")
    (.ok (.int (-5 + 100 + 207 + 34 + 20)))

  runDifferentialCase tc "m2_polymorphic_eq"
    ("core module PolyEq exposing (main)\n\n" ++
     "record Pair = { a : Int, b : Bool } deriving (Eq)\n\n" ++
     "same : Eq a => a -> a -> Bool\n" ++
     "same x y = x == y\n\n" ++
     "main : Bool\n" ++
     "main =\n" ++
     "  same 5 5\n" ++
     "    && not (same 5 6)\n" ++
     "    && same (Just (Pair { a = 1, b = True })) (Just (Pair { a = 1, b = True }))\n" ++
     "    && not (same (Just 1) Nothing)\n")
    (.ok (.bool true))

  runDifferentialCase tc "m2_float_and_int_quot"
    ("core module FloatOps exposing (main)\n\n" ++
     "main : Bool\n" ++
     "main =\n" ++
     "  let a = 1.5 + 2.5\n" ++
     "      b = a * Float.fromInt 4\n" ++
     "      c = Float.sqrt b\n" ++
     "      d = (c - 1.0) / 3.0\n" ++
     "      negZ = -0.0\n" ++
     "      qOk = (Int.quot (-7) 2 == -3) && (Int.rem (-7) 2 == -1)\n" ++
     "  in (c == 4.0)\n" ++
     "    && (d == 1.0)\n" ++
     "    && (negZ == 0.0)\n" ++
     "    && (-2.5) < 1.0\n" ++
     "    && (Float.compare &2.0 &3.0 == LT)\n" ++
     "    && (Float.abs (-3.25) == 3.25)\n" ++
     "    && qOk\n")
    (.ok (.bool true))

  runDifferentialCase tc "m2_byte_and_char"
    ("core module ByteChar exposing (main)\n\n" ++
     "unwrapByte : Maybe Byte -> Int\n" ++
     "unwrapByte mb =\n" ++
     "  case mb\n" ++
     "    | Nothing -> -1\n" ++
     "    | Just b -> Byte.toInt b\n\n" ++
     "charScore : Maybe Char -> Int\n" ++
     "charScore mc =\n" ++
     "  case mc\n" ++
     "    | Nothing -> -1\n" ++
     "    | Just 'A' -> 100\n" ++
     "    | Just c -> Char.toInt c\n\n" ++
     "main : Int\n" ++
     "main =\n" ++
     "  let bSum =\n" ++
     "        case (Byte.fromInt 200, Byte.fromInt 50)\n" ++
     "          | (Just x, Just y) -> Byte.toInt (x + y - x)\n" ++
     "          | _ -> 0\n" ++
     "      bOob = unwrapByte (Byte.fromInt 256) + unwrapByte (Byte.fromInt (-1))\n" ++
     "      cOk = charScore (Char.fromInt 65)\n" ++
     "      cSurrogate = charScore (Char.fromInt 55296)\n" ++
     "      cLit = Char.toInt '\\n'\n" ++
     "  in bSum + bOob + cOk + cSurrogate + cLit\n")
    (.ok (.int (50 + (-2) + 100 + (-1) + 10)))

  -- === Milestone 3 differential suite (all verified with XYLEM_CHECK_LEAKS=1!) ===

  -- M3.1: `String` ops + strict RFC 3629 `String.fromUtf8` (valid + invalid UTF-8 never U+FFFD!)
  runDifferentialCase tc "m3_string_ops_and_utf8"
    ("format module StrTest exposing (main)\n\n" ++
     "mkByte : Byte -> Int -> Byte\n" ++
     "mkByte fallback n =\n" ++
     "  case Byte.fromInt n\n" ++
     "    | Just b -> b\n" ++
     "    | Nothing -> fallback\n\n" ++
     "main : Int\n" ++
     "main =\n" ++
     "  let a = \"hello \"\n" ++
     "      b = String.fromInt 42\n" ++
     "      c = String.append a b\n" ++
     "      okEq = (c == \"hello 42\") && (c != \"world\")\n" ++
     "      okCmp = (String.compare &\"abc\" &\"abd\" == LT) && (String.compare &c &c == EQ)\n" ++
     "      b0 = Byte.toInt (String.byteAt &c 0)\n" ++
     "      z = String.byteAt &c 0\n" ++
     "      validUtf8 = [mkByte z 72, mkByte z 105, mkByte z 33]\n" ++
     "      badUtf8 = [mkByte z 65, mkByte z 255, mkByte z 254]\n" ++
     "      surrogateUtf8 = [mkByte z 237, mkByte z 160, mkByte z 128]\n" ++
     "      r1 =\n" ++
     "        case String.fromUtf8 validUtf8\n" ++
     "          | Ok s -> ifOk s\n" ++
     "          | Err _ -> -100\n" ++
     "      r2 =\n" ++
     "        case String.fromUtf8 badUtf8\n" ++
     "          | Ok _ -> -200\n" ++
     "          | Err idx -> idx\n" ++
     "      r3 =\n" ++
     "        case String.fromUtf8 surrogateUtf8\n" ++
     "          | Ok _ -> -300\n" ++
     "          | Err idx -> idx + 10\n" ++
     "  in case okEq && okCmp\n" ++
     "    | True -> String.length &c + b0 + r1 + r2 + r3\n" ++
     "    | False -> -1\n\n" ++
     "ifOk s =\n" ++
     "  case s == \"Hi!\"\n" ++
     "    | True -> 100\n" ++
     "    | False -> -50\n")
    (.ok (.int (8 + 104 + 100 + 1 + 10)))

  -- M3.2: Contiguous owned `Array a` (Int & String elements), in-place `set`/`push`/`swap`/`append`, `copy`, `==`
  runDifferentialCase tc "m3_array_ops_and_strings"
    ("format module ArrTest exposing (main)\n\n" ++
     "main : Int\n" ++
     "main =\n" ++
     "  let xs = [10, 20, 30]\n" ++
     "      xs2 = xs |> Array.push 40 |> Array.set 1 25 |> Array.swap 0 3\n" ++
     "      ys = copy xs2\n" ++
     "      xs3 = Array.set xs2 0 99\n" ++
     "      okEq = (ys == [40, 25, 30, 10]) && (xs3 != ys)\n" ++
     "      merged = Array.append xs3 [1, 2]\n" ++
     "      ss = [\"alpha\", \"beta\"]\n" ++
     "      ss2 = ss |> Array.set 0 \"gamma\" |> Array.push \"delta\"\n" ++
     "      ssCopy = copy ss2\n" ++
     "      okStrArr = (ss2 == ssCopy) && (String.length (Array.get &ss2 0) == 5)\n" ++
     "  in case okEq && okStrArr\n" ++
     "    | True -> Array.length &merged * 100 + copy (Array.get &merged 0) + copy (Array.get &ys 0)\n" ++
     "    | False -> -1\n")
    (.ok (.int (600 + 99 + 40)))

  -- M3.3: Slab-backed `Arena a` (crossing 64-element slab boundary!) with typed `ArenaId Node`, `&'a` borrows & heap-owning nodes
  runDifferentialCase tc "m3_arena_dag_borrows"
    ("format module ArenaTest exposing (main)\n\n" ++
     "import Std.Arena exposing (Arena, ArenaId)\n\nrecord Node = { label : String, weight : Int, next : Maybe (ArenaId Node) }\n\n" ++
     "fillArena : Arena Node -> Int -> Maybe (ArenaId Node) -> (Arena Node, Maybe (ArenaId Node))\n" ++
     "fillArena arn n prev decreases n =\n" ++
     "  case n <= 0\n" ++
     "    | True -> (arn, prev)\n" ++
     "    | False ->\n" ++
     "      let node = Node { label = String.fromInt n, weight = n, next = prev }\n" ++
     "          (arn2, id) = Arena.alloc arn node\n" ++
     "      in fillArena arn2 (n - 1) (Just id)\n\n" ++
     "walkSum : &'a (Arena Node) -> ArenaId Node -> Int -> Int -> Int\n" ++
     "walkSum arn id fuel acc decreases fuel =\n" ++
     "  case fuel <= 0\n" ++
     "    | True -> acc\n" ++
     "    | False ->\n" ++
     "      let n = Arena.get arn id\n" ++
     "          acc2 = acc + n.weight + String.length n.label\n" ++
     "      in case n.next\n" ++
     "        | Nothing -> acc2\n" ++
     "        | Just nextId -> walkSum arn nextId (fuel - 1) acc2\n\n" ++
     "main : Int\n" ++
     "main =\n" ++
     "  let a0 = Arena.new ()\n" ++
     "      (a1, head) = fillArena a0 70 Nothing\n" ++
     "      total = case head\n" ++
     "        | Nothing -> 0\n" ++
     "        | Just h -> walkSum &a1 h (Arena.len &a1) 0\n" ++
     "  in total + Arena.len &a1\n")
    -- sum(1..70) = 2485; digits len(1..9)=9, len(10..70)=61*2=122 => 131; total = 2616; + 70 = 2686
    (.ok (.int 2686))

  -- M3.4: First-class read-only lifetimes (`&'a T`, structs holding `&'a T`, NLL release, `case &x`)
  runDifferentialCase tc "m3_lifetimes_and_nll"
    ("core module Lifetimes exposing (main)\n\n" ++
     "record View 'a = { text : &'a String, tag : Int }\n\n" ++
     "pickFirst : &'a String -> &'b String -> &'a String\n" ++
     "pickFirst a _b = a\n\n" ++
     "identityRef : &String -> &String\n" ++
     "identityRef r = r\n\n" ++
     "viewLen : View 'a -> Int\n" ++
     "viewLen v = String.length v.text + v.tag\n\n" ++
     "maybeRefLen : &(Maybe String) -> Int\n" ++
     "maybeRefLen m =\n" ++
     "  case m\n" ++
     "    | Nothing -> 0\n" ++
     "    | Just s -> String.length s\n\n" ++
     "main : Int\n" ++
     "main =\n" ++
     "  let s = \"hello\"\n" ++
     "      r = &s\n" ++
     "      v = View { text = identityRef r, tag = 10 }\n" ++
     "      n1 = viewLen v\n" ++
     "      -- NLL: `r` and `v` are no longer used below, so `s` can now be moved!\n" ++
     "      s2 = String.append s \" world\"\n" ++
     "      n2 =\n" ++
     "        let local = \"ignored\"\n" ++
     "        in String.length (pickFirst &s2 &local)\n" ++
     "      ms = Just (copy s2)\n" ++
     "      n3 = maybeRefLen &ms\n" ++
     "  in n1 + n2 + n3\n")
    (.ok (.int (15 + 11 + 11)))

  -- M3.5: Explicit `copy`, in-place String record replacement, partial field move & `..` drop (0 leaks!)
  runDifferentialCase tc "m3_copy_and_inplace_record_drops"
    ("core module Drops exposing (main)\n\n" ++
     "record User = { name : String, bio : String, age : Int } deriving (Eq)\n\n" ++
     "main : Int\n" ++
     "main =\n" ++
     "  let u0 = User { name = \"Ada\", bio = \"Mathematician\", age = 36 }\n" ++
     "      u1 = { copy u0 | name = \"Grace\", age = 85 }\n" ++
     "      u2 = { u1 | bio = String.append \"Admiral \" (copy u1.name) }\n" ++
     "      -- Destructure with `..` omitting heap-owning `bio` (must be dropped!)\n" ++
     "      User { name = n0, .. } = u0\n" ++
     "      -- Owned non-Copy field extraction (must drop sibling `bio` & shallow-free `u2`!)\n" ++
     "      n2 = u2.name\n" ++
     "      -- Closure capturing affine `String`, called twice, then dropped with 0 leaks!\n" ++
     "      prefix = \"Hi \"\n" ++
     "      greet = \\who -> String.append (copy prefix) who\n" ++
     "      g1 = greet n0\n" ++
     "      g2 = greet n2\n" ++
     "  in String.length &g1 + String.length &g2\n")
    (.ok (.int (6 + 8)))

  -- M3.6: User-defined `linear data`, `linear a` kinding (`Affine <: Linear`), lambda taking `linear` param
  runDifferentialCase tc "m3_linear_resources_and_kinding"
    ("core module LinearMod exposing (main)\n\n" ++
     "linear data Tx = Tx Int String\n\n" ++
     "passThrough : linear a -> linear a\n" ++
     "passThrough x = x\n\n" ++
     "applyLin : (Tx -> Int) -> Tx -> Int\n" ++
     "applyLin f tx = f tx\n\n" ++
     "finishTx : Bool -> Tx -> Int\n" ++
     "finishTx ok tx =\n" ++
     "  case ok\n" ++
     "    | True ->\n" ++
     "      let Tx id label = tx\n" ++
     "      in id + String.length &label\n" ++
     "    | False ->\n" ++
     "      let Tx id _ = tx\n" ++
     "      in -id\n\n" ++
     "main : Int\n" ++
     "main =\n" ++
     "  let s = passThrough \"affine-ok\"\n" ++
     "      tx1 = passThrough (Tx 40 \"commit\")\n" ++
     "      tx2 = Tx 10 \"rollback\"\n" ++
     "      a = finishTx True tx1\n" ++
     "      b = applyLin (\\(Tx id lbl) -> id + String.length &lbl) tx2\n" ++
     "  in a + b + String.length &s\n")
    (.ok (.int (46 + 18 + 9)))

  -- M3.7: Multi-module 4-layer project (`core` opaque + open types -> `pure` -> `pure` entry)
  runDifferentialModules tc "m3_multi_module_layers"
    [ ("CoreAccount.xy",
       "core module Core.Account exposing (Account, Money(..), openAcc, deposit, balance)\n\n" ++
       "data Money = Money Int deriving (Eq, Ord)\n" ++
       "record Account = { owner : String, cents : Money }\n\n" ++
       "openAcc : String -> Int -> Account\n" ++
       "openAcc owner initial = Account { owner, cents = Money initial }\n\n" ++
       "deposit : Account -> Money -> Account\n" ++
       "deposit acc (Money delta) =\n" ++
       "  let Money cur = acc.cents\n" ++
       "  in { acc | cents = Money (cur + delta) }\n\n" ++
       "balance : &Account -> Int\n" ++
       "balance acc =\n" ++
       "  let Money c = acc.cents\n" ++
       "  in c + String.length acc.owner\n")
    , ("PureLedger.xy",
       "format module Pure.Ledger exposing (runLedger)\n" ++
       "import Core.Account as Acc exposing (Money(..))\n\n" ++
       "runLedger : String -> Int -> Int\n" ++
       "runLedger who bonus =\n" ++
       "  let a0 = Acc.openAcc who 100\n" ++
       "      a1 = Acc.deposit a0 (Money bonus)\n" ++
       "  in Acc.balance &a1\n")
    , ("App.xy",
       "format module App exposing (main)\n" ++
       "import Pure.Ledger\n\n" ++
       "main : Int\n" ++
       "main = Ledger.runLedger \"Ada\" 250\n")
    ]
    (.ok (.int (100 + 250 + 3)))

  -- M3.8: Return `String` directly from `main` (verifies `xylem_print_str` + `xylem_str_free` + 0 leaks)
  runDifferentialCase tc "m3_main_returns_string"
    "core module HelloStr exposing (main)\n\nmain : String\nmain = String.append \"Xylem \" (String.fromInt 3)\n"
    (.ok (.string "Xylem 3"))

  -- M5 Batch 2: `&'a Copy -> &'a Copy` identity (`C1-1-13`) & injective `A.B` vs `A_B` modules (`SEAM-1-2a`)
  runDifferentialCase tc "m5_b2_borrow_copy_identity"
    "core module BorrowCopyId exposing (main)\n\nidRef : &'a Int -> &'a Int\nidRef x = x\n\nmain : Int\nmain =\n  let n = 42\n  in copy (idRef &n)\n"
    (.ok (.int 42))

  runDifferentialModules tc "m5_b2_injective_module_qualify"
    [ ("AB_dot.xy", "core module A.B exposing (val)\n\nval : Int\nval = 10\n")
    , ("AB_us.xy", "core module A_B exposing (val)\n\nval : Int\nval = 32\n")
    , ("App.xy", "core module App exposing (main)\nimport A.B as DotMod\nimport A_B as UsMod\n\nmain : Int\nmain = DotMod.val + UsMod.val\n")
    ]
    (.ok (.int 42))

  -- M5 Batch 3: User vars named `_drp`/`_ret` (`C2-1-1`), injective mangling `Foo__Int` vs `Foo a` (`C2-1-2`),
  -- mutual single-field ADTs (`C2-1-6`), and `Float.fromInt` `|n| > 2^53` parity (`SEAM-1-7`)
  runDifferentialCase tc "m5_b3_user_vars_named_drp_ret"
    ("core module ReservedUserVars exposing (main)\n\n" ++
     "helper : String -> Int\n" ++
     "helper _ret =\n" ++
     "  let _drp = String.append _ret \" world\"\n" ++
     "      _ref = \"unused\"\n" ++
     "      _fs = \"also_unused\"\n" ++
     "  in String.length &_drp + String.length &_ref - String.length &_ref + String.length &_fs - String.length &_fs\n\n" ++
     "main : Int\n" ++
     "main = helper \"hello\"\n")
    (.ok (.int 11))

  runDifferentialCase tc "m5_b3_injective_mono_mangling"
    ("core module MonoClash exposing (main)\n\n" ++
     "data Foo__Int = MkMono Int deriving (Eq)\n" ++
     "data Foo a = MkPoly a deriving (Eq)\n\n" ++
     "f__Int : Int -> Int\n" ++
     "f__Int x = x + 100\n\n" ++
     "f : a -> a\n" ++
     "f x = x\n\n" ++
     "main : Int\n" ++
     "main =\n" ++
     "  let a = MkMono 1 == MkMono 1\n" ++
     "      b = MkPoly 2 == MkPoly 2\n" ++
     "  in case a && b\n" ++
     "    | True -> f__Int (f 23)\n" ++
     "    | False -> -1\n")
    (.ok (.int 123))

  runDifferentialCase tc "m5_b3_mutual_single_field_adt_no_unbox_cycle"
    ("core module MutualUnbox exposing (main)\n\n" ++
     "data CycA = CycA (Box CycB)\n" ++
     "data CycB = CycB (Box CycA)\n\n" ++
     "step : Maybe CycA -> Int\n" ++
     "step m =\n" ++
     "  case m\n" ++
     "    | Nothing -> 7\n" ++
     "    | Just (CycA _) -> 99\n\n" ++
     "main : Int\n" ++
     "main = step Nothing\n")
    (.ok (.int 7))

  runDifferentialCase tc "m5_b3_float_from_int_large_parity"
    ("core module FloatFromIntEdge exposing (main)\n\n" ++
     "main : Bool\n" ++
     "main =\n" ++
     "  let a = Float.fromInt 9007199254740993\n" ++
     "      b = Float.fromInt (-9007199254740993)\n" ++
     "      c = Float.fromInt 9223372036854775807\n" ++
     "      d = Float.fromInt (-9223372036854775808)\n" ++
     "  in (a == Float.fromInt 9007199254740992)\n" ++
     "    && (b == Float.fromInt (-9007199254740992))\n" ++
     "    && c > 0.0\n" ++
     "    && d < 0.0\n" ++
     "    && (c + d == 0.0)\n")
    (.ok (.bool true))

  -- M5 Batch 4: Non-ASCII Char UTF-8 parity (`C4-1-16`), parser borrow/not/copy/trailing-comma/multiline-exposing
  -- (`C4-1-7`, `C4-1-8`, `C4-1-9`, `C4-1-14`, `C4-1-15`, `C4-1-18`), and `A_M_B` vs `A$B_M` LLVM mangling (`SEAM-1-2c`)
  runDifferentialCase tc "m5_b4_non_ascii_char_utf8_parity"
    "core module Utf8Char exposing (main)\n\nmain : Char\nmain = 'λ'\n"
    (.ok (.char 'λ'))

  runDifferentialModules tc "m5_b4_qual_ctor_open_and_syntax"
    [ ("Colors.xy", "core module Colors\nexposing (Color(..))\n\ndata Color = Red | Blue\n")
    , ("App.xy",
       "core module App\nexposing (main)\n" ++
       "import Colors\n\n" ++
       "data PairRef 'a = PairRef &'a String &'a String\n" ++
       "record Coord = { x : Int, y : Int }\n\n" ++
       "isZero : Int -> Bool\n" ++
       "isZero n = n == 0\n\n" ++
       "sumPair : PairRef 'a -> Int\n" ++
       "sumPair (PairRef a b) = String.length a + String.length b\n\n" ++
       "idInt : Int -> Int\n" ++
       "idInt n = n\n\n" ++
       "main : Int\n" ++
       "main =\n" ++
       "  let s1 = \"hi\\'\"\n" ++
       "      s2 = \"ok\"\n" ++
       "      c1 = '\\\"'\n" ++
       "      b1 = not isZero 5\n" ++
       "      b2 = not not True\n" ++
       "      col = Colors.Blue\n" ++
       "      bx = Coord { x = 1, y = 2 }\n" ++
       "      bx2 = { bx | x = 10, }\n" ++
       "      arr = [case | b1 && b2 -> 10 | otherwise -> 0, idInt copy bx2.x]\n" ++
       "      cScore = case col\n" ++
       "        | _ -> case c1 == '\"'\n" ++
       "          | True -> 1\n" ++
       "          | False -> 0\n" ++
       "  in sumPair (PairRef &s1 &s2) + copy (Array.get &arr 0) + copy (Array.get &arr 1) + cScore\n")
    ]
    (.ok (.int (3 + 2 + 10 + 10 + 1)))

  runDifferentialModules tc "m5_b4_injective_llvm_fn_and_ty_mangling"
    [ ("A_M_m.xy", "core module A_M_m exposing (f)\n\nf : Int -> Int\nf x = x + 10\n")
    , ("A.xy", "core module A exposing (m_M_f)\n\nm_M_f : Int -> Int\nm_M_f x = x + 20\n")
    , ("App.xy",
       "core module App exposing (main)\n" ++
       "import A_M_m\n" ++
       "import A\n\n" ++
       "data Arr_Int_E = MkFake String\n\n" ++
       "main : Int\n" ++
       "main =\n" ++
       "  let a = [1, 2, 3]\n" ++
       "      f = MkFake \"abc\"\n" ++
       "      n = case f\n" ++
       "        | MkFake s -> String.length &s\n" ++
       "  in A_M_m.f 1 + A.m_M_f 2 + Array.length &a + n\n")
    ]
    (.ok (.int (11 + 22 + 3 + 3)))

  -- === Stage 1 differential suite: global HM principal inference & explicit `Eq a =>` ===
  runDifferentialCase tc "stage1_global_hm_inference_core_and_exports"
    ("core module GlobalHm exposing (main, id, listLen, isEven)\n\n" ++
     "data List a = Nil | Cons a (Box (List a))\n\n" ++
     "main =\n" ++
     "  let n = id 10\n" ++
     "      b = id True\n" ++
     "      s = id \"hello\"\n" ++
     "      xs = Cons 1 (Box.new (Cons 2 (Box.new (Cons 3 (Box.new Nil)))))\n" ++
     "      ys = Cons True (Box.new (Cons False (Box.new Nil)))\n" ++
     "      ev = isEven 6\n" ++
     "  in case b && ev\n" ++
     "    | True -> n + String.length &s + listLen xs + listLen ys\n" ++
     "    | False -> 0\n\n" ++
     "id x = x\n\n" ++
     "listLen xs =\n" ++
     "  case xs\n" ++
     "    | Nil -> 0\n" ++
     "    | Cons _ rest -> 1 + listLen (Box.unbox rest)\n\n" ++
     "isEven n decreases n =\n" ++
     "  case\n" ++
     "    | n <= 0 -> True\n" ++
     "    | otherwise -> isOdd (n - 1)\n\n" ++
     "isOdd n decreases n =\n" ++
     "  case\n" ++
     "    | n <= 0 -> False\n" ++
     "    | otherwise -> isEven (n - 1)\n")
    (.ok (.int (10 + 5 + 3 + 2)))

  runDifferentialCase tc "stage1_unannot_principal_linear_and_eq"
    ("core module PrincipalKinds exposing (main)\n\n" ++
     "linear data Tx = Tx Int\n\n" ++
     "bothEq : (Eq a, Eq b) => a -> a -> b -> b -> Bool\n" ++
     "bothEq x1 x2 y1 y2 = (x1 == x2) && (y1 == y2)\n\n" ++
     "bumpTx (Tx k) = Tx (k + 1)\n\n" ++
     "repeatApply n f x decreases n =\n" ++
     "  case\n" ++
     "    | n <= 0 -> x\n" ++
     "    | otherwise ->\n" ++
     "      let next = f x\n" ++
     "      in repeatApply (n - 1) f next\n\n" ++
     "main =\n" ++
     "  let t1 = idVal (Tx 7)\n" ++
     "      t1b = repeatApply 3 bumpTx t1\n" ++
     "      t2 = keepFirst t1b \"dropped\"\n" ++
     "      (s, Tx n) = swapPair (t2, \"ok\")\n" ++
     "      ok1 = same 3 3 && same True True && bothEq 4 4 \"a\" \"a\"\n" ++
     "  in case ok1\n" ++
     "    | True -> n + String.length &s + repeatApply 2 (\\k -> k + 5) 0\n" ++
     "    | False -> 0\n\n" ++
     "idVal x = x\n" ++
     "keepFirst x _y = x\n" ++
     "swapPair p =\n" ++
     "  let (a, b) = p\n" ++
     "  in (b, a)\n" ++
     "same x y = x == y\n")
    (.ok (.int (10 + 2 + 10)))

  runDifferentialCase tc "stage1_unannot_single_borrow_return_and_multi_borrow_non_return"
    ("format module BorrowInfer exposing (main, firstElem, sumLens, sumPair)\n\n" ++
     "firstElem arr = Array.get arr 0\n\n" ++
     "sumLens s1 s2 = String.length s1 + String.length s2\n\n" ++
     "sumPair (a, b) = String.length a + String.length b\n\n" ++
     "main =\n" ++
     "  let xs = [\"alpha\", \"beta\"]\n" ++
     "      h = firstElem &xs\n" ++
     "      s = \"xy\"\n" ++
     "  in sumLens h &s + sumPair (h, &s)\n")
    (.ok (.int 14))

  runDifferentialModules tc "stage1_multimodule_unannot_poly_export"
    [ ("Lib.xy",
       "core module Lib exposing (id, same)\n\n" ++
       "id x = x\n\n" ++
       "same x y = x == y\n")
    , ("App.xy",
       "core module App exposing (main)\n" ++
       "import Lib\n\n" ++
       "linear data Tx = Tx Int\n\n" ++
       "main =\n" ++
       "  let Tx n = Lib.id (Tx 9)\n" ++
       "      m = Lib.id 4\n" ++
       "  in case Lib.same m 4 && Lib.same \"k\" \"k\"\n" ++
       "    | True -> n + m\n" ++
       "    | False -> 0\n")
    ]
    (.ok (.int 13))

  -- === Runtime Trap Differential Suite (Int + Float + Byte + Array/Arena/String OOB) ===
  runDifferentialCase tc "trap_add_overflow"
    "format module T1 exposing (main)\n\nmain : Int\nmain = 9223372036854775807 + 1\n"
    (.trap .intOverflow)

  runDifferentialCase tc "trap_sub_overflow"
    "format module T2 exposing (main)\n\nmain : Int\nmain = (-9223372036854775808) - 1\n"
    (.trap .intOverflow)

  runDifferentialCase tc "trap_mul_overflow"
    "format module T3 exposing (main)\n\nmain : Int\nmain = 3037000500 * 3037000500\n"
    (.trap .intOverflow)

  runDifferentialCase tc "trap_neg_i64min"
    "format module T4 exposing (main)\n\nmain : Int\nmain =\n  let m = -9223372036854775808\n  in -m\n"
    (.trap .intOverflow)

  runDifferentialCase tc "trap_div_zero"
    "format module T5 exposing (main)\n\nmain : Int\nmain = 10 / 0\n"
    (.trap .divByZero)

  runDifferentialCase tc "trap_mod_zero"
    "format module T6 exposing (main)\n\nmain : Int\nmain = 10 % 0\n"
    (.trap .divByZero)

  runDifferentialCase tc "trap_div_i64min_neg1"
    "format module T7 exposing (main)\n\nmain : Int\nmain = (-9223372036854775808) / (-1)\n"
    (.trap .intOverflow)

  runDifferentialCase tc "trap_mod_i64min_neg1"
    "format module T8 exposing (main)\n\nmain : Int\nmain = (-9223372036854775808) % (-1)\n"
    (.trap .intOverflow)

  runDifferentialCase tc "trap_float_nan_div"
    "format module F1 exposing (main)\n\nmain : Float\nmain = 0.0 / 0.0\n"
    (.trap .nonFiniteFloat)

  runDifferentialCase tc "trap_float_inf_div"
    "format module F2 exposing (main)\n\nmain : Float\nmain = 1.0 / 0.0\n"
    (.trap .nonFiniteFloat)

  runDifferentialCase tc "trap_float_sqrt_neg"
    "format module F3 exposing (main)\n\nmain : Float\nmain = Float.sqrt (-1.0)\n"
    (.trap .nonFiniteFloat)

  runDifferentialCase tc "trap_float_mul_overflow"
    "format module F4 exposing (main)\n\nmain : Float\nmain = 1.0e308 * 10.0\n"
    (.trap .nonFiniteFloat)

  runDifferentialCase tc "trap_byte_add_overflow"
    "format module B1 exposing (main)\n\nmain : Int\nmain =\n  case (Byte.fromInt 200, Byte.fromInt 100)\n    | (Just a, Just b) -> Byte.toInt (a + b)\n    | _ -> 0\n"
    (.trap .byteOverflow)

  runDifferentialCase tc "trap_byte_sub_underflow"
    "format module B2 exposing (main)\n\nmain : Int\nmain =\n  case (Byte.fromInt 10, Byte.fromInt 20)\n    | (Just a, Just b) -> Byte.toInt (a - b)\n    | _ -> 0\n"
    (.trap .byteOverflow)

  runDifferentialCase tc "trap_array_oob"
    "format module O1 exposing (main)\n\nmain : Int\nmain =\n  let xs = [1, 2, 3]\n  in copy (Array.get &xs 5)\n"
    (.trap .indexOutOfBounds)

  runDifferentialCase tc "trap_arena_wrong_arena_handle"
    ("format module O2 exposing (main)\n\n" ++
     "import Std.Arena\n\nmain : Int\n" ++
     "main =\n" ++
     "  let (a1, id1) = Arena.alloc (Arena.new ()) 7\n" ++
     "      (a2, _id2) = Arena.alloc (Arena.new ()) 9\n" ++
     "      _ = a1\n" ++
     "  in copy (Arena.get &a2 id1)\n")
    (.trap .invalidHandle)

  runDifferentialCase tc "trap_str_byte_oob"
    "format module O3 exposing (main)\n\nmain : Int\nmain = Byte.toInt (String.byteAt &\"hi\" 2)\n"
    (.trap .indexOutOfBounds)

  -- Deep S1 Batch S1-3: C2-S1-1 (discarding declared borrow fields), C2-S1-2 (nested borrowed
  -- containers & unboxed borrow wrappers), C4-S1-1 (distinct owned vs borrow tuple/array drop/clone),
  -- and C2-S1-6 (multi-level nested record update with heap fields) under -O3 & ASan+UBSan+leak check!
  runDifferentialCase tc "s1_c2_1_discard_borrow_fields_no_uaf"
    ("format module S1C21 exposing (main)\n\n" ++
     "record View 'a = { label : String, text : &'a String }\n\n" ++
     "checkTuple : &String -> Int\n" ++
     "checkTuple r =\n" ++
     "  let (_a, _) = (\"owned\", r)\n" ++
     "  in String.length r\n\n" ++
     "checkRecLet : &String -> Int\n" ++
     "checkRecLet r =\n" ++
     "  let View { label = _, text = _ } = View { label = \"lbl\", text = r }\n" ++
     "  in String.length r\n\n" ++
     "checkRecCase : &String -> Int\n" ++
     "checkRecCase r =\n" ++
     "  case View { label = \"lbl\", text = r }\n" ++
     "    | View { text = _, .. } -> String.length r\n\n" ++
     "main : Int\n" ++
     "main =\n" ++
     "  let s = \"hello!\"\n" ++
     "      n1 = checkTuple &s\n" ++
     "      n2 = checkRecLet &s\n" ++
     "      n3 = checkRecCase &s\n" ++
     "  in n1 + n2 + n3 + String.length &s\n")
    (.ok (.int 24))

  runDifferentialCase tc "s1_c2_2_nested_borrow_and_owned_destructure"
    ("format module S1C22 exposing (main)\n\n" ++
     "record Inner = { tag : Int, label : String }\n" ++
     "record BorrowOuter 'a = { inner : &'a Inner, note : String }\n" ++
     "data BorrowWrap 'a = BW (&'a Inner)\n" ++
     "record OwnedOuter = { inner : Inner, extra : String }\n\n" ++
     "fromBorrowOuter : &Inner -> Int\n" ++
     "fromBorrowOuter r =\n" ++
     "  let BorrowOuter { inner = Inner { tag, .. }, .. } = BorrowOuter { inner = r, note = \"tmp\" }\n" ++
     "  in tag + String.length &r.label\n\n" ++
     "fromBorrowWrap : &Inner -> Int\n" ++
     "fromBorrowWrap r =\n" ++
     "  let BW (Inner { tag, .. }) = BW r\n" ++
     "  in tag + String.length &r.label\n\n" ++
     "fromOwnedOuter : Int\n" ++
     "fromOwnedOuter =\n" ++
     "  let OwnedOuter { inner = Inner { tag, .. }, .. } =\n" ++
     "        OwnedOuter { inner = Inner { tag = 10, label = \"dropme\" }, extra = \"also\" }\n" ++
     "  in tag\n\n" ++
     "main : Int\n" ++
     "main =\n" ++
     "  let inn = Inner { tag = 3, label = \"alive\" }\n" ++
     "      a = fromBorrowOuter &inn\n" ++
     "      b = fromBorrowWrap &inn\n" ++
     "      c = fromOwnedOuter\n" ++
     "  in a + b + c + String.length &inn.label\n")
    (.ok (.int 31))

  runDifferentialCase tc "s1_c4_1_owned_vs_borrow_tuple_array_runtime"
    ("format module S1C41 exposing (main)\n\n" ++
     "useBoth : &String -> Int\n" ++
     "useBoth r =\n" ++
     "  let p1 = (1, \"owned1\")\n" ++
     "      p2 = (2, r)\n" ++
     "      a1 = [\"a\", \"b\"]\n" ++
     "      a2 = [r, r]\n" ++
     "      p1c = copy p1\n" ++
     "      p2c = copy p2\n" ++
     "      a1c = copy a1\n" ++
     "      a2c = copy a2\n" ++
     "      (k1, _) = p1c\n" ++
     "      (k2, _) = p2c\n" ++
     "  in k1 + k2 + Array.length &a1 + Array.length &a2 + Array.length &a1c + Array.length &a2c + String.length r\n\n" ++
     "main : Int\n" ++
     "main =\n" ++
     "  let s = \"still_live\"\n" ++
     "  in useBoth &s + String.length &s\n")
    (.ok (.int 31))

  runDifferentialCase tc "s1_c2_6_nested_record_update_heap_fields"
    ("format module S1C26 exposing (main)\n\n" ++
     "record Leaf = { label : String, count : Int }\n" ++
     "record Mid = { leaf : Leaf, tag : String }\n" ++
     "record Top = { mid : Mid, header : String }\n\n" ++
     "main : Int\n" ++
     "main =\n" ++
     "  let t0 = Top { mid = Mid { leaf = Leaf { label = \"old_leaf\", count = 1 }, tag = \"mid\" }, header = \"hdr\" }\n" ++
     "      t1 = { t0 | mid.leaf.label = \"new_label_here\" }\n" ++
     "      t2 = { t1 | mid.leaf.count = 5 }\n" ++
     "  in String.length &t2.mid.leaf.label + t2.mid.leaf.count + String.length &t2.mid.tag + String.length &t2.header\n")
    (.ok (.int 25))

  -- === Stage 2 differential suite: runtime-tagged Arena, generational SlotMap, compacting GcArena ===
  runDifferentialCase tc "stage2_arena_typed_handles_and_tryget"
    ("format module Stage2Arena exposing (main)\n\n" ++
     "import Std.Arena exposing (ArenaId)\n\nmain : Int\n" ++
     "main =\n" ++
     "  let (a1, id1) = Arena.alloc (Arena.new ()) \"alpha\"\n" ++
     "      (a1, id2) = Arena.alloc a1 \"beta\"\n" ++
     "      (a2, idOther) = Arena.alloc (Arena.new ()) \"gamma\"\n" ++
     "      a1Copy = copy a1\n" ++
     "      eqOk = (id1 == id1) && (id1 != id2) && (id1 != idOther)\n" ++
     "      hit = case Arena.tryGet &a1 id2\n" ++
     "        | Just s -> String.length s\n" ++
     "        | Nothing -> -100\n" ++
     "      copyHit = case Arena.tryGet &a1Copy id1\n" ++
     "        | Just s -> String.length s\n" ++
     "        | Nothing -> -200\n" ++
     "      wrongMiss = case Arena.tryGet &a2 id1\n" ++
     "        | Just _ -> -300\n" ++
     "        | Nothing -> 10\n" ++
     "      idxSum = ArenaId.index id1 + ArenaId.index id2 + ArenaId.index idOther\n" ++
     "  in case eqOk\n" ++
     "    | True -> hit + copyHit + wrongMiss + idxSum\n" ++
     "    | False -> -1\n")
    -- 4 + 5 + 10 + (0 + 1 + 0) = 20
    (.ok (.int 20))

  runDifferentialCase tc "stage2_slotmap_generational_aba_and_strings"
    ("format module Stage2SlotMap exposing (main)\n\n" ++
     "import Std.SlotMap exposing (SlotId)\n\nmain : Int\n" ++
     "main =\n" ++
     "  let (sm, id0) = SlotMap.insert (SlotMap.new ()) \"first\"\n" ++
     "      (sm, id1) = SlotMap.insert sm \"second\"\n" ++
     "      (sm2, idOther) = SlotMap.insert (SlotMap.new ()) \"other\"\n" ++
     "      (sm, rem0) = SlotMap.remove sm id0\n" ++
     "      remLen = case rem0\n" ++
     "        | Just s -> String.length &s\n" ++
     "        | Nothing -> -100\n" ++
     "      -- Reinsert reuses slot 0 with bumped generation (ABA protection + SlotId.compare ordering!)\n" ++
     "      (sm, id0New) = SlotMap.insert sm \"reused_slot\"\n" ++
     "      cmpLt1 = case SlotId.compare &id0 &id0New\n" ++
     "        | LT -> True\n" ++
     "        | _ -> False\n" ++
     "      cmpLt2 = case SlotId.compare &id0New &id1\n" ++
     "        | LT -> True\n" ++
     "        | _ -> False\n" ++
     "      cmpEq = case SlotId.compare &id0 &id0\n" ++
     "        | EQ -> True\n" ++
     "        | _ -> False\n" ++
     "      cmpGt = case SlotId.compare &id1 &id0New\n" ++
     "        | GT -> True\n" ++
     "        | _ -> False\n" ++
     "      cmpOther = case SlotId.compare &id1 &idOther\n" ++
     "        | LT -> True\n" ++
     "        | _ -> False\n" ++
     "      abaIdxOk = (id0 != id0New) && cmpLt1 && cmpLt2 && cmpEq && cmpGt && cmpOther\n" ++
     "      staleGet = case SlotMap.get &sm id0\n" ++
     "        | Just _ -> -200\n" ++
     "        | Nothing -> 10\n" ++
     "      (sm, staleRem) = SlotMap.remove sm id0\n" ++
     "      staleRemScore = case staleRem\n" ++
     "        | Just _ -> -300\n" ++
     "        | Nothing -> 20\n" ++
     "      freshGet = case SlotMap.get &sm id0New\n" ++
     "        | Just s -> String.length s\n" ++
     "        | Nothing -> -400\n" ++
     "      wrongMapMiss = case SlotMap.get &sm2 id1\n" ++
     "        | Just _ -> -500\n" ++
     "        | Nothing -> 30\n" ++
     "      smCopy = copy sm\n" ++
     "      copyHit = case SlotMap.get &smCopy id1\n" ++
     "        | Just s -> String.length s\n" ++
     "        | Nothing -> -600\n" ++
     "      _ = idOther\n" ++
     "  in case abaIdxOk\n" ++
     "    | True -> remLen + staleGet + staleRemScore + freshGet + wrongMapMiss + copyHit + SlotMap.len &sm\n" ++
     "    | False -> -1\n")
    -- 5 + 10 + 20 + 11 + 30 + 6 + 2 = 84
    (.ok (.int 84))

  runDifferentialCase tc "stage2_slotmap_drain_affine_strings_and_order"
    ("format module Stage2SlotMapDrain exposing (main)\n\n" ++
     "import Std.SlotMap\n\nmain : Int\n" ++
     "main =\n" ++
     "  let (sm, id0) = SlotMap.insert (SlotMap.new ()) \"aa\"\n" ++
     "      (sm, id1) = SlotMap.insert sm \"bbbb\"\n" ++
     "      (sm, _id2) = SlotMap.insert sm \"ccc\"\n" ++
     "      (sm, _r1) = SlotMap.remove sm id1\n" ++
     "      -- Leave slot 1 empty, remove slot 0 then reuse slot 0\n" ++
     "      (sm, _r0) = SlotMap.remove sm id0\n" ++
     "      (sm, _id0b) = SlotMap.insert sm \"ddddd\"\n" ++
     "      -- Occupied slots in ascending index order: slot 0 (\"ddddd\", len 5), slot 2 (\"ccc\", len 3)\n" ++
     "      weighted = SlotMap.drain sm 0 (\\acc s -> acc * 10 + String.length &s)\n" ++
     "      emptySm = SlotMap.new ()\n" ++
     "      emptyRes = SlotMap.drain emptySm 7 (\\acc x -> acc + x)\n" ++
     "  in weighted * 10 + emptyRes\n")
    -- weighted = (0*10 + 5)*10 + 3 = 53; 53*10 + 7 = 537
    (.ok (.int 537))

  runDifferentialCase tc "stage2_secondary_map_aba_clear_copy_strings"
    ("format module Stage2SecMap exposing (Entry(..), main)\n\n" ++
     "import Std.SlotMap exposing (SlotId)\nimport Std.SecondaryMap\n\nrecord Entry = { id : SlotId String, rank : Int } deriving (Ord)\n\n" ++
     "main : Int\n" ++
     "main =\n" ++
     "  let (sm, id0) = SlotMap.insert (SlotMap.new ()) \"node0\"\n" ++
     "      (sm, id1) = SlotMap.insert sm \"node1\"\n" ++
     "      (_sm2, idOther) = SlotMap.insert (SlotMap.new ()) \"other\"\n" ++
     "      sec = SecondaryMap.new &sm\n" ++
     "      sec = SecondaryMap.set sec id0 \"alpha\"\n" ++
     "      sec = SecondaryMap.set sec id1 \"beta\"\n" ++
     "      -- Overwriting an occupied slot drops old String cleanly\n" ++
     "      sec = SecondaryMap.set sec id0 \"alpha_v2\"\n" ++
     "      -- Remove id0 from primary SlotMap (forgetting to clean sec!) and reuse slot 0\n" ++
     "      (sm, _old0) = SlotMap.remove sm id0\n" ++
     "      (_sm, id0New) = SlotMap.insert sm \"node0_new\"\n" ++
     "      -- Stale side-table check: new entity in recycled slot 0 must NOT inherit old mark!\n" ++
     "      abaMiss = case SecondaryMap.get &sec id0New\n" ++
     "        | Just _ -> -100\n" ++
     "        | Nothing -> 10\n" ++
     "      wrongMapMiss = case SecondaryMap.get &sec idOther\n" ++
     "        | Just _ -> -200\n" ++
     "        | Nothing -> 20\n" ++
     "      -- Writing id0New supersedes old slot 0 cleanly (drops \"alpha_v2\")\n" ++
     "      sec = SecondaryMap.set sec id0New \"fresh\"\n" ++
     "      oldAfterSupersede = case SecondaryMap.get &sec id0\n" ++
     "        | Just _ -> -300\n" ++
     "        | Nothing -> 30\n" ++
     "      freshHit = case SecondaryMap.get &sec id0New\n" ++
     "        | Just s -> String.length s\n" ++
     "        | Nothing -> -400\n" ++
     "      secCopy = copy sec\n" ++
     "      copyHit = case SecondaryMap.get &secCopy id1\n" ++
     "        | Just s -> String.length s\n" ++
     "        | Nothing -> -500\n" ++
     "      (sec, rem1) = SecondaryMap.remove sec id1\n" ++
     "      rem1Len = case rem1\n" ++
     "        | Just s -> String.length &s\n" ++
     "        | Nothing -> -600\n" ++
     "      lenAfterRem = SecondaryMap.len &sec\n" ++
     "      sec = SecondaryMap.clear sec\n" ++
     "      lenAfterClr = SecondaryMap.len &sec\n" ++
     "      sec = SecondaryMap.set sec id0New \"pass2!\"\n" ++
     "      pass2Hit = case SecondaryMap.get &sec id0New\n" ++
     "        | Just s -> String.length s\n" ++
     "        | Nothing -> -700\n" ++
     "      -- Also test `deriving (Ord)` on records holding `SlotId`\n" ++
     "      eA = Entry { id = id0, rank = 1 }\n" ++
     "      eB = Entry { id = id0New, rank = 1 }\n" ++
     "      ordOk = case Entry.compare &eA &eB\n" ++
     "        | LT -> 1\n" ++
     "        | _ -> -800\n" ++
     "  in abaMiss + wrongMapMiss + oldAfterSupersede + freshHit + copyHit + rem1Len + lenAfterRem + lenAfterClr + pass2Hit + ordOk\n")
    -- 10 + 20 + 30 + 5 + 4 + 4 + 1 + 0 + 6 + 1 = 81
    (.ok (.int 81))

  runDifferentialCase tc "trap_secmap_wrong_map_set"
    ("format module TrapSecWrongMap exposing (main)\n\n" ++
     "import Std.SlotMap\nimport Std.SecondaryMap\n\nmain : Int\n" ++
     "main =\n" ++
     "  let (sm1, _id1) = SlotMap.insert (SlotMap.new ()) 1\n" ++
     "      (_sm2, id2) = SlotMap.insert (SlotMap.new ()) 2\n" ++
     "      sec = SecondaryMap.new &sm1\n" ++
     "      sec = SecondaryMap.set sec id2 \"wrong_map\"\n" ++
     "  in SecondaryMap.len &sec\n")
    (.trap .invalidHandle)

  runDifferentialCase tc "trap_secmap_stale_gen_set"
    ("format module TrapSecStaleGen exposing (main)\n\n" ++
     "import Std.SlotMap\nimport Std.SecondaryMap\n\nmain : Int\n" ++
     "main =\n" ++
     "  let (sm, id0) = SlotMap.insert (SlotMap.new ()) 1\n" ++
     "      sec = SecondaryMap.new &sm\n" ++
     "      (sm, _r) = SlotMap.remove sm id0\n" ++
     "      (_sm, id0New) = SlotMap.insert sm 2\n" ++
     "      sec = SecondaryMap.set sec id0New \"new\"\n" ++
     "      sec = SecondaryMap.set sec id0 \"stale\"\n" ++
     "  in SecondaryMap.len &sec\n")
    (.trap .invalidHandle)

  runDifferentialCase tc "bang_token_threading_pure_and_pipes"
    ("format module BangSugar exposing (main)\n\n" ++
     "import Std.SlotMap\nimport Std.SecondaryMap\n\nswap : Int -> Int -> (Int, Int)\n" ++
     "swap a b = (b, a)\n\n" ++
     "addAndSwap : Int -> Int -> (Int, Int, Int)\n" ++
     "addAndSwap a b = (b, a, a + b)\n\n" ++
     "main : Int\n" ++
     "main =\n" ++
     "  let xs = [1]\n" ++
     "      Array.push !xs 2\n" ++
     "      !xs |> Array.push 3 |> Array.push 4\n" ++
     "      sm = SlotMap.new ()\n" ++
     "      id0 = SlotMap.insert !sm \"hello\"\n" ++
     "      id1 = !sm |> SlotMap.insert \"world!\"\n" ++
     "      sec = SecondaryMap.new &sm\n" ++
     "      SecondaryMap.set !sec id1 100\n" ++
     "      mb0 = SlotMap.remove !sm id0\n" ++
     "      len0 = case mb0\n" ++
     "        | Just s -> String.length &s\n" ++
     "        | Nothing -> -1\n" ++
     "      tag1 = case SecondaryMap.get &sec id1\n" ++
     "        | Just v -> copy v\n" ++
     "        | Nothing -> -1\n" ++
     "      a = 10\n" ++
     "      b = 20\n" ++
     "      swap !a !b\n" ++
     "      s = addAndSwap !a !b\n" ++
     "  in Array.length &xs + SlotMap.len &sm + len0 + tag1 + a + b + s\n")
    -- Array.length=4, SlotMap.len=1, len0=5, tag1=100, a=10, b=20, s=30 => 170
    (.ok (.int 170))

  runDifferentialCase tc "stage2_gcarena_cyclic_graph_and_compaction"
    ("format module Stage2GcArena exposing (main)\n\n" ++
     "import Std.GcArena exposing (GcId)\n\nrecord Node = { label : String, weight : Int, next : Maybe (GcId Node) }\n\n" ++
     "nodeChildren : &Node -> Array (GcId Node)\n" ++
     "nodeChildren n =\n" ++
     "  case n.next\n" ++
     "    | Nothing -> []\n" ++
     "    | Just gid -> [gid]\n\n" ++
     "remapNode : Node -> (GcId Node -> GcId Node) -> Node\n" ++
     "remapNode n remap =\n" ++
     "  let Node { label, weight, next } = n\n" ++
     "      next2 = case next\n" ++
     "        | Nothing -> Nothing\n" ++
     "        | Just gid -> Just (remap gid)\n" ++
     "  in Node { label = label, weight = weight, next = next2 }\n\n" ++
     "main : Int\n" ++
     "main =\n" ++
     "  -- Live cycle A <-> B and unreachable garbage cycle C <-> D (all own heap Strings!)\n" ++
     "  let (gc, idA) = GcArena.alloc (GcArena.new ()) (Node { label = \"nodeA\", weight = 10, next = Nothing })\n" ++
     "      (gc, idB) = GcArena.alloc gc (Node { label = \"nodeB!\", weight = 20, next = Just idA })\n" ++
     "      gc = GcArena.set gc idA (Node { label = \"nodeA_updated\", weight = 15, next = Just idB })\n" ++
     "      (gc, idC) = GcArena.alloc gc (Node { label = \"garbageC\", weight = 999, next = Nothing })\n" ++
     "      (gc, idD) = GcArena.alloc gc (Node { label = \"garbageD\", weight = 888, next = Just idC })\n" ++
     "      gc = GcArena.set gc idC (Node { label = \"garbageC_cycle\", weight = 777, next = Just idD })\n" ++
     "      lenBefore = GcArena.len &gc\n" ++
     "      -- First Cheney BFS compaction: frees unreachable cycle C <-> D with zero leaks!\n" ++
     "      (gc1, roots1) = GcArena.compact gc [idA] nodeChildren remapNode\n" ++
     "      lenAfter1 = GcArena.len &gc1\n" ++
     "      staleOldA = case GcArena.tryGet &gc1 idA\n" ++
     "        | Just _ -> -1000\n" ++
     "        | Nothing -> 100\n" ++
     "      -- Second consecutive compaction on the surviving cycle!\n" ++
     "      (gc2, roots2) = GcArena.compact gc1 roots1 nodeChildren remapNode\n" ++
     "      lenAfter2 = GcArena.len &gc2\n" ++
     "      rA = copy (Array.get &roots2 0)\n" ++
     "      nA = GcArena.get &gc2 rA\n" ++
     "      cycleSum = case nA.next\n" ++
     "        | Nothing -> -500\n" ++
     "        | Just rB ->\n" ++
     "          let nB = GcArena.get &gc2 rB\n" ++
     "              backOk = case nB.next\n" ++
     "                | Just rBack -> rBack == rA\n" ++
     "                | Nothing -> False\n" ++
     "          in case backOk\n" ++
     "            | True -> nA.weight + nB.weight + String.length nA.label + String.length nB.label + GcId.index rA + GcId.index rB\n" ++
     "            | False -> -600\n" ++
     "  in lenBefore * 1000 + lenAfter1 * 100 + lenAfter2 * 10 + staleOldA + cycleSum\n")
    -- lenBefore=4 -> 4000; lenAfter1=2 -> 200; lenAfter2=2 -> 20; staleOldA=100;
    -- cycleSum = 15 + 20 + 13 + 6 + 0 + 1 = 55; total = 4375
    (.ok (.int 4375))

  runDifferentialCase tc "stage2_gcarena_stale_id_traps"
    ("format module Stage2GcTrap1 exposing (main)\n\n" ++
     "import Std.GcArena\n\nmain : Int\n" ++
     "main =\n" ++
     "  let (gc, id0) = GcArena.alloc (GcArena.new ()) 42\n" ++
     "      (gc1, _roots) = GcArena.compact gc [id0] (\\_n -> []) (\\n _r -> n)\n" ++
     "  in copy (GcArena.get &gc1 id0)\n")
    (.trap .invalidHandle)

  runDifferentialCase tc "stage2_gcarena_wrong_arena_set_traps"
    ("format module Stage2GcTrap2 exposing (main)\n\n" ++
     "import Std.GcArena\n\nmain : Int\n" ++
     "main =\n" ++
     "  let (gc1, id1) = GcArena.alloc (GcArena.new ()) 1\n" ++
     "      (gc2, _id2) = GcArena.alloc (GcArena.new ()) 2\n" ++
     "      _ = gc1\n" ++
     "      gc3 = GcArena.set gc2 id1 99\n" ++
     "  in GcArena.len &gc3\n")
    (.trap .invalidHandle)

  -- === Stage 3 (Layers 1 & 2) differential suite: deterministic scoped fork-join `Par.join` & `Par.map` ===
  runDifferentialCase tc "stage3_par_join_and_par_map_borrows"
    ("format module Stage3Par exposing (main)\n\n" ++
     "import Std.Par\n\nbuildRange : Array Int -> Int -> Int -> Array Int\n" ++
     "buildRange acc cur n decreases n =\n" ++
     "  case n <= 0\n" ++
     "    | True -> acc\n" ++
     "    | False -> buildRange (Array.push acc cur) (cur + 1) (n - 1)\n\n" ++
     "sumStrLens : &Array String -> Int -> Int -> Int -> Int\n" ++
     "sumStrLens xs i rem acc decreases rem =\n" ++
     "  case rem <= 0\n" ++
     "    | True -> acc\n" ++
     "    | False -> sumStrLens xs (i + 1) (rem - 1) (acc + String.length (Array.get xs i))\n\n" ++
     "main : Int\n" ++
     "main =\n" ++
     "  let prefix = \"xy:\"\n" ++
     "      prefixRef = &prefix\n" ++
     "      nums = buildRange [] 1 32\n" ++
     "      numsRef = &nums\n" ++
     "      -- Both branches borrow `prefixRef` and `numsRef` concurrently across OS threads!\n" ++
     "      (leftStr, rightLen) = Par.join\n" ++
     "        (\\_u -> String.append (copy prefixRef) (String.fromInt (Array.length numsRef)))\n" ++
     "        (\\_u -> String.length prefixRef + Array.length numsRef)\n" ++
     "      -- Parallel map across 4 pthread workers sharing `prefixRef` and allocating heap Strings!\n" ++
     "      strs = Par.map numsRef (\\n -> String.append (copy prefixRef) (String.fromInt (copy n)))\n" ++
     "      emptyIn = buildRange [] 1 0\n" ++
     "      emptyOut = Par.map &emptyIn (\\n -> copy n + 1)\n" ++
     "      singleIn = [7]\n" ++
     "      singleOut = Par.map &singleIn (\\n -> copy n * 3)\n" ++
     "      -- Check exact deterministic order: strs[0] == \"xy:1\", strs[31] == \"xy:32\"\n" ++
     "      orderOk = (Array.get &strs 0 == &\"xy:1\") && (Array.get &strs 31 == &\"xy:32\")\n" ++
     "  in case orderOk\n" ++
     "    | True ->\n" ++
     "      String.length &leftStr + rightLen + sumStrLens &strs 0 (Array.length &strs) 0\n" ++
     "        + Array.length &emptyOut + copy (Array.get &singleOut 0)\n" ++
     "    | False -> -1\n")
    -- leftStr="xy:32" (len 5), rightLen=35,
    -- strs: 9 items of len 4 ("xy:1".."xy:9") = 36, 23 items of len 5 ("xy:10".."xy:32") = 115 => 151,
    -- emptyOut len = 0, singleOut[0] = 21 => total = 5 + 35 + 151 + 0 + 21 = 212
    (.ok (.int 212))

  -- === Straightforward v1 items + Odin/Zig fixed-width ints, Float/Float32 math, SIMD Vec2/3/4 ===
  runDifferentialCase tc "v1_assert_and_named_int_bounds"
    ("format module BoundsAssert exposing (main)\n\n" ++
     "main : Int\n" ++
     "main =\n" ++
     "  let () = assert True\n" ++
     "      () = assert (Int.minValue < Int.maxValue)\n" ++
     "      () = assert (Int.wrappingAdd Int.maxValue 1 == Int.minValue)\n" ++
     "      () = assert (Int32.toInt Int32.minValue == -2147483648)\n" ++
     "      () = assert (Int32.toInt Int32.maxValue == 2147483647)\n" ++
     "      () = assert (UInt32.toInt UInt32.minValue == 0)\n" ++
     "      () = assert (UInt32.toInt UInt32.maxValue == 4294967295)\n" ++
     "      () = assert (UInt64.wrappingToInt UInt64.minValue == 0)\n" ++
     "      () = assert (UInt64.wrappingToInt UInt64.maxValue == -1)\n" ++
     "      () = assert (Byte.toInt Byte.minValue == 0)\n" ++
     "      () = assert (Byte.toInt Byte.maxValue == 255)\n" ++
     "  in Byte.toInt Byte.maxValue + 1\n")
    (.ok (.int 256))

  runDifferentialCase tc "v1_assert_false_traps"
    ("format module AssertTrap exposing (main)\n\n" ++
     "main : Int\n" ++
     "main =\n" ++
     "  let () = assert (2 + 2 == 5)\n" ++
     "  in 0\n")
    (.trap .assertionFailed)

  runDifferentialCase tc "odin_zig_fixed_width_ints_ops_wrapping_bitwise"
    ("format module FixedInts exposing (main)\n\n" ++
     "record Packet = { a : Int32, b : UInt32, c : UInt64, d : Float32 } deriving (Eq, Ord)\n\n" ++
     "u32 : Int -> UInt32\n" ++
     "u32 n = case UInt32.fromInt n\n" ++
     "  | Just x -> x\n" ++
     "  | Nothing -> UInt32.minValue\n\n" ++
     "i32 : Int -> Int32\n" ++
     "i32 n = case Int32.fromInt n\n" ++
     "  | Just x -> x\n" ++
     "  | Nothing -> Int32.minValue\n\n" ++
     "u64 : Int -> UInt64\n" ++
     "u64 n = case UInt64.fromInt n\n" ++
     "  | Just x -> x\n" ++
     "  | Nothing -> UInt64.minValue\n\n" ++
     "b8 : Int -> Byte\n" ++
     "b8 n = case Byte.fromInt n\n" ++
     "  | Just x -> x\n" ++
     "  | Nothing -> Byte.minValue\n\n" ++
     "isNothing : Maybe a -> Bool\n" ++
     "isNothing m = case m\n" ++
     "  | Nothing -> True\n" ++
     "  | Just _ -> False\n\n" ++
     "unwrapOr : a -> Maybe a -> a\n" ++
     "unwrapOr d m = case m\n" ++
     "  | Just x -> x\n" ++
     "  | Nothing -> d\n\n" ++
     "main : Int\n" ++
     "main =\n" ++
     "  let -- Int32 built-in operators (+ - * / % unary - < <= > >= == !=), quot/rem, wrapping, bitwise\n" ++
     "      x32 = i32 (-7)\n" ++
     "      y32 = i32 3\n" ++
     "      () = assert (Int32.toInt (x32 + y32) == -4)\n" ++
     "      () = assert (Int32.toInt (x32 - y32) == -10)\n" ++
     "      () = assert (Int32.toInt (x32 * y32) == -21)\n" ++
     "      () = assert (Int32.toInt (x32 / y32) == -3)\n" ++
     "      () = assert (Int32.toInt (x32 % y32) == 2)\n" ++
     "      () = assert (Int32.toInt (Int32.quot x32 y32) == -2)\n" ++
     "      () = assert (Int32.toInt (Int32.rem x32 y32) == -1)\n" ++
     "      () = assert (Int32.toInt (-x32) == 7)\n" ++
     "      () = assert (x32 < y32 && x32 <= y32 && y32 > x32 && y32 >= x32)\n" ++
     "      () = assert (Int32.wrappingAdd Int32.maxValue (i32 1) == Int32.minValue)\n" ++
     "      () = assert (Int32.bitAnd (i32 0xF0) (i32 0x3C) == i32 0x30)\n" ++
     "      () = assert (Int32.bitOr (i32 0xA0) (i32 0x05) == i32 0xA5)\n" ++
     "      () = assert (Int32.bitXor (i32 0xFF) (i32 0x0F) == i32 0xF0)\n" ++
     "      () = assert (Int32.bitNot (i32 0) == i32 (-1))\n" ++
     "      () = assert (isNothing (Int32.fromInt 3000000000))\n" ++
     "      -- UInt32 built-in operators, wrapping, bitwise\n" ++
     "      a32 = u32 100\n" ++
     "      b32 = u32 30\n" ++
     "      () = assert (UInt32.toInt (a32 + b32) == 130)\n" ++
     "      () = assert (UInt32.toInt (a32 - b32) == 70)\n" ++
     "      () = assert (UInt32.toInt (a32 * b32) == 3000)\n" ++
     "      () = assert (UInt32.toInt (a32 / b32) == 3)\n" ++
     "      () = assert (UInt32.toInt (a32 % b32) == 10)\n" ++
     "      () = assert (b32 < a32 && UInt32.wrappingSub UInt32.minValue (u32 1) == UInt32.maxValue)\n" ++
     "      () = assert (UInt32.bitNot UInt32.minValue == UInt32.maxValue)\n" ++
     "      () = assert (isNothing (UInt32.fromInt (-1)))\n" ++
     "      -- UInt64 built-in operators, conversions, wrapping, bitwise\n" ++
     "      a64 = u64 1000\n" ++
     "      b64 = u64 300\n" ++
     "      () = assert (unwrapOr (-1) (UInt64.toInt (a64 + b64)) == 1300)\n" ++
     "      () = assert (unwrapOr (-1) (UInt64.toInt (a64 / b64)) == 3)\n" ++
     "      () = assert (unwrapOr (-1) (UInt64.toInt (a64 % b64)) == 100)\n" ++
     "      () = assert (UInt64.wrappingFromInt (-1) == UInt64.maxValue)\n" ++
     "      () = assert (isNothing (UInt64.toInt UInt64.maxValue))\n" ++
     "      () = assert (UInt64.wrappingAdd UInt64.maxValue (u64 1) == UInt64.minValue)\n" ++
     "      () = assert (UInt64.bitNot UInt64.minValue == UInt64.maxValue)\n" ++
     "      () = assert (b64 < UInt64.maxValue)\n" ++
     "      -- Byte built-in operators, wrapping, bitwise\n" ++
     "      () = assert (Byte.toInt (b8 20 * b8 5 / b8 3) == 33)\n" ++
     "      () = assert (Byte.toInt (b8 20 % b8 6) == 2)\n" ++
     "      () = assert (b8 10 < b8 200 && Byte.wrappingAdd (b8 250) (b8 10) == b8 4)\n" ++
     "      () = assert (Byte.bitNot (b8 0) == b8 255)\n" ++
     "      -- Int wrapping & bitwise\n" ++
     "      () = assert (Int.bitAnd 0xFF0F 0x0FFF == 0x0F0F)\n" ++
     "      () = assert (Int.bitXor 0xAA 0x55 == 0xFF)\n" ++
     "      () = assert (Int.bitNot 0 == -1)\n" ++
     "      -- Derived Eq & Ord across Int32/UInt32/UInt64/Float32\n" ++
     "      p1 = Packet { a = i32 1, b = u32 2, c = u64 3, d = Float32.fromInt 4 }\n" ++
     "      p2 = Packet { a = i32 1, b = u32 2, c = u64 3, d = Float32.fromInt 5 }\n" ++
     "      () = assert (p1 != p2 && Packet.compare &p1 &p2 == LT)\n" ++
     "  in 777\n")
    (.ok (.int 777))

  runDifferentialCase tc "odin_zig_int32_overflow_traps"
    ("format module I32Ovf exposing (main)\n\n" ++
     "main : Int32\n" ++
     "main =\n" ++
     "  let one = case Int32.fromInt 1\n" ++
     "        | Just x -> x\n" ++
     "        | Nothing -> Int32.minValue\n" ++
     "  in Int32.maxValue + one\n")
    (.trap .intOverflow)

  runDifferentialCase tc "odin_zig_uint32_underflow_traps"
    ("format module U32Und exposing (main)\n\n" ++
     "main : UInt32\n" ++
     "main =\n" ++
     "  let one = case UInt32.fromInt 1\n" ++
     "        | Just x -> x\n" ++
     "        | Nothing -> UInt32.minValue\n" ++
     "  in UInt32.minValue - one\n")
    (.trap .intOverflow)

  runDifferentialCase tc "odin_zig_float_and_float32_operators_and_math"
    ("format module FloatMath exposing (main)\n\n" ++
     "near64 : Float -> Float -> Float -> Bool\n" ++
     "near64 a b eps = Float.abs (a - b) < eps\n\n" ++
     "near32 : Float32 -> Float32 -> Float32 -> Bool\n" ++
     "near32 a b eps = Float32.abs (a - b) < eps\n\n" ++
     "unwrapOr : Int -> Maybe Int -> Int\n" ++
     "unwrapOr d m = case m\n" ++
     "  | Just n -> n\n" ++
     "  | Nothing -> d\n\n" ++
     "isNothing : Maybe Int -> Bool\n" ++
     "isNothing m = case m\n" ++
     "  | Nothing -> True\n" ++
     "  | Just _ -> False\n\n" ++
     "main : Int\n" ++
     "main =\n" ++
     "  let -- Float built-in operators + unary -\n" ++
     "      x = 1.5 + 2.5 * 3.0 - 4.0 / 2.0\n" ++
     "      () = assert (x == 7.0 && -x == -7.0 && 1.0 < 2.0 && 2.0 <= 2.0 && 3.0 > 2.0 && 3.0 >= 3.0)\n" ++
     "      -- Float.toInt truncation & out-of-range check\n" ++
     "      () = assert (unwrapOr 0 (Float.toInt (-3.7)) == -3)\n" ++
     "      () = assert (unwrapOr 0 (Float.toInt 3.9) == 3)\n" ++
     "      () = assert (isNothing (Float.toInt 1.0e30))\n" ++
     "      -- Float trig & math\n" ++
     "      () = assert (near64 (Float.sin 0.0) 0.0 1.0e-9)\n" ++
     "      () = assert (near64 (Float.cos 0.0) 1.0 1.0e-9)\n" ++
     "      () = assert (near64 (Float.tan 0.0) 0.0 1.0e-9)\n" ++
     "      () = assert (near64 (Float.asin 0.0) 0.0 1.0e-9)\n" ++
     "      () = assert (near64 (Float.acos 1.0) 0.0 1.0e-9)\n" ++
     "      () = assert (near64 (Float.atan2 1.0 1.0) 0.7853981633974483 1.0e-9)\n" ++
     "      () = assert (Float.floor (-2.3) == -3.0 && Float.ceil (-2.3) == -2.0)\n" ++
     "      () = assert (Float.round 2.5 == 3.0 && Float.round (-2.5) == -3.0)\n" ++
     "      () = assert (Float.min 3.0 1.5 == 1.5 && Float.max 3.0 1.5 == 3.0)\n" ++
     "      () = assert (near64 (Float.pow 2.0 10.0) 1024.0 1.0e-9)\n" ++
     "      () = assert (near64 (Float.log (Float.exp 2.5)) 2.5 1.0e-9)\n" ++
     "      -- Float32 built-in operators, conversions, & math\n" ++
     "      f1 = Float.toFloat32 1.5\n" ++
     "      f2 = Float32.fromInt 2\n" ++
     "      f3 = f1 * f2 + Float32.fromInt 1\n" ++
     "      () = assert (f3 == Float32.fromInt 4 && -f3 == Float32.fromInt (-4))\n" ++
     "      () = assert (f1 < f2 && Float32.toFloat f3 == 4.0)\n" ++
     "      () = assert (unwrapOr 0 (Float32.toInt (Float.toFloat32 (-3.7))) == -3)\n" ++
     "      () = assert (near32 (Float32.sqrt (Float32.fromInt 9)) (Float32.fromInt 3) (Float.toFloat32 1.0e-5))\n" ++
     "      () = assert (near32 (Float32.sin (Float32.fromInt 0)) (Float32.fromInt 0) (Float.toFloat32 1.0e-5))\n" ++
     "      () = assert (near32 (Float32.cos (Float32.fromInt 0)) (Float32.fromInt 1) (Float.toFloat32 1.0e-5))\n" ++
     "      () = assert (Float32.round (Float.toFloat32 2.5) == Float32.fromInt 3)\n" ++
     "      () = assert (Float32.min f1 f2 == f1 && Float32.max f1 f2 == f2)\n" ++
     "      () = assert (near32 (Float32.pow (Float32.fromInt 2) (Float32.fromInt 8)) (Float32.fromInt 256) (Float.toFloat32 1.0e-4))\n" ++
     "  in 888\n")
    (.ok (.int 888))

  runDifferentialCase tc "odin_zig_float32_narrow_overflow_traps"
    ("format module F32Ovf exposing (main)\n\n" ++
     "main : Float32\n" ++
     "main = Float.toFloat32 1.0e300\n")
    (.trap .nonFiniteFloat)

  runDifferentialCase tc "odin_zig_float_log_neg_traps"
    ("format module FLogTrap exposing (main)\n\n" ++
     "main : Float\n" ++
     "main = Float.log (-1.0)\n")
    (.trap .nonFiniteFloat)

  runDifferentialCase tc "odin_zig_simd_vec2_vec3_vec4_ops"
    ("format module SimdVecs exposing (main)\n\n" ++
     "f32 : Float -> Float32\n" ++
     "f32 x = Float.toFloat32 x\n\n" ++
     "sumBorrowed3 : &Vec3 -> Float32\n" ++
     "sumBorrowed3 v = v.x + v.y + v.z\n\n" ++
     "main : Int\n" ++
     "main =\n" ++
     "  let -- Vec2 arithmetic, scale, dot, length, field access\n" ++
     "      v2a = Vec2.new (f32 3.0) (f32 4.0)\n" ++
     "      v2b = Vec2.new (f32 1.0) (f32 2.0)\n" ++
     "      v2sum = v2a + v2b\n" ++
     "      () = assert (v2sum.x == f32 4.0 && v2sum.y == f32 6.0)\n" ++
     "      () = assert (Vec2.length v2a == f32 5.0)\n" ++
     "      () = assert (Vec2.dot v2a v2b == f32 11.0)\n" ++
     "      () = assert (Vec2.scale v2b (f32 3.0) == Vec2.new (f32 3.0) (f32 6.0))\n" ++
     "      () = assert (-v2b == Vec2.new (f32 (-1.0)) (f32 (-2.0)))\n" ++
     "      -- Vec3 game physics step, cross product, borrowed field access\n" ++
     "      pos = Vec3.new (f32 1.0) (f32 2.0) (f32 3.0)\n" ++
     "      vel = Vec3.new (f32 2.0) (f32 (-1.0)) (f32 4.0)\n" ++
     "      nextPos = pos + Vec3.scale vel (f32 0.5)\n" ++
     "      () = assert (nextPos == Vec3.new (f32 2.0) (f32 1.5) (f32 5.0))\n" ++
     "      () = assert (nextPos != pos)\n" ++
     "      () = assert (sumBorrowed3 &nextPos == f32 8.5)\n" ++
     "      ex = Vec3.new (f32 1.0) (f32 0.0) (f32 0.0)\n" ++
     "      ey = Vec3.new (f32 0.0) (f32 1.0) (f32 0.0)\n" ++
     "      ez = Vec3.cross ex ey\n" ++
     "      () = assert (ez == Vec3.new (f32 0.0) (f32 0.0) (f32 1.0))\n" ++
     "      -- Vec4 element-wise mul/div/sub & dot\n" ++
     "      v4a = Vec4.new (f32 2.0) (f32 4.0) (f32 6.0) (f32 8.0)\n" ++
     "      v4b = Vec4.new (f32 2.0) (f32 2.0) (f32 2.0) (f32 2.0)\n" ++
     "      v4q = v4a / v4b\n" ++
     "      v4p = v4q * v4b - v4a\n" ++
     "      () = assert (v4p.x == f32 0.0 && v4p.y == f32 0.0 && v4p.z == f32 0.0 && v4p.w == f32 0.0)\n" ++
     "      () = assert (Vec4.dot v4q v4b == f32 20.0)\n" ++
     "  in 999\n")
    (.ok (.int 999))

  runDifferentialCase tc "odin_zig_vec3_div_zero_traps"
    ("format module VecDivZero exposing (main)\n\n" ++
     "main : Int\n" ++
     "main =\n" ++
     "  let a = Vec3.new (Float32.fromInt 1) (Float32.fromInt 2) (Float32.fromInt 3)\n" ++
     "      z = Vec3.new (Float32.fromInt 0) (Float32.fromInt 1) (Float32.fromInt 1)\n" ++
     "      _v = a / z\n" ++
     "  in 0\n")
    (.trap .nonFiniteFloat)

  -- === Stage 4: Typed numeric literal suffixes, fixed-width patterns, bit shifts/rotates/bit counts ===
  runDifferentialCase tc "stage4_typed_numeric_literals_and_patterns"
    ("format module Stage4Lits exposing (classifyByte, classifyI32, main)\n\n" ++
     "classifyByte : Byte -> Int\n" ++
     "classifyByte b =\n" ++
     "  case b\n" ++
     "    | 0u8 -> 10\n" ++
     "    | 0xFFu8 -> 20\n" ++
     "    | _ -> 30\n\n" ++
     "classifyI32 : Int32 -> Int\n" ++
     "classifyI32 x =\n" ++
     "  case x\n" ++
     "    | -2147483648i32 -> 100\n" ++
     "    | 42i32 -> 200\n" ++
     "    | _ -> 300\n\n" ++
     "main : Int\n" ++
     "main =\n" ++
     "  let a = -2147483648i32\n" ++
     "      b = 2147483647i32\n" ++
     "      c = 0xFFFF_FFFFu32\n" ++
     "      d = 0xFFFFFFFFFFFFFFFFu64\n" ++
     "      e = 0xFFu8\n" ++
     "      f = 1.5f32\n" ++
     "      g = -2.5f32\n" ++
     "      h = 42f32\n" ++
     "      () = assert (a == Int32.minValue && b == Int32.maxValue)\n" ++
     "      () = assert (c == UInt32.maxValue && d == UInt64.maxValue && e == Byte.maxValue)\n" ++
     "      () = assert (f + g == -1.0f32 && h - 0.5f32 == 41.5f32)\n" ++
     "      v = Vec3.new 1.5f32 2.0f32 (-3.5f32)\n" ++
     "      () = assert (Vec3.dot v (Vec3.new 2.0f32 3.0f32 2.0f32) == 2.0f32)\n" ++
     "  in classifyByte 0u8 + classifyByte 255u8 + classifyByte 7u8 +\n" ++
     "     classifyI32 (-2147483648i32) + classifyI32 42i32 + classifyI32 0i32\n")
    (.ok (.int 660))

  runDifferentialCase tc "stage4_bit_shifts_rotates_and_counts_all_widths"
    ("format module Stage4Bits exposing (main)\n\n" ++
     "main : Int\n" ++
     "main =\n" ++
     "  -- Int (64-bit signed)\n" ++
     "  let () = assert (Int.shl 1 63 == Int.minValue)\n" ++
     "      () = assert (Int.shl 42 0 == 42)\n" ++
     "      () = assert (Int.lshr (-1) 1 == Int.maxValue)\n" ++
     "      () = assert (Int.ashr (-8) 2 == -2)\n" ++
     "      () = assert (Int.ashr Int.minValue 63 == -1)\n" ++
     "      () = assert (Int.ashr 128 3 == 16)\n" ++
     "      () = assert (Int.rotl Int.minValue 1 == 1)\n" ++
     "      () = assert (Int.rotr 1 1 == Int.minValue)\n" ++
     "      () = assert (Int.rotl 12345 0 == 12345 && Int.rotr 12345 0 == 12345)\n" ++
     "      () = assert (Int.countOnes (-1) == 64 && Int.countOnes 0 == 0 && Int.countOnes 0xA5 == 4)\n" ++
     "      () = assert (Int.leadingZeros 0 == 64 && Int.leadingZeros Int.minValue == 0 && Int.leadingZeros 1 == 63)\n" ++
     "      () = assert (Int.trailingZeros 0 == 64 && Int.trailingZeros 8 == 3 && Int.trailingZeros Int.minValue == 63)\n" ++
     "      -- Int32 (32-bit signed)\n" ++
     "      () = assert (Int32.shl 1i32 31 == Int32.minValue)\n" ++
     "      () = assert (Int32.lshr (-1i32) 1 == Int32.maxValue)\n" ++
     "      () = assert (Int32.ashr (-128i32) 3 == -16i32)\n" ++
     "      () = assert (Int32.ashr Int32.minValue 31 == -1i32)\n" ++
     "      () = assert (Int32.rotl Int32.minValue 1 == 1i32 && Int32.rotr 1i32 1 == Int32.minValue)\n" ++
     "      () = assert (Int32.countOnes (-1i32) == 32 && Int32.leadingZeros 0i32 == 32 && Int32.trailingZeros 0i32 == 32)\n" ++
     "      -- UInt32 (32-bit unsigned)\n" ++
     "      () = assert (UInt32.shl 1u32 31 == 0x80000000u32)\n" ++
     "      () = assert (UInt32.lshr 0x80000000u32 31 == 1u32)\n" ++
     "      () = assert (UInt32.rotl 0x80000001u32 1 == 3u32 && UInt32.rotr 3u32 1 == 0x80000001u32)\n" ++
     "      () = assert (UInt32.countOnes 0xFFFF_FFFFu32 == 32 && UInt32.leadingZeros 0u32 == 32 && UInt32.trailingZeros 16u32 == 4)\n" ++
     "      -- UInt64 (64-bit unsigned)\n" ++
     "      () = assert (UInt64.shl 1u64 63 == 0x8000000000000000u64)\n" ++
     "      () = assert (UInt64.lshr 0x8000000000000000u64 63 == 1u64)\n" ++
     "      () = assert (UInt64.rotl 0x8000000000000001u64 1 == 3u64 && UInt64.rotr 3u64 1 == 0x8000000000000001u64)\n" ++
     "      () = assert (UInt64.countOnes UInt64.maxValue == 64 && UInt64.leadingZeros 0u64 == 64 && UInt64.trailingZeros 0u64 == 64)\n" ++
     "      -- Byte (8-bit unsigned)\n" ++
     "      () = assert (Byte.shl 1u8 7 == 0x80u8 && Byte.lshr 0x80u8 7 == 1u8)\n" ++
     "      () = assert (Byte.rotl 0x81u8 1 == 3u8 && Byte.rotr 1u8 1 == 0x80u8 && Byte.rotl 0x81u8 0 == 0x81u8)\n" ++
     "      () = assert (Byte.countOnes 0xA5u8 == 4 && Byte.leadingZeros 0u8 == 8 && Byte.leadingZeros 1u8 == 7)\n" ++
     "      () = assert (Byte.trailingZeros 0u8 == 8 && Byte.trailingZeros 0x80u8 == 7)\n" ++
     "  in 777\n")
    (.ok (.int 777))

  runDifferentialCase tc "stage4_trap_int_shl_64"
    "format module T1 exposing (main)\n\nmain : Int\nmain = Int.shl 1 64\n"
    (.trap .invalidShift)
  runDifferentialCase tc "stage4_trap_int_shl_neg"
    "format module T2 exposing (main)\n\nmain : Int\nmain = Int.shl 1 (-1)\n"
    (.trap .invalidShift)
  runDifferentialCase tc "stage4_trap_i32_ashr_32"
    "format module T3 exposing (main)\n\nmain : Int\nmain = Int32.toInt (Int32.ashr 1i32 32)\n"
    (.trap .invalidShift)
  runDifferentialCase tc "stage4_trap_u32_rotl_32"
    "format module T4 exposing (main)\n\nmain : Int\nmain = UInt32.toInt (UInt32.rotl 1u32 32)\n"
    (.trap .invalidShift)
  runDifferentialCase tc "stage4_trap_u64_rotr_neg"
    "format module T5 exposing (main)\n\nmain : Int\nmain = UInt64.wrappingToInt (UInt64.rotr 1u64 (-1))\n"
    (.trap .invalidShift)
  runDifferentialCase tc "stage4_trap_byte_lshr_8"
    "format module T6 exposing (main)\n\nmain : Int\nmain = Byte.toInt (Byte.lshr 1u8 8)\n"
    (.trap .invalidShift)

  -- === Stage 5: Unboxed-by-default layout, explicit `Box a`, & bit-packed handles + FIFO + `CompactSlotMap` ===
  runDifferentialCase tc "stage5_unboxed_aggregates_and_arrays"
    ("format module Stage5Unboxed exposing (main)\n\n" ++
     "record Vertex = { pos : Vec3, uv : Vec2, color : UInt32 } deriving (Eq)\n" ++
     "record Mesh = { name : String, verts : Array Vertex }\n" ++
     "data Shape = Empty | Circle Float32 | Rect Float32 Float32 | Named String Vec2 deriving (Eq)\n\n" ++
     "unwrapInt : Maybe Int -> Int\n" ++
     "unwrapInt m = case m\n" ++
     "  | Just n -> n\n" ++
     "  | Nothing -> -1000\n\n" ++
     "shapeScore : &Shape -> Int\n" ++
     "shapeScore s =\n" ++
     "  case s\n" ++
     "    | Empty -> 0\n" ++
     "    | Circle r -> unwrapInt (Float32.toInt r)\n" ++
     "    | Rect w h -> unwrapInt (Float32.toInt (w * h))\n" ++
     "    | Named label p -> String.length label + unwrapInt (Float32.toInt p.x)\n\n" ++
     "main : Int\n" ++
     "main =\n" ++
     "  let v0 = Vertex { pos = Vec3.new 1.0f32 2.0f32 3.0f32, uv = Vec2.new 0.5f32 0.25f32, color = 0xAAu32 }\n" ++
     "      v1 = { copy v0 | color = 0xBBu32 }\n" ++
     "      mesh = Mesh { name = \"quad\", verts = [v0, v1] }\n" ++
     "      mesh2 = copy mesh\n" ++
     "      okVert = copy (Array.get &mesh.verts 0) != copy (Array.get &mesh2.verts 1)\n" ++
     "      shapes = [Empty, Circle 5.0f32, Rect 3.0f32 4.0f32, Named \"hi\" (Vec2.new 10.0f32 1.0f32)]\n" ++
     "      shapes2 = copy shapes\n" ++
     "      okShapes = shapes == shapes2\n" ++
     "      opts = [Nothing, Just \"alpha\", Just \"beta\"]\n" ++
     "      opts2 = Array.set opts 1 (Just \"gamma\")\n" ++
     "      oLen = case Array.get &opts2 1\n" ++
     "        | Nothing -> 0\n" ++
     "        | Just s -> String.length s\n" ++
     "      score = shapeScore (Array.get &shapes 1) + shapeScore (Array.get &shapes 2) +\n" ++
     "              shapeScore (Array.get &shapes 3) + oLen + String.length &mesh2.name\n" ++
     "  in case okVert && okShapes\n" ++
     "    | True -> score\n" ++
     "    | False -> -1\n")
    (.ok (.int (5 + 12 + 12 + 5 + 4)))

  runDifferentialCase tc "stage5_box_recursive_eq_ord_borrow_and_linear"
    ("core module Stage5Box exposing (main)\n\n" ++
     "data Tree = Leaf Int | Node (Box Tree) (Box Tree) deriving (Eq, Ord)\n" ++
     "linear data Tok = Tok Int\n\n" ++
     "sumRef : &Tree -> Int\n" ++
     "sumRef t =\n" ++
     "  case t\n" ++
     "    | Leaf n -> n\n" ++
     "    | Node l r -> sumRef (Box.get l) + sumRef (Box.get r)\n\n" ++
     "sumOwned : Tree -> Int\n" ++
     "sumOwned t =\n" ++
     "  case t\n" ++
     "    | Leaf n -> n\n" ++
     "    | Node l r -> sumOwned (Box.unbox l) + sumOwned (Box.unbox r)\n\n" ++
     "main : Int\n" ++
     "main =\n" ++
     "  let t1 = Node (Box.new (Leaf 10)) (Box.new (Node (Box.new (Leaf 20)) (Box.new (Leaf 30))))\n" ++
     "      t2 = copy t1\n" ++
     "      t3 = Node (Box.new (Leaf 10)) (Box.new (Node (Box.new (Leaf 20)) (Box.new (Leaf 31))))\n" ++
     "      okEq = (t1 == t2) && (t1 != t3)\n" ++
     "      okCmp = (Tree.compare &t1 &t2 == EQ) && (Tree.compare &t1 &t3 == LT)\n" ++
     "      r1 = sumRef &t1\n" ++
     "      r2 = sumOwned t1\n" ++
     "      bTok = Box.new (Tok 7)\n" ++
     "      Tok tk = Box.unbox bTok\n" ++
     "  in case okEq && okCmp\n" ++
     "    | True -> r1 + r2 + tk\n" ++
     "    | False -> -1\n")
    (.ok (.int (60 + 60 + 7)))

  runDifferentialCase tc "stage5_packed_handles_fifo_and_compact_slotmap"
    ("format module Stage5Handles exposing (main)\n\n" ++
     "import Std.SlotMap exposing (SlotId)\nimport Std.CompactSlotMap exposing (CompactSlotId)\n\nlinear data LinRes = LinRes Int\n\n" ++
     "isNoneStr : Maybe (&String) -> Bool\n" ++
     "isNoneStr m = case m\n" ++
     "  | Nothing -> True\n" ++
     "  | Just _ -> False\n\n" ++
     "main : Int\n" ++
     "main =\n" ++
     "  -- 1. FIFO freelist verification on SlotMap (remove id0 then id1; next insert MUST reuse id0 before id1!)\n" ++
     "  let sm = SlotMap.new ()\n" ++
     "      id0 = SlotMap.insert !sm \"zero\"\n" ++
     "      id1 = SlotMap.insert !sm \"one\"\n" ++
     "      r0 = SlotMap.remove !sm id0\n" ++
     "      r1 = SlotMap.remove !sm id1\n" ++
     "      ok1 = (r0 == Just \"zero\") && (r1 == Just \"one\")\n" ++
     "      id2 = SlotMap.insert !sm \"reused0\"\n" ++
     "      id3 = SlotMap.insert !sm \"reused1\"\n" ++
     "      -- Because FIFO reused slot 0 before slot 1, id2 has idx=0 < id3 idx=1 => id2 < id3!\n" ++
     "      ok2 = (SlotId.compare &id2 &id3 == LT) && isNoneStr (SlotMap.get &sm id0) && isNoneStr (SlotMap.get &sm id1)\n" ++
     "      -- 2. Opt-in 8-byte CompactSlotMap & CompactSlotId (with String drop, FIFO, compare, Eq, clone)\n" ++
     "      csm = CompactSlotMap.new ()\n" ++
     "      cid0 = CompactSlotMap.insert !csm \"a\"\n" ++
     "      cid1 = CompactSlotMap.insert !csm \"bb\"\n" ++
     "      ok3 = (CompactSlotMap.len &csm == 2) && (cid0 != cid1) && (CompactSlotId.compare &cid0 &cid1 == LT)\n" ++
     "      cr0 = CompactSlotMap.remove !csm cid0\n" ++
     "      cr1 = CompactSlotMap.remove !csm cid1\n" ++
     "      ok4 = (cr0 == Just \"a\") && (cr1 == Just \"bb\") && (CompactSlotMap.len &csm == 0)\n" ++
     "      cid2 = CompactSlotMap.insert !csm \"ccc\"\n" ++
     "      cid3 = CompactSlotMap.insert !csm \"dddd\"\n" ++
     "      ok5 = (CompactSlotId.compare &cid2 &cid3 == LT) && isNoneStr (CompactSlotMap.get &csm cid0)\n" ++
     "      csmCopy = copy csm\n" ++
     "      gotCopy = case CompactSlotMap.get &csmCopy cid3\n" ++
     "        | Just s -> String.length s\n" ++
     "        | Nothing -> -100\n" ++
     "      -- 3. Linear CompactSlotMap drain\n" ++
     "      lsm = CompactSlotMap.new ()\n" ++
     "      _lid1 = CompactSlotMap.insert !lsm (LinRes 10)\n" ++
     "      _lid2 = CompactSlotMap.insert !lsm (LinRes 25)\n" ++
     "      drained = CompactSlotMap.drain lsm 0 (\\acc (LinRes n) -> acc + n)\n" ++
     "  in case ok1 && ok2 && ok3 && ok4 && ok5\n" ++
     "    | True -> gotCopy + drained + CompactSlotMap.len &csm + SlotMap.len &sm\n" ++
     "    | False -> -1\n")
    (.ok (.int (4 + 35 + 2 + 2)))

  -- Stage 6 differential tests: Slice 'a a, StrSlice 'a, Array.replicate, UTF-8 boundaries,
  -- trim/split/compare, HRTB `forall 'a.`, uniform elision, and `sortBy`-style callbacks!
  runDifferentialCase tc "stage6_slices_and_strslice_ops"
    ("core module Stage6Slices exposing (main)\n\n" ++
     "record Tagged 'a = { tag : Int, text : StrSlice 'a } deriving (Eq, Ord)\n\n" ++
     "isNothing : Maybe a -> Bool\n" ++
     "isNothing m = case m\n" ++
     "  | Nothing -> True\n" ++
     "  | Just _ -> False\n\n" ++
     "main : Int\n" ++
     "main =\n" ++
     "  let arr = [10, 20, 30, 40, 50]\n" ++
     "      full = Array.asSlice &arr\n" ++
     "      mid = Array.slice &arr 1 4\n" ++
     "      sub = Slice.sub mid 1 3\n" ++
     "      sub2 = case Slice.trySub mid 1 3\n" ++
     "        | Just s -> s\n" ++
     "        | Nothing -> full\n" ++
     "      okSliceEq = (sub == sub2) && (sub != full) && (Slice.len full == 5) && (Slice.len sub == 2)\n" ++
     "      okTry = isNothing (Array.trySlice &arr 3 2) && isNothing (Array.trySlice &arr 0 6)\n" ++
     "           && isNothing (Slice.tryGet sub 2) && isNothing (Slice.trySub sub (-1) 1)\n" ++
     "      got = case Slice.tryGet sub 1\n" ++
     "        | Just x -> copy x\n" ++
     "        | Nothing -> -1\n" ++
     "      mat = Slice.toArray sub\n" ++
     "      rep = Array.replicate 4 \"xy\"\n" ++
     "      okArr = (mat == [30, 40]) && (Array.length &rep == 4) && (Array.get &rep 3 == &\"xy\")\n" ++
     "      -- UTF-8 StrSlice operations (α=2B, β=2B, γ=2B => 6 bytes total)\n" ++
     "      greek = \"αβγ\"\n" ++
     "      gAll = String.asSlice &greek\n" ++
     "      gAlpha = String.slice &greek 0 2\n" ++
     "      gBetaGamma = StrSlice.sub gAll 2 6\n" ++
     "      okUtf8 = (StrSlice.len gAll == 6) && (StrSlice.toString gAlpha == \"α\")\n" ++
     "            && (StrSlice.toString gBetaGamma == \"βγ\")\n" ++
     "            && isNothing (String.trySlice &greek 0 1)\n" ++
     "            && isNothing (StrSlice.trySub gBetaGamma 1 4)\n" ++
     "            && (Byte.toInt (StrSlice.byteAt gAlpha 0) == 0xCE)\n" ++
     "      -- trim & split (ASCII + Unicode delimiter + empty + trailing)\n" ++
     "      padded = \"  \\t hello,world, \\r\\n \"\n" ++
     "      trimmed = StrSlice.trim (String.asSlice &padded)\n" ++
     "      parts = StrSlice.split trimmed ','\n" ++
     "      emp = \"\"\n" ++
     "      empParts = StrSlice.split (String.asSlice &emp) ','\n" ++
     "      uni = \"foo—bar—\"\n" ++
     "      uniParts = StrSlice.split (String.asSlice &uni) '—'\n" ++
     "      okSplit = (Array.length &parts == 3) && (StrSlice.toString (copy (Array.get &parts 0)) == \"hello\")\n" ++
     "             && (StrSlice.toString (copy (Array.get &parts 1)) == \"world\")\n" ++
     "             && (StrSlice.len (copy (Array.get &parts 2)) == 0)\n" ++
     "             && (Array.length &empParts == 1) && (StrSlice.len (copy (Array.get &empParts 0)) == 0)\n" ++
     "             && (Array.length &uniParts == 3) && (StrSlice.toString (copy (Array.get &uniParts 1)) == \"bar\")\n" ++
     "      -- StrSlice Eq, Ord, and derived record with StrSlice 'a\n" ++
     "      a = \"apple\"\n" ++
     "      b = \"apricot\"\n" ++
     "      sa = String.asSlice &a\n" ++
     "      sb = String.asSlice &b\n" ++
     "      ta = Tagged { tag = 1, text = sa }\n" ++
     "      tb = Tagged { tag = 1, text = sb }\n" ++
     "      okOrd = (sa == String.slice &a 0 5) && (sa != sb)\n" ++
     "           && (StrSlice.compare &sa &sb == LT) && (StrSlice.compare &sb &sa == GT)\n" ++
     "           && (StrSlice.compare &sa &sa == EQ) && (Tagged.compare &ta &tb == LT)\n" ++
     "  in case okSliceEq && okTry && okArr && okUtf8 && okSplit && okOrd\n" ++
     "    | True -> copy (Slice.get mid 0) + got + StrSlice.len trimmed\n" ++
     "    | False -> -1\n")
    (.ok (.int (20 + 40 + 12)))

  runDifferentialCase tc "stage6_hrtb_forall_and_elision"
    ("core module Stage6Hrtb exposing (main)\n\n" ++
     "-- Explicit `forall 'a.` higher-ranked callback called on local String AND two distinct outer lifetimes\n" ++
     "measureBoth : &'b String -> &'c String -> (forall 'a. &'a String -> Int) -> Int\n" ++
     "measureBoth s1 s2 f =\n" ++
     "  let loc = \"local!\"\n" ++
     "  in f s1 + f s2 + f &loc\n\n" ++
     "-- Elided callback parameter `(&String -> Int)` automatically becomes higher-ranked\n" ++
     "withLocal : (&String -> Int) -> Int\n" ++
     "withLocal f =\n" ++
     "  let s = \"hello-hrtb\"\n" ++
     "  in f &s\n\n" ++
     "-- Elided slice transform `(StrSlice -> StrSlice)` called on local string\n" ++
     "transformLocal : (StrSlice -> StrSlice) -> Int\n" ++
     "transformLocal f =\n" ++
     "  let raw = \"  abc  \"\n" ++
     "      out = f (String.asSlice &raw)\n" ++
     "  in StrSlice.len out\n\n" ++
     "-- `Array.sortBy`-style comparator `(&a -> &a -> Ordering)` invoked on local references\n" ++
     "countPairsGo : &Array a -> (&a -> &a -> Ordering) -> Int -> Int -> Int -> Int\n" ++
     "countPairsGo xs cmp i rem acc decreases rem =\n" ++
     "  case rem <= 0\n" ++
     "    | True -> acc\n" ++
     "    | False ->\n" ++
     "      let a = Array.get xs i\n" ++
     "          b = Array.get xs (i + 1)\n" ++
     "          inc = case cmp a b\n" ++
     "            | LT -> 1\n" ++
     "            | _ -> 0\n" ++
     "      in countPairsGo xs cmp (i + 1) (rem - 1) (acc + inc)\n\n" ++
     "countOrderedPairs : &Array a -> (&a -> &a -> Ordering) -> Int\n" ++
     "countOrderedPairs xs cmp =\n" ++
     "  let n = Array.length xs\n" ++
     "  in countPairsGo xs cmp 0 (n - 1) 0\n\n" ++
     "main : Int\n" ++
     "main =\n" ++
     "  let a = \"ab\"\n" ++
     "      b = \"cde\"\n" ++
     "      r1 = measureBoth &a &b (\\s -> String.length s)\n" ++
     "      r2 = withLocal (\\s -> String.length s)\n" ++
     "      r3 = transformLocal (\\sv -> StrSlice.trim sv)\n" ++
     "      words = [\"alpha\", \"gamma\", \"beta\", \"zeta\"]\n" ++
     "      r4 = countOrderedPairs &words (\\x y -> String.compare x y)\n" ++
     "  in r1 * 100 + r2 * 10 + r3 + r4\n")
    (.ok (.int ((2 + 3 + 6) * 100 + 10 * 10 + 3 + 2)))

  -- Stage 6 trap differential tests
  runDifferentialCase tc "stage6_trap_slice_get_oob"
    ("format module TrapSliceOob exposing (main)\n\n" ++
     "main : Int\n" ++
     "main =\n" ++
     "  let a = [1, 2, 3]\n" ++
     "      sl = Array.slice &a 1 2\n" ++
     "  in copy (Slice.get sl 1)\n")
    (.trap .indexOutOfBounds)

  runDifferentialCase tc "stage6_trap_array_slice_inverted"
    ("format module TrapSliceInv exposing (main)\n\n" ++
     "main : Int\n" ++
     "main =\n" ++
     "  let a = [1, 2, 3]\n" ++
     "      sl = Array.slice &a 2 1\n" ++
     "  in Slice.len sl\n")
    (.trap .indexOutOfBounds)

  runDifferentialCase tc "stage6_trap_string_slice_mid_utf8"
    ("format module TrapUtf8Slice exposing (main)\n\n" ++
     "main : Int\n" ++
     "main =\n" ++
     "  let s = \"αβ\"\n" ++
     "      sv = String.slice &s 0 1\n" ++
     "  in StrSlice.len sv\n")
    (.trap .indexOutOfBounds)

  -- === Stage 7 differential tests: Ord/Hash constraints, unified &T -> &T -> Ordering, deriving (Hash, Debug), Array.pop/replace, stdlib ===
  runDifferentialCase tc "stage7_ord_hash_debug_and_array_pop_replace"
    ("core module Stage7Core exposing (main)\n\n" ++
     "import Std.Arena exposing (ArenaId)\nimport Std.GcArena exposing (GcId)\n\nrecord Entry a = { key : String, val : a } deriving (Eq, Ord, Hash, Debug)\n\n" ++
     "data Tree a = Leaf | Node a (Box (Tree a)) (Box (Tree a)) deriving (Eq, Ord, Hash, Debug)\n\n" ++
     "data Token = Token Int String\n\n" ++
     "isSortedPair : Ord a => &a -> &a -> Bool\n" ++
     "isSortedPair x y = Ord.compare x y != GT\n\n" ++
     "-- Unannotated generic functions automatically infer `Ord` and `Hash` constraints!\n" ++
     "inferredLess x y = Ord.compare x y == LT\n" ++
     "inferredHash x = Hash.hash x\n\n" ++
     "sameHashAndEq : (Hash a, Eq a) => &a -> &a -> Bool\n" ++
     "sameHashAndEq x y = (x == y) && (Hash.hash x == Hash.hash y)\n\n" ++
     "main : Int\n" ++
     "main =\n" ++
     "  let e1 = Entry { key = \"alpha\", val = 10 }\n" ++
     "      e2 = Entry { key = \"beta\", val = 5 }\n" ++
     "      e1b = copy e1\n" ++
     "      t1 = Node 2 (Box.new (Node 1 (Box.new Leaf) (Box.new Leaf))) (Box.new Leaf)\n" ++
     "      t2 = Node 2 (Box.new (Node 3 (Box.new Leaf) (Box.new Leaf))) (Box.new Leaf)\n" ++
     "      -- Unified `&T -> &T -> Ordering` across primitives, handles, slices, and derived generics\n" ++
     "      (ar, aid0) = Arena.alloc (Arena.new ()) \"a\"\n" ++
     "      (_ar, aid1) = Arena.alloc ar \"b\"\n" ++
     "      (gc, gid0) = GcArena.alloc (GcArena.new ()) 1\n" ++
     "      (_gc, gid1) = GcArena.alloc gc 2\n" ++
     "      s1 = \"hello\"\n" ++
     "      s1Slice = String.asSlice &s1\n" ++
     "      arr1 = [1, 2, 3]\n" ++
     "      arrSlice = Array.asSlice &arr1\n" ++
     "      nz = -0.0\n" ++
     "      pz = 0.0\n" ++
     "      okOrd = isSortedPair &e1 &e2 && inferredLess &t1 &t2\n" ++
     "           && (Int.compare &3 &7 == LT) && (ArenaId.compare &aid0 &aid1 == LT)\n" ++
     "           && (GcId.compare &gid0 &gid1 == LT) && (Ord.compare &arr1 &[1, 2, 4] == LT)\n" ++
     "      okHash = sameHashAndEq &e1 &e1b && (inferredHash &t1 == Hash.hash &t1)\n" ++
     "            && (Hash.hash &nz == Hash.hash &pz)\n" ++
     "            && (Hash.hash &s1 == Hash.hash &s1Slice)\n" ++
     "            && (Hash.hash &arr1 == Hash.hash &arrSlice)\n" ++
     "            && (Hash.hash &e1 != Hash.hash &e2)\n" ++
     "      dbgEntry = Entry.debug &e1\n" ++
     "      dbgTree = Tree.debug &t1\n" ++
     "      esc = Entry { key = \"a\\nb\", val = 0 }\n" ++
     "      dbgEsc = Entry.debug &esc\n" ++
     "      okDbg = (dbgEntry == \"Entry { key = \\\"alpha\\\", val = 10 }\")\n" ++
     "           && (dbgTree == \"Node(2, Box(Node(1, Box(Leaf), Box(Leaf))), Box(Leaf))\")\n" ++
     "           && (dbgEsc == \"Entry { key = \\\"a\\\\nb\\\", val = 0 }\")\n" ++
     "      -- Zero-clone Array.pop and Array.replace on affine & linear elements\n" ++
     "      xs = [\"one\", \"two\", \"three\"]\n" ++
     "      (xs, oldMid) = Array.replace xs 1 \"TWO\"\n" ++
     "      (xs, p3) = Array.pop xs\n" ++
     "      (xs, p2) = Array.pop xs\n" ++
     "      (xs, p1) = Array.pop xs\n" ++
     "      (xs, p0) = Array.pop xs\n" ++
     "      okPop = (oldMid == \"two\") && (p3 == Just \"three\") && (p2 == Just \"TWO\")\n" ++
     "           && (p1 == Just \"one\") && (p0 == Nothing) && (Array.length &xs == 0)\n" ++
     "      ts = [Token 10 \"a\", Token 20 \"bb\"]\n" ++
     "      (ts, Token r0 s0) = Array.replace ts 0 (Token 100 \"ccc\")\n" ++
     "      (ts, m1) = Array.pop ts\n" ++
     "      (ts, m2) = Array.pop ts\n" ++
     "      v1 = case m1\n" ++
     "        | Just (Token n s) -> n + String.length &s\n" ++
     "        | Nothing -> -1\n" ++
     "      v2 = case m2\n" ++
     "        | Just (Token n s) -> n + String.length &s\n" ++
     "        | Nothing -> -1\n" ++
     "      affSum = r0 + String.length &s0 + v1 + v2 + Array.length &ts\n" ++
     "  in case okOrd && okHash && okDbg && okPop\n" ++
     "    | True -> affSum\n" ++
     "    | False -> -1\n")
    (.ok (.int (10 + 1 + 22 + 103)))

  runDifferentialCase tc "stage7_trap_array_replace_oob"
    ("format module TrapArrReplace exposing (main)\n\n" ++
     "main : Int\n" ++
     "main =\n" ++
     "  let (_a, x) = Array.replace [1, 2] 5 99\n" ++
     "  in x\n")
    (.trap .indexOutOfBounds)

  -- Stage 7 multi-module stdlib differential test: Std.Array, Std.HashMap, Std.HashSet, Std.BTreeMap, Std.BTreeSet!
  let stdArraySrc <- IO.FS.readFile "std/Std/Array.xy"
  let stdHashMapSrc <- IO.FS.readFile "std/Std/HashMap.xy"
  let stdHashSetSrc <- IO.FS.readFile "std/Std/HashSet.xy"
  let stdBTreeMapSrc <- IO.FS.readFile "std/Std/BTreeMap.xy"
  let stdBTreeSetSrc <- IO.FS.readFile "std/Std/BTreeSet.xy"
  let stdlibMainSrc :=
    "core module Stage7Stdlib exposing (main)\n" ++
    "import Std.Array\n" ++
    "import Std.HashMap\n" ++
    "import Std.HashSet\n" ++
    "import Std.BTreeMap\n" ++
    "import Std.BTreeSet\n\n" ++
    "record Score = { name : String, pts : Int } deriving (Eq, Ord, Hash, Debug)\n\n" ++
    "fillHashMap : HashMap.HashMap String Int -> Int -> Int -> HashMap.HashMap String Int\n" ++
    "fillHashMap m i rem decreases rem =\n" ++
    "  case rem <= 0\n" ++
    "    | True -> m\n" ++
    "    | False ->\n" ++
    "      let k = String.append \"k_\" (String.fromInt i)\n" ++
    "          m = HashMap.insert m k (i * 10)\n" ++
    "      in fillHashMap m (i + 1) (rem - 1)\n\n" ++
    "fillBTree : BTreeMap.BTreeMap Int String -> Int -> Int -> BTreeMap.BTreeMap Int String\n" ++
    "fillBTree m i rem decreases rem =\n" ++
    "  case rem <= 0\n" ++
    "    | True -> m\n" ++
    "    | False ->\n" ++
    "      let k = (i * 17) % 31\n" ++
    "          v = String.append \"v_\" (String.fromInt k)\n" ++
    "          m = BTreeMap.insert m k v\n" ++
    "      in fillBTree m (i + 1) (rem - 1)\n\n" ++
    "removeEvenBTree : BTreeMap.BTreeMap Int String -> Int -> Int -> BTreeMap.BTreeMap Int String\n" ++
    "removeEvenBTree m i rem decreases rem =\n" ++
    "  case rem <= 0\n" ++
    "    | True -> m\n" ++
    "    | False ->\n" ++
    "      let k = i * 2\n" ++
    "          (m, _old) = BTreeMap.remove m &k\n" ++
    "      in removeEvenBTree m (i + 1) (rem - 1)\n\n" ++
    "main : Int\n" ++
    "main =\n" ++
    "  -- 1. Std.Array: sort, sortBy, reverse, map, fold, filter, contains, any, all\n" ++
    "  let nums = Array.sort [9, 1, 5, 3, 7, 2, 8, 4, 6, 0]\n" ++
    "      words = Array.sortBy [\"pear\", \"apple\", \"fig\", \"banana\"] (\\a b -> String.compare b a)\n" ++
    "      revNums = Array.reverse (copy nums)\n" ++
    "      doubled = Array.map &nums (\\x -> copy x * 2)\n" ++
    "      sumNums = Array.fold &doubled 0 (\\acc x -> acc + copy x)\n" ++
    "      evens = Array.filter [1, 2, 3, 4, 5, 6] (\\x -> copy x % 2 == 0)\n" ++
    "      okArr = (nums == [0, 1, 2, 3, 4, 5, 6, 7, 8, 9])\n" ++
    "           && (words == [\"pear\", \"fig\", \"banana\", \"apple\"])\n" ++
    "           && (revNums == [9, 8, 7, 6, 5, 4, 3, 2, 1, 0])\n" ++
    "           && (sumNums == 90) && (evens == [2, 4, 6])\n" ++
    "           && Array.contains &nums &7 && not (Array.contains &nums &99)\n" ++
    "           && Array.any &evens (\\x -> copy x == 4)\n" ++
    "           && Array.all &evens (\\x -> copy x % 2 == 0)\n" ++
    "      -- 2. Std.HashMap: 35 keys (triggers multiple resizes), overwrite, get, remove, tombstone reuse, fold\n" ++
    "      hm = fillHashMap (HashMap.new ()) 0 35\n" ++
    "      hm = HashMap.insert hm \"k_10\" 999\n" ++
    "      (hm, rem5) = HashMap.remove hm &\"k_5\"\n" ++
    "      (hm, remMiss) = HashMap.remove hm &\"missing\"\n" ++
    "      hm = HashMap.insert hm \"k_5\" 555\n" ++
    "      got10 = case HashMap.get &hm &\"k_10\"\n" ++
    "        | Just v -> copy v\n" ++
    "        | Nothing -> -1\n" ++
    "      got5 = case HashMap.get &hm &\"k_5\"\n" ++
    "        | Just v -> copy v\n" ++
    "        | Nothing -> -1\n" ++
    "      hmFold = HashMap.fold &hm 0 (\\acc _k v -> acc + copy v)\n" ++
    "      hmKeys = HashMap.keys &hm\n" ++
    "      okHm = (HashMap.len &hm == 35) && (Array.length &hmKeys == 35)\n" ++
    "          && (rem5 == Just 50) && (remMiss == Nothing)\n" ++
    "          && (got10 == 999) && (got5 == 555)\n" ++
    "          && HashMap.contains &hm &\"k_34\" && not (HashMap.contains &hm &\"k_99\")\n" ++
    "          && (hmFold == 5950 - 100 + 999 - 50 + 555)\n" ++
    "      -- 3. Std.HashSet\n" ++
    "      hs = HashSet.new ()\n" ++
    "      hs = HashSet.insert hs (Score { name = \"a\", pts = 1 })\n" ++
    "      hs = HashSet.insert hs (Score { name = \"b\", pts = 2 })\n" ++
    "      hs = HashSet.insert hs (Score { name = \"a\", pts = 1 })\n" ++
    "      (hs, removedA) = HashSet.remove hs &(Score { name = \"a\", pts = 1 })\n" ++
    "      okHs = (HashSet.len &hs == 1) && removedA && HashSet.contains &hs &(Score { name = \"b\", pts = 2 })\n" ++
    "      -- 4. Std.BTreeMap: 31 keys (all 4 AVL rotations!), overwrite, remove evens, sorted keys, fold\n" ++
    "      bm = fillBTree (BTreeMap.new ()) 0 31\n" ++
    "      bm = BTreeMap.insert bm 7 \"SEVEN\"\n" ++
    "      bm = removeEvenBTree bm 0 16\n" ++
    "      bKeys = BTreeMap.keys &bm\n" ++
    "      firstKey = copy (copy (Array.get &bKeys 0))\n" ++
    "      lastKey = copy (copy (Array.get &bKeys 14))\n" ++
    "      got7 = case BTreeMap.get &bm &7\n" ++
    "        | Just s -> copy s\n" ++
    "        | Nothing -> \"bad\"\n" ++
    "      bKeySum = BTreeMap.fold &bm 0 (\\acc k _v -> acc + copy k)\n" ++
    "      okBm = (BTreeMap.len &bm == 15) && (Array.length &bKeys == 15)\n" ++
    "          && (firstKey == 1) && (lastKey == 29) && (got7 == \"SEVEN\")\n" ++
    "          && not (BTreeMap.contains &bm &10) && BTreeMap.contains &bm &15\n" ++
    "          && (bKeySum == 225)\n" ++
    "      -- 5. Std.BTreeSet\n" ++
    "      bs = BTreeSet.new ()\n" ++
    "      bs = BTreeSet.insert bs \"cherry\"\n" ++
    "      bs = BTreeSet.insert bs \"apple\"\n" ++
    "      bs = BTreeSet.insert bs \"banana\"\n" ++
    "      bs = BTreeSet.insert bs \"apple\"\n" ++
    "      (bs, rmBan) = BTreeSet.remove bs &\"banana\"\n" ++
    "      bsArr = BTreeSet.toArray &bs\n" ++
    "      okBs = (BTreeSet.len &bs == 2) && rmBan\n" ++
    "          && (copy (Array.get &bsArr 0) == &\"apple\")\n" ++
    "          && (copy (Array.get &bsArr 1) == &\"cherry\")\n" ++
    "  in case okArr && okHm && okHs && okBm && okBs\n" ++
    "    | True -> sumNums + bKeySum + got5\n" ++
    "    | False -> -1\n"
  runDifferentialModules tc "stage7_stdlib_collections_and_sort"
    [ ("std/Std/Array.xy", stdArraySrc)
    , ("std/Std/HashMap.xy", stdHashMapSrc)
    , ("std/Std/HashSet.xy", stdHashSetSrc)
    , ("std/Std/BTreeMap.xy", stdBTreeMapSrc)
    , ("std/Std/BTreeSet.xy", stdBTreeSetSrc)
    , ("Stage7Stdlib.xy", stdlibMainSrc) ]
    (.ok (.int (90 + 225 + 555)))

  -- === Stage 8 differential test: prefix `try` (Result & Maybe + `|>` precedence) and `IoError` ADT ===
  runDifferentialCase tc "stage8_try_result_maybe_and_ioerror"
    ("core module Stage8Try exposing (main)\n\n" ++
     "data AppErr = BadNum Int | Wrapped String deriving (Eq, Ord, Hash, Debug)\n\n" ++
     "mapErr : Result e1 a -> (e1 -> e2) -> Result e2 a\n" ++
     "mapErr r f =\n" ++
     "  case r\n" ++
     "    | Ok v -> Ok v\n" ++
     "    | Err e -> Err (f e)\n\n" ++
     "parsePos : Int -> Result Int Int\n" ++
     "parsePos n =\n" ++
     "  case n > 0\n" ++
     "    | True -> Ok (n * 10)\n" ++
     "    | False -> Err (-n)\n\n" ++
     "-- `try` binds looser than function application AND `|>`!\n" ++
     "computeRes : Int -> Int -> Result AppErr Int\n" ++
     "computeRes a b =\n" ++
     "  let x = try parsePos a |> mapErr (\\e -> BadNum e)\n" ++
     "      y = try parsePos b |> mapErr (\\e -> BadNum e)\n" ++
     "  in Ok (x + y)\n\n" ++
     "safeDivMb : Int -> Int -> Maybe Int\n" ++
     "safeDivMb a b =\n" ++
     "  case b == 0\n" ++
     "    | True -> Nothing\n" ++
     "    | False -> Just (a / b)\n\n" ++
     "computeMb : Int -> Int -> Int -> Maybe Int\n" ++
     "computeMb a b c =\n" ++
     "  let q1 = try safeDivMb a b\n" ++
     "      q2 = try safeDivMb q1 c\n" ++
     "  in Just (q2 + 1)\n\n" ++
     "main : Int\n" ++
     "main =\n" ++
     "  let rOk = computeRes 3 4\n" ++
     "      rErr = computeRes 3 (-7)\n" ++
     "      mOk = computeMb 100 5 4\n" ++
     "      mNone = computeMb 100 0 4\n" ++
     "      e1 = InvalidUtf8 12\n" ++
     "      e2 = NotFound\n" ++
     "      okIo = (e1 != e2) && (IoError.compare &Eof &e1 == LT)\n" ++
     "          && (IoError.debug &e1 == \"InvalidUtf8(12)\")\n" ++
     "          && (IoError.debug &NotFound == \"NotFound\")\n" ++
     "          && (Hash.hash &e1 == Hash.hash &(InvalidUtf8 12))\n" ++
     "      okTry = (rOk == Ok 70) && (rErr == Err (BadNum 7))\n" ++
     "           && (mOk == Just 6) && (mNone == Nothing)\n" ++
     "  in case okIo && okTry\n" ++
     "    | True -> 808\n" ++
     "    | False -> -1\n")
    (.ok (.int 808))

  -- === CLI Std.String + Float.parse + String.fromFloat differential suite ===
  let stdStringSrc <- IO.FS.readFile "std/Std/String.xy"
  runDifferentialModules tc "string_search_boundaries"
    [("std/Std/String.xy", stdStringSrc), ("Main.xy", r#"core module Main exposing (main)
import Std.String

sliceAt : &String -> &String -> Maybe Int -> Bool
sliceAt h s atPos =
  case atPos
    | Nothing -> False
    | Just k ->
      case StrSlice.trySub (String.asSlice h) k (k + String.length s)
        | Nothing -> False
        | Just part -> StrSlice.toString part == copy s

main : Bool
main =
  let h = "é🙂🙂🙂é"
      s = "🙂🙂"
      first = String.indexOf &h &s
      last = String.lastIndexOf &h &s
  in first == Just 2 && last == Just 6
     && sliceAt &h &s first && sliceAt &h &s last
     && String.indexOf &h &"" == Just 0 && String.lastIndexOf &h &"" == Just 16
     && String.contains &"" &"" && String.indexOf &"" &"" == Just 0 && String.lastIndexOf &"" &"" == Just 0
     && String.startsWith &h &"é🙂" && String.endsWith &h &"🙂é"
     && not (String.contains &s &h) && String.lastIndexOf &s &h == Nothing
     && String.replace &h &s &"x" == "éx🙂é" && String.replace &"aaa" &"a" &"!" == "!!!"
     && String.chars &h == ['é', '🙂', '🙂', '🙂', 'é']
     && String.padLeft &h Int.minValue '0' == h && String.padRight &h Int.minValue '0' == h
"#)] (.ok (.bool true))
  runDifferentialModules tc "string_ranges"
    [("std/Std/String.xy", stdStringSrc), ("Main.xy", r#"core module Main exposing (main)
import Std.String

main : Bool
main =
  let h = "🙂é🙂🙂a🙂"
      views = String.split &h '🙂'
      parts = String.splitOwned &h '🙂'
      empty = String.splitOwned &"" ','
      sep = String.fromChar '🙂'
      sv = String.asSlice &h
  in parts == ["", "é", "", "a", ""] && empty == [""]
     && Array.length &views == 5 && String.joinSlices &views &sep == h && String.join &parts &sep == h
     && String.join &[] &sep == "" && String.join &["", "", ""] &"é" == "éé"
     && String.splitOwned &"é☃☃🙂☃" '☃' == ["é", "", "🙂", ""]
     && StrSlice.trySub sv 1 1 == Nothing && StrSlice.charAt sv 2 == Nothing
     && String.stripPrefix &h &"🙂é" == Just "🙂🙂a🙂" && String.stripSuffix &h &"a🙂" == Just "🙂é🙂🙂"
     && String.stripPrefix &h &h == Just "" && String.stripSuffix &h &"" == Just (copy h)
     && String.stripPrefix &h &"é" == Nothing && String.stripSuffix &"" &h == Nothing
     && String.replace &"aaaaa" &"aa" &"x" == "xxa" && String.replace &"aba" &"a" &"aa" == "aabaa"
     && String.replace &h &"" &"x" == h && String.replace &h &"🙂" &"" == "éa"
     && String.replace &h &"🙂🙂" &"X" == "🙂éXa🙂" && String.replace &h &"z" &"x" == h
"#)] (.ok (.bool true))
  let pathSrc <- IO.FS.readFile "std/Std/Path.xy"
  runDifferentialModules tc "path_lexical"
    [("std/Std/String.xy", stdStringSrc), ("std/Std/Path.xy", pathSrc), ("Main.xy", r#"core module Main exposing (main)
import Std.Path

main : Bool
main =
  let p = "/🙂//é.文.tar.雪///"
      q = Path.normalize &"../../x/./y//../..//é"
      r = Path.normalize &"/../../🙂/x//.././/é///"
  in Path.parent &p == "/🙂" && Path.fileName &p == "é.文.tar.雪"
     && Path.extension &p == ".雪" && Path.stem &p == "é.文.tar"
     && Path.withExtension &p &"zip" == "/🙂/é.文.tar.zip"
     && Path.withExtension &".bashrc" &".bak" == ".bashrc.bak"
     && Path.withExtension &"///" &"txt" == "///" && Path.extension &"file." == ""
     && Path.stem &"file." == "file." && Path.extension &".a.b" == ".b"
     && Path.parent &"" == "" && Path.parent &"////" == "/" && Path.fileName &"////" == ""
     && Path.join &"abc//" &"" == "abc//" && Path.join &"///" &"🙂" == "/🙂"
     && Path.joinAll &[] == "" && Path.joinAll &["a", "", "/é//", "文"] == "/é/文"
     && Path.normalize &"a/.." == "." && Path.normalize &"/a/.." == "/"
     && q == "../../é" && Path.normalize &q == q && r == "/🙂/é" && Path.normalize &r == r
"#)] (.ok (.bool true))
  let stdStringMain :=
    "core module CliStrTest exposing (main)\n" ++
    "import Std.String\n\n" ++
    "main : Int\n" ++
    "main =\n" ++
    "  let s = \"hello,world,xylem\"\n" ++
    "      okPreds = String.startsWith &s &\"hello\" && not (String.startsWith &s &\"world\")\n" ++
    "             && String.endsWith &s &\"xylem\" && not (String.endsWith &s &\"hello\")\n" ++
    "             && String.contains &s &\",world,\" && not (String.contains &s &\"rust\")\n" ++
    "             && String.contains &s &\"\"\n" ++
    "      okStrip = (String.stripPrefix &s &\"hello,\" == Just \"world,xylem\")\n" ++
    "             && (String.stripPrefix &s &\"nope\" == Nothing)\n" ++
    "             && (String.stripSuffix &s &\",xylem\" == Just \"hello,world\")\n" ++
    "             && (String.stripSuffix &s &\"nope\" == Nothing)\n" ++
    "      parts = [\"a\", \"bb\", \"ccc\"]\n" ++
    "      joined = String.join &parts &\"-\"\n" ++
    "      multi = \"l1\\nl2\\nl3\"\n" ++
    "      ls = String.lines &multi\n" ++
    "      joinedSl = String.joinSlices &ls &\"|\"\n" ++
    "      rep = String.repeat &\"ab\" 3\n" ++
    "      okJoin = (joined == \"a-bb-ccc\") && (joinedSl == \"l1|l2|l3\") && (rep == \"ababab\") && (String.repeat &\"x\" 0 == \"\")\n" ++
    "      okInt = (String.parseInt &\"0\" == Just 0)\n" ++
    "           && (String.parseInt &\"-42\" == Just (-42))\n" ++
    "           && (String.parseInt &\"+12345\" == Just 12345)\n" ++
    "           && (String.parseInt &\"9223372036854775807\" == Just Int.maxValue)\n" ++
    "           && (String.parseInt &\"-9223372036854775808\" == Just Int.minValue)\n" ++
    "           && (String.parseInt &\"9223372036854775808\" == Nothing)\n" ++
    "           && (String.parseInt &\"-9223372036854775809\" == Nothing)\n" ++
    "           && (String.parseInt &\"\" == Nothing)\n" ++
    "           && (String.parseInt &\"-\" == Nothing)\n" ++
    "           && (String.parseInt &\"12a\" == Nothing)\n" ++
    "      f1 = \"1.5\"\n" ++
    "      f2 = \"-2.5e2\"\n" ++
    "      f3 = \"2.5e-1\"\n" ++
    "      f4 = \"1e-400\"\n" ++
    "      fBad1 = \"\"\n" ++
    "      fBad2 = \"NaN\"\n" ++
    "      fBad3 = \"Inf\"\n" ++
    "      fBad4 = \"1e400\"\n" ++
    "      fBad5 = \"1.2x\"\n" ++
    "      fBad6 = \" 1.2\"\n" ++
    "      fBad7 = \".\"\n" ++
    "      okFloat = (Float.parse (String.asSlice &f1) == Just 1.5)\n" ++
    "             && (Float.parse (String.asSlice &f2) == Just (-250.0))\n" ++
    "             && (Float.parse (String.asSlice &f3) == Just 0.25)\n" ++
    "             && (Float.parse (String.asSlice &f4) == Just 0.0)\n" ++
    "             && (Float.parse (String.asSlice &fBad1) == Nothing)\n" ++
    "             && (Float.parse (String.asSlice &fBad2) == Nothing)\n" ++
    "             && (Float.parse (String.asSlice &fBad3) == Nothing)\n" ++
    "             && (Float.parse (String.asSlice &fBad4) == Nothing)\n" ++
    "             && (Float.parse (String.asSlice &fBad5) == Nothing)\n" ++
    "             && (Float.parse (String.asSlice &fBad6) == Nothing)\n" ++
    "             && (Float.parse (String.asSlice &fBad7) == Nothing)\n" ++
    "             && (String.fromFloat 1.5 == \"1.5\")\n" ++
    "             && (String.fromFloat 0.0 == \"0.0\")\n" ++
    "             && (String.fromFloat (-0.0) == \"0.0\")\n" ++
    "             && (String.fromFloat 0.1 == \"0.1\")\n" ++
    "             && (String.fromFloat 0.3 == \"0.3\")\n" ++
    "             && (String.fromFloat 32000.0 == \"32000.0\")\n" ++
    "             && (String.fromFloat 0.0001 == \"0.0001\")\n" ++
    "             && (String.fromFloat 0.0000001 == \"1e-7\")\n" ++
    "             && (String.fromFloat 1.0e100 == \"1e100\")\n" ++
    "             && (String.fromFloat (-1.7976931348623157e308) == \"-1.7976931348623157e308\")\n" ++
    "             && (String.fromFloat 2.2250738585072014e-308 == \"2.2250738585072014e-308\")\n" ++
    "             && (String.fromFloat 5.0e-324 == \"5e-324\")\n" ++
    "      rtSmall = String.fromFloat 0.0000001\n" ++
    "      rtMax = String.fromFloat (-1.7976931348623157e308)\n" ++
    "      rtMinSub = String.fromFloat 5.0e-324\n" ++
    "      okFloatRt = (Float.parse (String.asSlice &rtSmall) == Just 0.0000001)\n" ++
    "               && (Float.parse (String.asSlice &rtMax) == Just (-1.7976931348623157e308))\n" ++
    "               && (Float.parse (String.asSlice &rtMinSub) == Just 5.0e-324)\n" ++
    "  in case okPreds && okStrip && okJoin && okInt && okFloat && okFloatRt\n" ++
    "    | True -> 909\n" ++
    "    | False -> -1\n"
  runDifferentialModules tc "cli_stdlib_string_and_float_parse"
    [ ("std/Std/String.xy", stdStringSrc)
    , ("CliStrTest.xy", stdStringMain) ]
    (.ok (.int 909))

  -- === Block B pure Xylem standard libraries differential suite (Eval vs -O3 vs ASan+UBSan vs leak check) ===
  let stdRandSrc <- IO.FS.readFile "std/Std/Rand.xy"
  let stdMathSrc <- IO.FS.readFile "std/Std/Math.xy"
  let stdArgsSrc <- IO.FS.readFile "std/Std/Args.xy"
  let stdJsonSrc <- IO.FS.readFile "std/Std/Json.xy"
  let stdImageSrc <- IO.FS.readFile "std/Std/Image.xy"
  let stdAudioSrc <- IO.FS.readFile "std/Std/Audio.xy"
  let blockBMain :=
    "core module BlockBStdTest exposing (main)\n" ++
    "import Std.Rand\n" ++
    "import Std.Math\n" ++
    "import Std.Args\n" ++
    "import Std.Json\n" ++
    "import Std.Image\n" ++
    "import Std.Audio\n\n" ++
    "main : Int\n" ++
    "main =\n" ++
    "  let okRand = Rand.test_rand_determinism ()\n" ++
    "      okMath = Math.test_math_identities ()\n" ++
    "      okArgs = Args.test_args_parser ()\n" ++
    "      okJson = Json.test_json_roundtrip ()\n" ++
    "      okImg  = Image.test_image_qoi_and_bmp_roundtrip ()\n" ++
    "      okAud  = Audio.test_audio_wav_and_mixer ()\n" ++
    "      -- Extra JSON unicode escape & empty container checks\n" ++
    "      okJsonExtra = case Json.parse &\"{\\\"u\\\":\\\"\\\\u0041\\\",\\\"emptyArr\\\":[],\\\"emptyObj\\\":{}}\"\n" ++
    "        | Ok v ->\n" ++
    "          case Json.getField &v &\"u\"\n" ++
    "            | Just uv ->\n" ++
    "              case Json.asStr uv\n" ++
    "                | Just s -> s == &\"A\"\n" ++
    "                | Nothing -> False\n" ++
    "            | Nothing -> False\n" ++
    "        | Err _ -> False\n" ++
    "      -- Perspective + LookAt sanity\n" ++
    "      proj = Math.mat4Perspective (Math.degToRad 60.0f32) 1.5f32 0.1f32 100.0f32\n" ++
    "      view = Math.mat4LookAt (Vec3.new 0.0f32 0.0f32 5.0f32) (Vec3.new 0.0f32 0.0f32 0.0f32) (Vec3.new 0.0f32 1.0f32 0.0f32)\n" ++
    "      vp = Math.mat4Mul &proj &view\n" ++
    "      pt = Math.mat4TransformPoint &vp (Vec3.new 0.0f32 0.0f32 0.0f32)\n" ++
    "      ok3d = Float32.abs pt.x < 0.001f32 && Float32.abs pt.y < 0.001f32\n" ++
    "  in case okRand && okMath && okArgs && okJson && okImg && okAud && okJsonExtra && ok3d\n" ++
    "    | True -> 1010\n" ++
    "    | False -> -1\n"
  runDifferentialModules tc "block_b_pure_stdlib_all_six"
    [ ("std/Std/Array.xy", stdArraySrc)
    , ("std/Std/HashMap.xy", stdHashMapSrc)
    , ("std/Std/String.xy", stdStringSrc)
    , ("std/Std/Rand.xy", stdRandSrc)
    , ("std/Std/Math.xy", stdMathSrc)
    , ("std/Std/Args.xy", stdArgsSrc)
    , ("std/Std/Json.xy", stdJsonSrc)
    , ("std/Std/Image.xy", stdImageSrc)
    , ("std/Std/Audio.xy", stdAudioSrc)
    , ("BlockBStdTest.xy", blockBMain) ]
    (.ok (.int 1010))

  -- === Stage 9 Block 3 pure Xylem stdlib helpers (String find/replace/case, Sha256, Base64, Uuid, Date) ===
  let stdBytesSrc <- IO.FS.readFile "std/Std/Bytes.xy"
  let stdSha256Src <- IO.FS.readFile "std/Std/Sha256.xy"
  let stdBase64Src <- IO.FS.readFile "std/Std/Base64.xy"
  let stdUuidSrc   <- IO.FS.readFile "std/Std/Uuid.xy"
  let stdDateSrc   <- IO.FS.readFile "std/Std/Date.xy"
  let block3StdMain :=
    "core module Block3StdTest exposing (main)\n" ++
    "import Std.String\n" ++
    "import Std.Sha256\n" ++
    "import Std.Base64\n" ++
    "import Std.Uuid\n" ++
    "import Std.Date\n\n" ++
    "main : Int\n" ++
    "main =\n" ++
    "  let okStr = (String.find &\"hello world world\" &\"world\" == Just 6)\n" ++
    "           && (String.indexOf &\"hello\" &\"\" == Just 0)\n" ++
    "           && (String.find &\"hello\" &\"xyz\" == Nothing)\n" ++
    "           && (String.replace &\"a-b-a-b\" &\"a\" &\"XYZ\" == \"XYZ-b-XYZ-b\")\n" ++
    "           && (String.replace &\"hello\" &\"\" &\"!\" == \"hello\")\n" ++
    "           && (String.replace &\"aaaa\" &\"aa\" &\"b\" == \"bb\")\n" ++
    "           && (String.replace &\"ab😀cd\" &\"😀\" &\"!\" == \"ab!cd\")\n" ++
    "           && (String.toLower &\"Hello, World! 123 café\" == \"hello, world! 123 café\")\n" ++
    "           && (String.toUpper &\"Hello, World! 123 café\" == \"HELLO, WORLD! 123 CAFé\")\n" ++
    "      okSha = Sha256.test_sha256_vectors ()\n" ++
    "      okB64 = Base64.test_base64_rfc4648 ()\n" ++
    "      okUid = Uuid.test_uuid_v4 ()\n" ++
    "      okDat = Date.test_date_iso8601 ()\n" ++
    "  in case okStr && okSha && okB64 && okUid && okDat\n" ++
    "    | True -> 1111\n" ++
    "    | False -> -1\n"
  runDifferentialModules tc "stage9_block3_pure_stdlib_helpers"
    [ ("std/Std/String.xy", stdStringSrc)
    , ("std/Std/Bytes.xy", stdBytesSrc)
    , ("std/Std/Sha256.xy", stdSha256Src)
    , ("std/Std/Base64.xy", stdBase64Src)
    , ("std/Std/Uuid.xy", stdUuidSrc)
    , ("std/Std/Date.xy", stdDateSrc)
    , ("Block3StdTest.xy", block3StdMain) ]
    (.ok (.int 1111))

  -- Differential parity test for WHATWG maximal-subpart `String.fromUtf8Lossy` (Lean Eval == native C)!
  runDifferentialCase tc "stage9_string_from_utf8_lossy_whatwg"
    ("core module Utf8LossyTest exposing (main)\n\n" ++
     "fffdStr : Unit -> String\n" ++
     "fffdStr () =\n" ++
     "  case String.fromUtf8 [0xEFu8, 0xBFu8, 0xBDu8]\n" ++
     "    | Ok s -> s\n" ++
     "    | Err _ -> \"\"\n\n" ++
     "main : Int\n" ++
     "main =\n" ++
     "  let r = fffdStr ()\n" ++
     "      s1 = String.fromUtf8Lossy &[104u8, 105u8, 0xFFu8, 33u8]\n" ++
     "      s2 = String.fromUtf8Lossy &[0xE2u8, 0x82u8, 65u8]\n" ++
     "      s3 = String.fromUtf8Lossy &[0xF0u8, 0x9Fu8, 0x98u8, 0x80u8, 0xF0u8, 0x9Fu8, 0x98u8, 66u8]\n" ++
     "      s4 = String.fromUtf8Lossy &[0xEDu8, 0xA0u8, 0x80u8]\n" ++
     "      s5 = String.fromUtf8Lossy &[0xC0u8, 0xAFu8]\n" ++
     "      s6 = String.fromUtf8Lossy &[]\n" ++
     "      s7 = String.fromUtf8Lossy &[111u8, 107u8]\n" ++
     "      exp1 = String.append (String.append \"hi\" (copy &r)) \"!\"\n" ++
     "      exp2 = String.append (copy &r) \"A\"\n" ++
     "      exp3 = String.append (String.append \"😀\" (copy &r)) \"B\"\n" ++
     "      exp4 = String.append (String.append (copy &r) (copy &r)) (copy &r)\n" ++
     "      exp5 = String.append (copy &r) (copy &r)\n" ++
     "  in case (s1 == exp1) && (s2 == exp2) && (s3 == exp3) && (s4 == exp4) && (s5 == exp5) && (s6 == \"\") && (s7 == \"ok\")\n" ++
     "    | True -> 1212\n" ++
     "    | False -> -1\n")
    (.ok (.int 1212))

  -- Discriminating regression test: `freshReg` digit-suffix prefix collision (`%ord1`+`6` vs `%ord`+`16`,
  -- `%tag32`+`101` vs `%tag`+`32101`) previously failed `opt -passes=verify` with `multiple definition of local value`!
  runDifferentialCase tc "llvm_reg_fresh_ssa_no_prefix_collision"
    ("core module SsaCollisionRepro exposing (main)\n\n" ++
     "main : Int\n" ++
     "main =\n" ++
     "  let c0 = Int.compare &1 &2\n" ++
     "      c1 = Int.compare &2 &3\n" ++
     "      x = 1 + 2\n" ++
     "      c2 = Int.compare &x &4\n" ++
     "      c3 = Int.compare &4 &5\n" ++
     "      c4 = Int.compare &5 &6\n" ++
     "      c5 = Int.compare &6 &7\n" ++
     "      c6 = Int.compare &7 &8\n" ++
     "      c7 = Int.compare &8 &9\n" ++
     "      c8 = Int.compare &9 &10\n" ++
     "      c9 = Int.compare &10 &11\n" ++
     "  in case c0 == c1 && c2 == c3 && c4 == c5 && c6 == c7 && c8 == c9\n" ++
     "    | True -> 1\n" ++
     "    | False -> 0\n")
    (.ok (.int 1))

  -- In-place SlotMap & CompactSlotMap `set` / `update` differential tests (heap-owning records,
  -- zero-clone in-place updates, stale/wrong-map handle rejection, & zero leaks under ASan+UBSan!)
  runDifferentialCase tc "slotmap_set_and_update_affine_and_stale"
    ("core module SlotMapMutTest exposing (Entity(..), main)\n\n" ++
     "import Std.SlotMap\nimport Std.CompactSlotMap\n\nrecord Entity = { hp : Int, name : String, bag : Array Int }\n\n" ++
     "main : Int\n" ++
     "main =\n" ++
     "  let sm = SlotMap.new ()\n" ++
     "      other = SlotMap.new ()\n" ++
     "      (other, foreignId) = SlotMap.insert other (Entity { hp = 1, name = \"x\", bag = [1] })\n" ++
     "      (sm, id1) = SlotMap.insert sm (Entity { hp = 10, name = \"orc\", bag = [1, 2] })\n" ++
     "      (sm, id2) = SlotMap.insert sm (Entity { hp = 20, name = \"elf\", bag = [5] })\n" ++
     "      (sm, okSet1) = SlotMap.set sm id1 (Entity { hp = 50, name = \"boss\", bag = [10, 20] })\n" ++
     "      (sm, okUpd1) = SlotMap.update sm id1 (\\e ->\n" ++
     "        let Entity { hp, name, bag } = e\n" ++
     "            bag2 = Array.push bag 30\n" ++
     "            name2 = String.append name \"!\"\n" ++
     "        in Entity { hp = hp + 7, name = name2, bag = bag2 })\n" ++
     "      (sm, removed2) = SlotMap.remove sm id2\n" ++
     "      _ = removed2\n" ++
     "      (sm, staleSet) = SlotMap.set sm id2 (Entity { hp = 99, name = \"dropped\", bag = [9] })\n" ++
     "      (sm, staleUpd) = SlotMap.update sm id2 (\\e ->\n" ++
     "        let Entity { hp, name, bag } = e\n" ++
     "        in Entity { hp = hp + 1, name = name, bag = bag })\n" ++
     "      (sm, foreignSet) = SlotMap.set sm foreignId (Entity { hp = 0, name = \"bad\", bag = [] })\n" ++
     "      (sm, foreignUpd) = SlotMap.update sm foreignId (\\e -> e)\n" ++
     "      smScore = case SlotMap.get &sm id1\n" ++
     "        | Just e -> e.hp + String.length &e.name + Array.length &e.bag + copy (Array.get &e.bag 2)\n" ++
     "        | Nothing -> -1\n" ++
     "      -- CompactSlotMap mirror\n" ++
     "      csm = CompactSlotMap.new ()\n" ++
     "      (csm, cid1) = CompactSlotMap.insert csm (Entity { hp = 3, name = \"a\", bag = [4] })\n" ++
     "      (csm, cid2) = CompactSlotMap.insert csm (Entity { hp = 4, name = \"b\", bag = [] })\n" ++
     "      (csm, cokSet) = CompactSlotMap.set csm cid1 (Entity { hp = 40, name = \"hero\", bag = [7] })\n" ++
     "      (csm, cokUpd) = CompactSlotMap.update csm cid1 (\\e ->\n" ++
     "        let Entity { hp, name, bag } = e\n" ++
     "        in Entity { hp = hp + 2, name = String.append name \"s\", bag = Array.push bag 8 })\n" ++
     "      (csm, crem) = CompactSlotMap.remove csm cid2\n" ++
     "      _ = crem\n" ++
     "      (csm, cstaleSet) = CompactSlotMap.set csm cid2 (Entity { hp = 0, name = \"drop2\", bag = [1] })\n" ++
     "      (csm, cstaleUpd) = CompactSlotMap.update csm cid2 (\\e -> e)\n" ++
     "      csmScore = case CompactSlotMap.get &csm cid1\n" ++
     "        | Just e -> e.hp + String.length &e.name + Array.length &e.bag + copy (Array.get &e.bag 1)\n" ++
     "        | Nothing -> -1\n" ++
     "      allFlags = okSet1 && okUpd1 && not staleSet && not staleUpd && not foreignSet && not foreignUpd\n" ++
     "              && cokSet && cokUpd && not cstaleSet && not cstaleUpd\n" ++
     "              && (SlotMap.len &sm == 1) && (CompactSlotMap.len &csm == 1)\n" ++
     "      _ = other\n" ++
     "  in case allFlags\n" ++
     "    | True -> smScore * 1000 + csmScore\n" ++
     "    | False -> -999\n")
    (.ok (.int ((57 + 5 + 3 + 30) * 1000 + (42 + 5 + 2 + 8))))

  -- Persistent Par worker pool: repeated dispatches + nested Par.map/Par.join (deadlock-free!)
  runDifferentialCase tc "par_pool_nested_and_repeated_reuse"
    ("core module ParPoolTest exposing (sumArr, main)\n\n" ++
     "import Std.Par\n\nsumArr : &(Array Int) -> Int -> Int -> Int\n" ++
     "sumArr xs i acc decreases Array.length xs - i =\n" ++
     "  case i >= Array.length xs\n" ++
     "    | True -> acc\n" ++
     "    | False -> sumArr xs (i + 1) (acc + copy (Array.get xs i))\n\n" ++
     "main : Int\n" ++
     "main =\n" ++
     "  let xs = [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]\n" ++
     "      ys = Par.map &xs (\\x ->\n" ++
     "        let v = copy x\n" ++
     "            (a, b) = Par.join (\\() -> v * 2) (\\() -> v * 3)\n" ++
     "            inner = [a, b]\n" ++
     "            mapped = Par.map &inner (\\k -> copy k + 1)\n" ++
     "        in sumArr &mapped 0 0)\n" ++
     "      zs = Par.map &ys (\\y -> copy y * 2)\n" ++
     "  in sumArr &zs 0 0\n")
    (.ok (.int (2 * (5 * 78 + 24))))

private def testLogAnalyzer (xylemBin : System.FilePath) : IO Unit := do
  let logManifest := parseManifest (<- IO.FS.readFile "examples/log_analyzer/xylem.toml")
  expect "log_analyzer requires strict core verification" (logManifest.toOption.any (·.noTrapsInCore))
  let logVerify <- IO.Process.output { cmd := xylemBin.toString, args := #["verify", "examples/log_analyzer/src/Main.xy"] }
  if logVerify.exitCode != 0 || !containsSubstr logVerify.stdout "verified: Core.Model (core, 28/28 obligations, 30 theorem(s))" then
    throw <| IO.userError s!"FAIL [stress_log_analyzer_verify]: exit={logVerify.exitCode}\nstdout: {logVerify.stdout}\nstderr: {logVerify.stderr}"
  let logTest <- IO.Process.output
    { cmd := xylemBin.toString
    , args := #["test", "examples/log_analyzer/src/Core/Model.xy", "examples/log_analyzer/src/Format/Report.xy"] }
  if logTest.exitCode != 0 || !containsSubstr logTest.stdout "test result: 5 passed, 0 failed" then
    throw <| IO.userError s!"FAIL [stress_log_analyzer_test]: exit={logTest.exitCode}\nstdout: {logTest.stdout}\nstderr: {logTest.stderr}"
  let logBin : System.FilePath := "out/stress_log_analyzer_bin"
  let logBuild <- IO.Process.output { cmd := xylemBin.toString, args := #["build", "examples/log_analyzer/src/Main.xy", "-o", logBin.toString] }
  if logBuild.exitCode != 0 then
    throw <| IO.userError s!"FAIL [stress_log_analyzer_build]: exit={logBuild.exitCode}\nstderr: {logBuild.stderr}"
  let logExpected :=
    "valid=7 invalid=1 services=3\n" ++
    "db: total=3 errors=2 avg=150ms max=220ms\n" ++
    "auth: total=2 errors=1 avg=55ms max=95ms\n" ++
    "api: total=2 errors=0 avg=25ms max=38ms\n" ++
    "\nmissing_file=NotFound\n"
  let logRun <- IO.Process.output { cmd := logBin.toString, args := #[], env := leakEnv }
  if logRun.exitCode != 0 || logRun.stdout != logExpected then
    throw <| IO.userError s!"FAIL [stress_log_analyzer_run]: exit={logRun.exitCode} stdout=`{logRun.stdout}` stderr=`{logRun.stderr}`"

private def testNativeShellAndFfiSuite (tc : Toolchain) : IO Unit := do
  -- 1. Layer 3 `shell` linear IO (`Console` + `File` write/close/readAll/close + 0 alloc & 0 FD leaks!)
  IO.FS.createDirAll "out"
  let ioSrc :=
    "shell module ShellIo exposing (main)\n\n" ++
    "ioCode : IoError -> Int\n" ++
    "ioCode e = case e\n" ++
    "  | Eof -> 0\n" ++
    "  | InvalidUtf8 off -> -(off + 1)\n" ++
    "  | NotFound -> 2\n" ++
    "  | PermissionDenied -> 13\n" ++
    "  | OsError n -> n\n" ++
    "  | TimedOut -> 110\n" ++
    "  | Cancelled -> 125\n\n" ++
    "main : Console -> Console\n" ++
    "main c =\n" ++
    "  let path = \"out/m3_io_test.txt\"\n" ++
    "      c = Console.print c &\"writing file\"\n" ++
    "      c =\n" ++
    "        case File.openWrite &path\n" ++
    "          | Err err -> Console.print c &(String.fromInt (ioCode err))\n" ++
    "          | Ok f ->\n" ++
    "            let (f, wRes) = File.write f &\"hello from xylem\"\n" ++
    "                _ = wRes\n" ++
    "                _ = File.close f\n" ++
    "            in Console.print c &\"write ok\"\n" ++
    "      c =\n" ++
    "        case File.openRead &path\n" ++
    "          | Err err -> Console.print c &(String.fromInt (ioCode err))\n" ++
    "          | Ok f ->\n" ++
    "            let (f, rRes) = File.readAll f\n" ++
    "                _ = File.close f\n" ++
    "            in case rRes\n" ++
    "              | Err err -> Console.print c &(String.fromInt (ioCode err))\n" ++
    "              | Ok text -> Console.print c &text\n" ++
    "  in c\n"
  runNativeCase tc "m3_shell_console_and_file_io" [("ShellIo.xy", ioSrc)] []
    "writing file\nwrite ok\nhello from xylem\n"

  -- 2. Layer 3 `shell` (`partial`) + Layer 1 `core` + Layer 4 `ffi` calling a real C shim!
  let cShimPath : System.FilePath := "out/m3_ffi_shim.c"
  let cShimSrc :=
    "#include <stdbool.h>\n" ++
    "#include <stdint.h>\n" ++
    "typedef struct XyString { int64_t len; uint8_t *data; } XyString;\n" ++
    "int64_t xy_c_add_mul(int64_t a, int64_t b, int64_t c) { return (a + b) * c; }\n" ++
    "bool xy_c_is_even(int64_t n) { return (n % 2) == 0; }\n" ++
    "int64_t xy_c_str_first_byte(const XyString *s) { return (s->len > 0) ? (int64_t)s->data[0] : -1; }\n"
  IO.FS.writeFile cShimPath cShimSrc

  let ffiMod :=
    "ffi module Ffi.Math exposing (addMul, isEven, firstByte)\n\n" ++
    "foreign addMul \"xy_c_add_mul\" : Int -> Int -> Int -> Int\n" ++
    "foreign isEven \"xy_c_is_even\" : Int -> Bool\n" ++
    "foreign firstByte \"xy_c_str_first_byte\" : &String -> Int\n"
  let coreMod :=
    "core module Core.Logic exposing (bonus)\n\n" ++
    "bonus : Bool -> Int\n" ++
    "bonus b =\n" ++
    "  case b\n" ++
    "    | True -> 100\n" ++
    "    | False -> 0\n"
  let shellMod :=
    "shell module Main exposing (main)\n" ++
    "import Ffi.Math\n" ++
    "import Core.Logic\n\n" ++
    "countDown : Int -> Int -> Int\n" ++
    "partial countDown n acc =\n" ++
    "  case n <= 0\n" ++
    "    | True -> acc\n" ++
    "    | False -> countDown (n - 1) (acc + n)\n\n" ++
    "main : Console -> Console\n" ++
    "main c =\n" ++
    "  let v = Math.addMul 3 4 5\n" ++
    "      b = Logic.bonus (Math.isEven 42)\n" ++
    "      fb = Math.firstByte &\"Zebra\"\n" ++
    "      s = countDown 5 0\n" ++
    "  in Console.print c &(String.fromInt (v + b + fb + s))\n"
  runNativeCase tc "m3_shell_partial_and_ffi"
    [("FfiMath.xy", ffiMod), ("CoreLogic.xy", coreMod), ("Main.xy", shellMod)]
    [cShimPath]
    s!"{35 + 100 + 90 + 15}\n"

  -- 3. Batch 4 Runtime & FFI Boundary Hardening (`C4-1-2`, `C4-1-3`, `C4-1-4`, `C4-1-6`):
  --    (a) Embedded `\0` in File.openWrite/openRead rejected with EINVAL (no path truncation)
  --    (b) Invalid UTF-8 in File.readAll returns negative error code `-(bad+1)` (disjoint from errno)
  --    (c) FFI `Byte` (`zeroext i8`) round-trip works cleanly under O3 and ASan+UBSan
  --    (d) FFI returning NaN `Float` or surrogate `Char` traps immediately at the boundary!
  let badUtf8Path : System.FilePath := "out/m5_b4_bad_utf8.bin"
  IO.FS.writeBinFile badUtf8Path (ByteArray.mk #[0x41, 0xFF, 0x42])

  let boundaryShimPath : System.FilePath := "out/m5_b4_ffi_shim.c"
  let boundaryShimSrc :=
    "#include <math.h>\n" ++
    "#include <stdint.h>\n" ++
    "uint8_t xy_c_byte_inc(uint8_t b) { return (uint8_t)(b + 1); }\n" ++
    "double xy_c_ret_nan(int64_t _x) { return NAN; }\n" ++
    "uint32_t xy_c_ret_surrogate(int64_t _x) { return 0xD800u; }\n"
  IO.FS.writeFile boundaryShimPath boundaryShimSrc

  let bFfiMod :=
    "ffi module Ffi.Boundary exposing (byteInc, retNan, retSurrogate)\n\n" ++
    "foreign byteInc \"xy_c_byte_inc\" : Byte -> Byte\n" ++
    "foreign retNan \"xy_c_ret_nan\" : Int -> Float\n" ++
    "foreign retSurrogate \"xy_c_ret_surrogate\" : Int -> Char\n"
  let bSafeShell :=
    "shell module Main exposing (main)\n" ++
    "import Ffi.Boundary\n\n" ++
    "main : Console -> Console\n" ++
    "main c =\n" ++
    "  let nulPath = \"out/m5_b4_should_not_exist\\0ignored\"\n" ++
    "      c = case File.openWrite &nulPath\n" ++
    "        | Err (OsError code) ->\n" ++
    "          case code > 0\n" ++
    "            | True -> Console.print c &(String.fromInt 1)\n" ++
    "            | False -> Console.print c &(String.fromInt 0)\n" ++
    "        | Err _ -> Console.print c &(String.fromInt 0)\n" ++
    "        | Ok f ->\n" ++
    "          let _ = File.close f\n" ++
    "          in Console.print c &(String.fromInt 0)\n" ++
    "      c = case File.openRead &\"out/m5_b4_bad_utf8.bin\"\n" ++
    "        | Err _ -> Console.print c &(String.fromInt 0)\n" ++
    "        | Ok f ->\n" ++
    "          let (f, res) = File.readAll f\n" ++
    "              _ = File.close f\n" ++
    "          in case res\n" ++
    "            | Err (InvalidUtf8 off) -> Console.print c &(String.fromInt (-(off + 1)))\n" ++
    "            | Err _ -> Console.print c &(String.fromInt 888)\n" ++
    "            | Ok _ -> Console.print c &(String.fromInt 999)\n" ++
    "      bOut = case Byte.fromInt 41\n" ++
    "        | Just b -> Byte.toInt (Boundary.byteInc b)\n" ++
    "        | Nothing -> 0\n" ++
    "  in Console.print c &(String.fromInt bOut)\n"
  runNativeCase tc "m5_b4_runtime_and_ffi_byte_ok"
    [("FfiBoundary.xy", bFfiMod), ("Main.xy", bSafeShell)]
    [boundaryShimPath]
    "1\n-2\n42\n"

  -- Verify FFI NaN Float return and FFI surrogate Char return both trap at boundary!
  let runFfiTrap (tname : String) (shellSrc : String) (expectedTrap : String) : IO Unit := do
    let prog <-
      match compileModulesToCore [("FfiBoundary.xy", bFfiMod), ("Main.xy", shellSrc)] with
      | .ok p => pure p
      | .error e => throw <| IO.userError s!"FAIL [{tname}]: compile error: {e.message}"
    let outDir : System.FilePath := "out/m3_native"
    let llPath := outDir / s!"{tname}.ll"
    let ll <-
      match emitLlvmModule prog true with
      | .ok s => pure s
      | .error err => throw <| IO.userError s!"FAIL [{tname}]: emitLlvmModule failed: {err}"
    IO.FS.writeFile llPath ll
    match <- verifyLlvmIr tc llPath with
    | .ok () => pure ()
    | .error err => throw <| IO.userError s!"FAIL [{tname}]: opt verify failed:\n{err}"
    let binPath := outDir / s!"{tname}_O3"
    match <- compileLlvmIr tc llPath [("runtime/xylem_rt.c" : System.FilePath), boundaryShimPath] binPath #["-O3"] with
    | .ok () => pure ()
    | .error err => throw <| IO.userError s!"FAIL [{tname}]: clang failed:\n{err}"
    let runOut <- IO.Process.output { cmd := binPath.toString, args := #[], env := leakEnv }
    if runOut.exitCode == 0 || !containsSubstr runOut.stderr expectedTrap then
      throw <| IO.userError s!"FAIL [{tname}]: expected trap `{expectedTrap}`, got exit={runOut.exitCode} stderr=`{runOut.stderr}`"

  runFfiTrap "m5_b4_ffi_nan_float_traps"
    ("shell module Main exposing (main)\nimport Ffi.Boundary\n\n" ++
     "main : Console -> Console\n" ++
     "main c =\n" ++
     "  let x = Boundary.retNan 0\n" ++
     "  in case x == x\n" ++
     "    | True -> Console.print c &(String.fromInt 1)\n" ++
     "    | False -> Console.print c &(String.fromInt 0)\n")
    "xylem trap: non-finite float"

  runFfiTrap "m5_b4_ffi_surrogate_char_traps"
    ("shell module Main exposing (main)\nimport Ffi.Boundary\n\n" ++
     "main : Console -> Console\n" ++
     "main c =\n" ++
     "  let ch = Boundary.retSurrogate 0\n" ++
     "  in Console.print c &(String.fromInt (Char.toInt ch))\n")
    "xylem trap: invalid unicode scalar"

  -- 4. Deep S1 Batch S1-4 CLI & Toolchain hardening (`C4-S1-5`, `C4-S1-7`):
  --    (a) Empty `XYLEM_LLVM_BIN=""` must NOT match `/opt` directory; falls through cleanly.
  --    (b) `xylem run` invoked from a non-root working directory still resolves `runtime/xylem_rt.c`.
  let cwdNow <- IO.currentDir
  let xylemBin := cwdNow / ".lake" / "build" / "bin" / "xylem"
  if (<- xylemBin.pathExists) then
    let tcEmptyEnv <- IO.Process.output
      { cmd := xylemBin.toString, args := #["check-toolchain"], env := #[("XYLEM_LLVM_BIN", some "")] }
    if tcEmptyEnv.exitCode != 0 || containsSubstr tcEmptyEnv.stdout "opt:   /opt " then
      throw <| IO.userError s!"FAIL [s1_c4_5_empty_llvm_bin]: exit={tcEmptyEnv.exitCode} out=`{tcEmptyEnv.stdout}` err=`{tcEmptyEnv.stderr}`"
    let subDir := cwdNow / "out" / "tmp" / "s1_c4_7_cwd"
    IO.FS.createDirAll subDir
    let subXy := subDir / "hello.xy"
    let subBin := subDir / "hello_bin"
    IO.FS.writeFile subXy "core module CwdTest exposing (main)\n\nmain : Int\nmain = 42\n"
    let runSub <- IO.Process.output
      { cmd := xylemBin.toString, args := #["run", subXy.toString, "-o", subBin.toString], cwd := some subDir }
    if runSub.exitCode != 0 || runSub.stdout != "42\n" then
      throw <| IO.userError s!"FAIL [s1_c4_7_run_from_subdir]: exit={runSub.exitCode} out=`{runSub.stdout}` err=`{runSub.stderr}`"

  -- 5. Stage 3 Layer 3 Structured Concurrency: `Task.scope` + `Task.spawn` sharing outer `&String`
  --    + MPSC `Channel String` + drain on early `Channel.closeReceiver` + zero alloc/sync leaks!
  let stage3ChanSrc :=
    "shell module Stage3Chan exposing (main)\n\n" ++
    "import Std.Task\nimport Std.Channel exposing (Receiver, TryRecv(..))\n\ndrainChan : Receiver String -> Int -> Int -> (Receiver String, Int, Int)\n" ++
    "partial drainChan rx cnt tot =\n" ++
    "  let (rx, msg) = Channel.recv rx\n" ++
    "  in case msg\n" ++
    "    | Nothing -> (rx, cnt, tot)\n" ++
    "    | Just s -> drainChan rx (cnt + 1) (tot + String.length &s)\n\n" ++
    "main : Console -> Console\n" ++
    "main c =\n" ++
    "  let shared = \"prefix:\"\n" ++
    "      sharedRef = &shared\n" ++
    "      (rx, cnt, tot) = Task.scope (\\sc ->\n" ++
    "        let (tx0, rx) = Channel.new ()\n" ++
    "            tx1 = Channel.cloneSender &tx0\n" ++
    "            tx2 = Channel.cloneSender &tx0\n" ++
    "            sc = Task.spawn sc tx0 (\\tx ->\n" ++
    "              let (tx, _ok1) = Channel.send tx (String.append (copy sharedRef) \"w0a\")\n" ++
    "                  (tx, _ok2) = Channel.send tx (String.append (copy sharedRef) \"w0b\")\n" ++
    "              in Channel.closeSender tx)\n" ++
    "            sc = Task.spawn sc tx1 (\\tx ->\n" ++
    "              let (tx, _ok) = Channel.send tx (String.append (copy sharedRef) \"w1\")\n" ++
    "              in Channel.closeSender tx)\n" ++
    "            sc = Task.spawn sc tx2 (\\tx ->\n" ++
    "              let (tx, _ok) = Channel.send tx (String.append (copy sharedRef) \"w222\")\n" ++
    "              in Channel.closeSender tx)\n" ++
    "            (rx, cnt, tot) = drainChan rx 0 0\n" ++
    "        in (sc, (rx, cnt, tot)))\n" ++
    "      _ = Channel.closeReceiver rx\n" ++
    "      -- Also test unread heap-String drain on closeReceiver AND 3-way TryRecv + send-to-closed-receiver!\n" ++
    "      (dtx, drx) = Channel.new ()\n" ++
    "      (drx, emptyBefore) = Channel.tryRecv drx\n" ++
    "      okEmptyBefore = case emptyBefore\n" ++
    "        | TryEmpty -> True\n" ++
    "        | _ -> False\n" ++
    "      (dtx, ok1) = Channel.send dtx \"unread_dropped_by_close_receiver\"\n" ++
    "      (drx, peek0) = Channel.tryRecv drx\n" ++
    "      peekLen = case peek0\n" ++
    "        | TryOk s -> String.length &s\n" ++
    "        | TryEmpty -> 0\n" ++
    "        | TryClosed -> -1\n" ++
    "      (dtx, ok2) = Channel.send dtx \"still_unread_when_closed\"\n" ++
    "      _ = Channel.closeReceiver drx\n" ++
    "      (dtx, okAfterClose) = Channel.send dtx \"dropped_when_receiver_already_closed\"\n" ++
    "      _ = Channel.closeSender dtx\n" ++
    "      flagsOk = okEmptyBefore && ok1 && ok2 && not okAfterClose && (String.length &shared == 7)\n" ++
    "  in case flagsOk\n" ++
    "    | True ->\n" ++
    "      let c = Console.print c &(String.fromInt cnt)\n" ++
    "          c = Console.print c &(String.fromInt tot)\n" ++
    "      in Console.print c &(String.fromInt peekLen)\n" ++
    "    | False -> Console.print c &(String.fromInt (-1))\n"
  -- 4 messages: "prefix:w0a"(10) + "prefix:w0b"(10) + "prefix:w1"(9) + "prefix:w222"(11) = 40; peekLen = 32
  runNativeCase tc "stage3_shell_scope_channel_mpsc_and_borrows"
    [("Stage3Chan.xy", stage3ChanSrc)] []
    "4\n40\n32\n"

  -- 5b. Channel 3-way `tryRecv`, `recvTimeout`, `select2`, `select2Timeout`, and `ReqChannel.acceptTimeout`!
  let chanTimeoutSelectSrc :=
    "shell module ChanTimeoutSelect exposing (main)\n\n" ++
    "import Std.Task\nimport Std.Channel exposing (Sender, Receiver, TryRecv(..), RecvTimeout(..), Select2(..))\nimport Std.Oneshot\nimport Std.ReqChannel\nimport Std.Time\n\nsendIntsLoop : Sender Int -> Int -> Int -> Unit\n" ++
    "partial sendIntsLoop tx i n =\n" ++
    "  case i >= n\n" ++
    "    | True -> Channel.closeSender tx\n" ++
    "    | False ->\n" ++
    "      let (tx, _ok) = Channel.send tx (i + 1)\n" ++
    "      in sendIntsLoop tx (i + 1) n\n\n" ++
    "sendStrsLoop : Sender String -> Int -> Int -> Unit\n" ++
    "partial sendStrsLoop tx i n =\n" ++
    "  case i >= n\n" ++
    "    | True -> Channel.closeSender tx\n" ++
    "    | False ->\n" ++
    "      let (tx, _ok) = Channel.send tx \"xy\"\n" ++
    "      in sendStrsLoop tx (i + 1) n\n\n" ++
    "drainInts : Receiver Int -> Int -> (Receiver Int, Int)\n" ++
    "partial drainInts rx acc =\n" ++
    "  let (rx, m) = Channel.recv rx\n" ++
    "  in case m\n" ++
    "    | Nothing -> (rx, acc)\n" ++
    "    | Just x -> drainInts rx (acc + x)\n\n" ++
    "drainStrs : Receiver String -> Int -> (Receiver String, Int)\n" ++
    "partial drainStrs rx acc =\n" ++
    "  let (rx, m) = Channel.recv rx\n" ++
    "  in case m\n" ++
    "    | Nothing -> (rx, acc)\n" ++
    "    | Just s -> drainStrs rx (acc + String.length &s)\n\n" ++
    "selectDrain : Receiver Int -> Receiver String -> Int -> Int -> (Receiver Int, Receiver String, Int, Int)\n" ++
    "partial selectDrain rxA rxB sumA lenB =\n" ++
    "  let (rxA, rxB, sel) = Channel.select2 rxA rxB\n" ++
    "  in case sel\n" ++
    "    | SelectFirst x -> selectDrain rxA rxB (sumA + x) lenB\n" ++
    "    | SelectSecond s -> selectDrain rxA rxB sumA (lenB + String.length &s)\n" ++
    "    | SelectFirstClosed ->\n" ++
    "      let (rxB, lenB2) = drainStrs rxB lenB\n" ++
    "      in (rxA, rxB, sumA, lenB2)\n" ++
    "    | SelectSecondClosed ->\n" ++
    "      let (rxA, sumA2) = drainInts rxA sumA\n" ++
    "      in (rxA, rxB, sumA2, lenB)\n" ++
    "    | SelectBothClosed -> (rxA, rxB, sumA, lenB)\n" ++
    "    | SelectTimedOut -> (rxA, rxB, -999, -999)\n\n" ++
    "main : Console -> Console\n" ++
    "main c =\n" ++
    "  -- Part A: 3-way TryRecv (TryEmpty -> TryOk -> TryEmpty -> TryClosed)\n" ++
    "  let (tTx, tRx) = Channel.new ()\n" ++
    "      (tRx, r0) = Channel.tryRecv tRx\n" ++
    "      (tTx, _) = Channel.send tTx \"hello_try\"\n" ++
    "      (tRx, r1) = Channel.tryRecv tRx\n" ++
    "      (tRx, r2) = Channel.tryRecv tRx\n" ++
    "      _ = Channel.closeSender tTx\n" ++
    "      (tRx, r3) = Channel.tryRecv tRx\n" ++
    "      _ = Channel.closeReceiver tRx\n" ++
    "      okR0 = case r0\n" ++
    "        | TryEmpty -> True\n" ++
    "        | _ -> False\n" ++
    "      okR1 = case r1\n" ++
    "        | TryOk s -> s == \"hello_try\"\n" ++
    "        | _ -> False\n" ++
    "      okR2 = case r2\n" ++
    "        | TryEmpty -> True\n" ++
    "        | _ -> False\n" ++
    "      okR3 = case r3\n" ++
    "        | TryClosed -> True\n" ++
    "        | _ -> False\n" ++
    "      okTry = okR0 && okR1 && okR2 && okR3\n" ++
    "      -- Part B: recvTimeout (0ms poll, real timeout, wake before timeout, wake on close)\n" ++
    "      okRecvTo = Task.scope (\\sc ->\n" ++
    "        let (tx, rx) = Channel.new ()\n" ++
    "            (rx, rt0) = Channel.recvTimeout rx 0\n" ++
    "            tStart = Time.monotonicMs ()\n" ++
    "            (rx, rt1) = Channel.recvTimeout rx 20\n" ++
    "            elapsed = Time.monotonicMs () - tStart\n" ++
    "            sc = Task.spawn sc tx (\\stx ->\n" ++
    "              let _ = Time.sleepMs 20\n" ++
    "                  (stx, _) = Channel.send stx \"woke_ok\"\n" ++
    "                  _ = Time.sleepMs 20\n" ++
    "              in Channel.closeSender stx)\n" ++
    "            (rx, rt2) = Channel.recvTimeout rx 1000\n" ++
    "            (rx, rt3) = Channel.recvTimeout rx 1000\n" ++
    "            _ = Channel.closeReceiver rx\n" ++
    "            ok0 = case rt0\n" ++
    "              | RecvTimedOut -> True\n" ++
    "              | _ -> False\n" ++
    "            ok1 = case rt1\n" ++
    "              | RecvTimedOut -> True\n" ++
    "              | _ -> False\n" ++
    "            ok2 = case rt2\n" ++
    "              | RecvOk s -> s == \"woke_ok\"\n" ++
    "              | _ -> False\n" ++
    "            ok3 = case rt3\n" ++
    "              | RecvClosed -> True\n" ++
    "              | _ -> False\n" ++
    "        in (sc, ok0 && ok1 && (elapsed >= 10) && ok2 && ok3))\n" ++
    "      -- Part C: select2Timeout, close-to-cancel, buffered-beats-closed, SelectBothClosed\n" ++
    "      okSelectCancel = Task.scope (\\sc ->\n" ++
    "        let (cancelTx, cancelRx) = Channel.new ()\n" ++
    "            (dataTx, dataRx) = Channel.new ()\n" ++
    "            (cancelRx, dataRx, sTo) = Channel.select2Timeout cancelRx dataRx 15\n" ++
    "            sc = Task.spawn sc cancelTx (\\ctx ->\n" ++
    "              let _ = Time.sleepMs 20\n" ++
    "              in Channel.closeSender ctx)\n" ++
    "            (cancelRx, dataRx, sCancel) = Channel.select2Timeout cancelRx dataRx 1000\n" ++
    "            (dataTx, _) = Channel.send dataTx \"buffered_wins\"\n" ++
    "            (cancelRx, dataRx, sBuf) = Channel.select2 cancelRx dataRx\n" ++
    "            _ = Channel.closeSender dataTx\n" ++
    "            (cancelRx, dataRx, sBoth) = Channel.select2 cancelRx dataRx\n" ++
    "            _ = Channel.closeReceiver cancelRx\n" ++
    "            _ = Channel.closeReceiver dataRx\n" ++
    "            okTo = case sTo\n" ++
    "              | SelectFirst () -> False\n" ++
    "              | SelectTimedOut -> True\n" ++
    "              | _ -> False\n" ++
    "            okCan = case sCancel\n" ++
    "              | SelectFirstClosed -> True\n" ++
    "              | _ -> False\n" ++
    "            okBuf = case sBuf\n" ++
    "              | SelectSecond s -> s == \"buffered_wins\"\n" ++
    "              | _ -> False\n" ++
    "            okBoth = case sBoth\n" ++
    "              | SelectBothClosed -> True\n" ++
    "              | _ -> False\n" ++
    "        in (sc, okTo && okCan && okBuf && okBoth))\n" ++
    "      -- Part D: Concurrent stress select2 across 200 Ints (sum=20100) + 200 Strings (len=400)\n" ++
    "      (stressSumA, stressLenB) = Task.scope (\\sc ->\n" ++
    "        let (txA, rxA) = Channel.new ()\n" ++
    "            (txB, rxB) = Channel.new ()\n" ++
    "            sc = Task.spawn sc txA (\\t -> sendIntsLoop t 0 200)\n" ++
    "            sc = Task.spawn sc txB (\\t -> sendStrsLoop t 0 200)\n" ++
    "            (rxA, rxB, sA, lB) = selectDrain rxA rxB 0 0\n" ++
    "            _ = Channel.closeReceiver rxA\n" ++
    "            _ = Channel.closeReceiver rxB\n" ++
    "        in (sc, (sA, lB)))\n" ++
    "      -- Part E: ReqChannel.acceptTimeout (TimedOut -> RecvOk with linear Reply -> RecvClosed)\n" ++
    "      okReqTo = Task.scope (\\sc ->\n" ++
    "        let (rtx, rrx) = ReqChannel.new ()\n" ++
    "            (rrx, a0) = ReqChannel.acceptTimeout rrx 15\n" ++
    "            (outRep, outAw) = Oneshot.new ()\n" ++
    "            sc = Task.spawn sc (rtx, outRep) (\\p ->\n" ++
    "              let (tx, rep) = p\n" ++
    "                  _ = Time.sleepMs 20\n" ++
    "                  (tx, ans) = ReqChannel.call tx \"ping\"\n" ++
    "                  _ = ReqChannel.closeSender tx\n" ++
    "                  v = case ans\n" ++
    "                    | Just n -> n\n" ++
    "                    | Nothing -> -1\n" ++
    "              in Oneshot.send rep v)\n" ++
    "            (rrx, a1) = ReqChannel.acceptTimeout rrx 1000\n" ++
    "            ok1 = case a1\n" ++
    "              | RecvOk (reqStr, rep) ->\n" ++
    "                let _ = Oneshot.send rep (String.length &reqStr * 100 + 7)\n" ++
    "                in reqStr == \"ping\"\n" ++
    "              | RecvTimedOut -> False\n" ++
    "              | RecvClosed -> False\n" ++
    "            (rrx, a2) = ReqChannel.acceptTimeout rrx 1000\n" ++
    "            _ = ReqChannel.closeReceiver rrx\n" ++
    "            clientAns = Oneshot.recv outAw\n" ++
    "            ok0 = case a0\n" ++
    "              | RecvOk (_req, rep) ->\n" ++
    "                let _ = Oneshot.send rep (-1)\n" ++
    "                in False\n" ++
    "              | RecvTimedOut -> True\n" ++
    "              | RecvClosed -> False\n" ++
    "            ok2 = case a2\n" ++
    "              | RecvOk (_req, rep) ->\n" ++
    "                let _ = Oneshot.send rep (-1)\n" ++
    "                in False\n" ++
    "              | RecvTimedOut -> False\n" ++
    "              | RecvClosed -> True\n" ++
    "        in (sc, ok0 && ok1 && ok2 && (clientAns == 407)))\n" ++
    "  in case okTry && okRecvTo && okSelectCancel && okReqTo && (stressSumA == 20100) && (stressLenB == 400)\n" ++
    "    | True -> Console.print c &\"chan_timeout_select_ok\"\n" ++
    "    | False -> Console.print c &\"chan_timeout_select_bad\"\n"
  runNativeCase tc "stage3_channel_timeout_select2_and_req_accept_timeout"
    [("ChanTimeoutSelect.xy", chanTimeoutSelectSrc)] []
    "chan_timeout_select_ok\n"

  -- 6. Stage 3 Layer 3 Linear `Oneshot` + Typed `ReqChannel` Single-Owner Actor Service + Safe Shutdown!
  let stage3ActorSrc :=
    "shell module Stage3Actor exposing (main)\n\n" ++
    "import Std.Task\nimport Std.Oneshot\nimport Std.ReqChannel exposing (ReqReceiver)\n\nserveLoop : ReqReceiver String Int -> Int -> (ReqReceiver String Int, Int)\n" ++
    "partial serveLoop rx handled =\n" ++
    "  let (rx, reqOpt) = ReqChannel.accept rx\n" ++
    "  in case reqOpt\n" ++
    "    | Nothing -> (rx, handled)\n" ++
    "    | Just (reqStr, rep) ->\n" ++
    "      let ans = String.length &reqStr * 10 + 1\n" ++
    "          _ = Oneshot.send rep ans\n" ++
    "      in serveLoop rx (handled + 1)\n\n" ++
    "main : Console -> Console\n" ++
    "main c =\n" ++
    "  -- Part A: linear Oneshot across Task.spawn\n" ++
    "  let osLen = Task.scope (\\sc ->\n" ++
    "        let (osRep, osAw) = Oneshot.new ()\n" ++
    "            sc = Task.spawn sc osRep (\\rep -> Oneshot.send rep \"oneshot_ok\")\n" ++
    "            s = Oneshot.recv osAw\n" ++
    "        in (sc, String.length &s))\n" ++
    "      -- Part B: single-owner actor serving concurrent ReqChannel.call workers!\n" ++
    "      (sumAns, handledCnt) = Task.scope (\\sc ->\n" ++
    "        let (rtx1, rrx) = ReqChannel.new ()\n" ++
    "            rtx2 = ReqChannel.cloneSender &rtx1\n" ++
    "            (outRep1, outAw1) = Oneshot.new ()\n" ++
    "            (outRep2, outAw2) = Oneshot.new ()\n" ++
    "            sc = Task.spawn sc (rtx1, outRep1) (\\p ->\n" ++
    "              let (tx, rep) = p\n" ++
    "                  (tx, m1) = ReqChannel.call tx \"hi\"\n" ++
    "                  (tx, m2) = ReqChannel.call tx \"hello\"\n" ++
    "                  _ = ReqChannel.closeSender tx\n" ++
    "                  v1 = case m1\n" ++
    "                    | Just n -> n\n" ++
    "                    | Nothing -> -100\n" ++
    "                  v2 = case m2\n" ++
    "                    | Just n -> n\n" ++
    "                    | Nothing -> -100\n" ++
    "              in Oneshot.send rep (v1 + v2))\n" ++
    "            sc = Task.spawn sc (rtx2, outRep2) (\\p ->\n" ++
    "              let (tx, rep) = p\n" ++
    "                  (tx, m3) = ReqChannel.call tx \"abc\"\n" ++
    "                  _ = ReqChannel.closeSender tx\n" ++
    "                  v3 = case m3\n" ++
    "                    | Just n -> n\n" ++
    "                    | Nothing -> -100\n" ++
    "              in Oneshot.send rep v3)\n" ++
    "            (rrx, handled) = serveLoop rrx 0\n" ++
    "            _ = ReqChannel.closeReceiver rrx\n" ++
    "            a1 = Oneshot.recv outAw1\n" ++
    "            a2 = Oneshot.recv outAw2\n" ++
    "        in (sc, (a1 + a2, handled)))\n" ++
    "      -- Part C: server early closeReceiver wakes/rejects ReqChannel.call safely with Nothing & 0 leaks!\n" ++
    "      (stx, srx) = ReqChannel.new ()\n" ++
    "      _ = ReqChannel.closeReceiver srx\n" ++
    "      (stx, closedResp) = ReqChannel.call stx \"never_served_string_must_not_leak\"\n" ++
    "      _ = ReqChannel.closeSender stx\n" ++
    "      closedOk = case closedResp\n" ++
    "        | Nothing -> 1\n" ++
    "        | Just n -> n - n\n" ++
    "      c = Console.print c &(String.fromInt osLen)\n" ++
    "      c = Console.print c &(String.fromInt sumAns)\n" ++
    "      c = Console.print c &(String.fromInt handledCnt)\n" ++
    "  in Console.print c &(String.fromInt closedOk)\n"
  -- osLen=10; v1=21, v2=51, v3=31 => sumAns=103; handledCnt=3; closedOk=1
  runNativeCase tc "stage3_shell_oneshot_and_reqchannel_actor"
    [("Stage3Actor.xy", stage3ActorSrc)] []
    "10\n103\n3\n1\n"

  -- 6. Stage 2+3: Linear `SlotMap File` & `SlotMap (Sender String)` pools + `SlotMap.drain` with linear `Console` accumulator!
  let linearPoolSrc :=
    "shell module LinearSlotMapPool exposing (main)\n\n" ++
    "import Std.SlotMap\nimport Std.SecondaryMap\nimport Std.Channel exposing (Receiver)\n\nopenOrTrap : &String -> File\n" ++
    "partial openOrTrap path =\n" ++
    "  case File.openWrite path\n" ++
    "    | Ok f -> f\n" ++
    "    | Err _ ->\n" ++
    "      let _ = 1 / 0\n" ++
    "      in openOrTrap path\n\n" ++
    "drainAllRecv : Receiver String -> Int -> (Receiver String, Int)\n" ++
    "partial drainAllRecv rx acc =\n" ++
    "  let (rx, m) = Channel.recv rx\n" ++
    "  in case m\n" ++
    "    | Nothing -> (rx, acc)\n" ++
    "    | Just s -> drainAllRecv rx (acc + String.length &s)\n\n" ++
    "main : Console -> Console\n" ++
    "main c =\n" ++
    "  -- Part A: Pool of linear `File` handles stored in `SlotMap File`,\n" ++
    "  -- with early `SlotMap.remove`, read-only `SlotMap.get`, and `SlotMap.drain` threading linear `Console`.\n" ++
    "  let f1 = openOrTrap &\"out/stage2_lin_pool_1.txt\"\n" ++
    "      f2 = openOrTrap &\"out/stage2_lin_pool_2.txt\"\n" ++
    "      f3 = openOrTrap &\"out/stage2_lin_pool_3.txt\"\n" ++
    "      (pool, _id1) = SlotMap.insert (SlotMap.new ()) f1\n" ++
    "      (pool, id2) = SlotMap.insert pool f2\n" ++
    "      (pool, id3) = SlotMap.insert pool f3\n" ++
    "      -- Attach an affine `SecondaryMap File String` side table to the linear `SlotMap File`!\n" ++
    "      labels = SecondaryMap.new &pool\n" ++
    "      labels = SecondaryMap.set labels id3 \"file_three\"\n" ++
    "      label3Len = case SecondaryMap.get &labels id3\n" ++
    "        | Just lbl -> String.length lbl\n" ++
    "        | Nothing -> -1\n" ++
    "      hasId3 = case SlotMap.get &pool id3\n" ++
    "        | Just _ref -> 1\n" ++
    "        | Nothing -> 0\n" ++
    "      (pool, mbF2) = SlotMap.remove pool id2\n" ++
    "      removedOk = case mbF2\n" ++
    "        | Nothing -> 0\n" ++
    "        | Just f ->\n" ++
    "          let (f, _w) = File.write f &\"early\"\n" ++
    "              _ = File.close f\n" ++
    "          in 1\n" ++
    "      remLen = SlotMap.len &pool\n" ++
    "      c = SlotMap.drain pool c (\\con f ->\n" ++
    "        let (f, _w) = File.write f &\"drained\"\n" ++
    "            _ = File.close f\n" ++
    "        in Console.print con &\"closed\")\n" ++
    "      -- Part B: Pool of linear `Sender String` endpoints drained across a real channel!\n" ++
    "      (tx0, rx) = Channel.new ()\n" ++
    "      tx1 = Channel.cloneSender &tx0\n" ++
    "      tx2 = Channel.cloneSender &tx0\n" ++
    "      (txPool, _sid0) = SlotMap.insert (SlotMap.new ()) tx0\n" ++
    "      (txPool, sid1) = SlotMap.insert txPool tx1\n" ++
    "      (txPool, _sid2) = SlotMap.insert txPool tx2\n" ++
    "      (txPool, mbTx1) = SlotMap.remove txPool sid1\n" ++
    "      _ = case mbTx1\n" ++
    "        | Nothing -> ()\n" ++
    "        | Just s ->\n" ++
    "          let (s, _ok) = Channel.send s \"removed\"\n" ++
    "          in Channel.closeSender s\n" ++
    "      sentPooled = SlotMap.drain txPool 0 (\\cnt s ->\n" ++
    "        let (s, ok) = Channel.send s \"pooled\"\n" ++
    "            _ = Channel.closeSender s\n" ++
    "        in case ok\n" ++
    "          | True -> cnt + 1\n" ++
    "          | False -> cnt)\n" ++
    "      (rx, totalChars) = drainAllRecv rx 0\n" ++
    "      _ = Channel.closeReceiver rx\n" ++
    "      c = Console.print c &(String.fromInt hasId3)\n" ++
    "      c = Console.print c &(String.fromInt label3Len)\n" ++
    "      c = Console.print c &(String.fromInt removedOk)\n" ++
    "      c = Console.print c &(String.fromInt remLen)\n" ++
    "      c = Console.print c &(String.fromInt sentPooled)\n" ++
    "  in Console.print c &(String.fromInt totalChars)\n"
  -- 2 "closed" lines + hasId3=1, label3Len=10, removedOk=1, remLen=2, sentPooled=2, totalChars=7+6+6=19
  runNativeCase tc "stage2_shell_linear_slotmap_files_and_senders_pool"
    [("LinearSlotMapPool.xy", linearPoolSrc)] []
    "closed\nclosed\n1\n10\n1\n2\n2\n19\n"

  -- 7. `!token` linear threading sugar across `Console`, `File`, `Task.scope`, and `Channel`!
  let bangShellSrc :=
    "shell module BangShell exposing (main)\n\n" ++
    "import Std.Task\nimport Std.Channel\n\nmain : Console -> Console\n" ++
    "main c =\n" ++
    "  let path = \"out/bang_sugar_io.txt\"\n" ++
    "      Console.print !c &\"start\"\n" ++
    "      !c |> Console.print &\"pipe1\" |> Console.print &\"pipe2\"\n" ++
    "      _ = case File.openWrite &path\n" ++
    "        | Err _ -> ()\n" ++
    "        | Ok f ->\n" ++
    "          let _ = File.write !f &\"bang-ok\"\n" ++
    "          in let _ = File.close f in ()\n" ++
    "      msg = Task.scope (\\sc ->\n" ++
    "        let (tx, rx) = Channel.new ()\n" ++
    "            Task.spawn !sc tx (\\s ->\n" ++
    "              let _ = Channel.send !s \"from-worker\"\n" ++
    "              in Channel.closeSender s)\n" ++
    "            got = Channel.recv !rx\n" ++
    "            _ = Channel.closeReceiver rx\n" ++
    "            out = case got\n" ++
    "              | Just s -> s\n" ++
    "              | Nothing -> \"none\"\n" ++
    "        in (sc, out))\n" ++
    "      Console.print !c &msg\n" ++
    "      readOk = case File.openRead &path\n" ++
    "        | Err _ -> \"err\"\n" ++
    "        | Ok f ->\n" ++
    "          let r = File.readAll !f\n" ++
    "              _ = File.close f\n" ++
    "          in case r\n" ++
    "            | Ok txt -> txt\n" ++
    "            | Err _ -> \"err\"\n" ++
    "      Console.print !c &readOk\n" ++
    "  in c\n"
  runNativeCase tc "bang_token_shell_linear_io_and_scope"
    [("BangShell.xy", bangShellSrc)] []
    "start\npipe1\npipe2\nfrom-worker\nbang-ok\n"

  -- 8. Layer 3 `Console.readLine`: valid UTF-8, CRLF stripping, clean Eof, and InvalidUtf8 offset!
  let readLineSrc :=
    "shell module ReadLineShell exposing (main)\n\n" ++
    "printLineRes : Console -> Result IoError String -> Console\n" ++
    "printLineRes c res = case res\n" ++
    "  | Ok s -> Console.print c &s\n" ++
    "  | Err Eof -> Console.print c &(String.fromInt 0)\n" ++
    "  | Err (InvalidUtf8 off) -> Console.print c &(String.fromInt (-(off + 1)))\n" ++
    "  | Err _ -> Console.print c &(String.fromInt 999)\n\n" ++
    "main : Console -> Console\n" ++
    "main c =\n" ++
    "  let r1 = Console.readLine !c\n" ++
    "      printLineRes !c r1\n" ++
    "      r2 = Console.readLine !c\n" ++
    "      printLineRes !c r2\n" ++
    "      r3 = Console.readLine !c\n" ++
    "      printLineRes !c r3\n" ++
    "  in c\n"
  runNativeCaseWithStdin tc "v1_console_readline_valid_and_eof"
    [("ReadLineShell.xy", readLineSrc)] []
    ("hello world\nsecond line\r\n".toUTF8)
    "hello world\nsecond line\n0\n"
  runNativeCaseWithStdin tc "v1_console_readline_invalid_utf8"
    [("ReadLineShell.xy", readLineSrc)] []
    (ByteArray.mk #[0x41, 0xFF, 0x0A])
    "-2\n0\n0\n"

  -- 8b. Cooperative OS-level Cancellation (`CancelToken`) + `Process.runCancel` (timeout + group kill + live cancel)
  --     + `Console.readLineCancel` (normal read + pre-cancelled)!
  let cancelProcSrc :=
    "shell module CancelProcTest exposing (main)\n\n" ++
    "import Std.Task\nimport Std.Cancel\nimport Std.Process\nimport Std.Time\n\nmain : Console -> Console\n" ++
    "main c =\n" ++
    "  let (trA, tkA) = Cancel.new ()\n" ++
    "      tkA2 = Cancel.cloneToken &tkA\n" ++
    "      okInit = not (Cancel.isCancelled &tkA) && not (Cancel.isCancelled &tkA2)\n" ++
    "      _ = Cancel.closeTrigger trA\n" ++
    "      okUnfired = not (Cancel.isCancelled &tkA) && not (Cancel.isCancelled &tkA2)\n" ++
    "      _ = Cancel.closeToken tkA\n" ++
    "      _ = Cancel.closeToken tkA2\n" ++
    "      (trB, tkB) = Cancel.new ()\n" ++
    "      okEcho = case Process.runCancel &\"echo\" &[\"hello_cancel\"] &tkB 1000\n" ++
    "        | Ok (code, out, _err) -> (code == 0) && (out == \"hello_cancel\\n\")\n" ++
    "        | Err _ -> False\n" ++
    "      t0 = Time.monotonicMs ()\n" ++
    "      okBgTimeout = case Process.runCancel &\"sh\" &[\"-c\", \"sleep 4 & echo started\"] &tkB 60\n" ++
    "        | Err TimedOut -> True\n" ++
    "        | _ -> False\n" ++
    "      bgMs = Time.monotonicMs () - t0\n" ++
    "      okBgFast = bgMs < 1500\n" ++
    "      _ = Cancel.closeTrigger trB\n" ++
    "      _ = Cancel.closeToken tkB\n" ++
    "      (trC, tkC) = Cancel.new ()\n" ++
    "      tkCRef = &tkC\n" ++
    "      t1 = Time.monotonicMs ()\n" ++
    "      okLiveCancel = Task.scopeWith trC (\\sc trIn ->\n" ++
    "        let sc = Task.spawn sc trIn (\\tr ->\n" ++
    "              let _ = Time.sleepMs 30\n" ++
    "              in Cancel.trigger tr)\n" ++
    "            res = Process.runCancel &\"sh\" &[\"-c\", \"sleep 5\"] tkCRef (-1)\n" ++
    "            ok = case res\n" ++
    "              | Err Cancelled -> True\n" ++
    "              | _ -> False\n" ++
    "        in (sc, ok))\n" ++
    "      cancelMs = Time.monotonicMs () - t1\n" ++
    "      okPreCancelled = Cancel.isCancelled &tkC && (case Process.runCancel &\"echo\" &[\"never\"] &tkC 1000\n" ++
    "        | Err Cancelled -> True\n" ++
    "        | _ -> False)\n" ++
    "      _ = Cancel.closeToken tkC\n" ++
    "      (trD, tkD) = Cancel.new ()\n" ++
    "      (c, lr1) = Console.readLineCancel c &tkD 1000\n" ++
    "      okLine1 = case lr1\n" ++
    "        | Ok s -> s == \"line_one\"\n" ++
    "        | Err _ -> False\n" ++
    "      _ = Cancel.trigger trD\n" ++
    "      (c, lr2) = Console.readLineCancel c &tkD 1000\n" ++
    "      okPreLine = case lr2\n" ++
    "        | Err Cancelled -> True\n" ++
    "        | _ -> False\n" ++
    "      _ = Cancel.closeToken tkD\n" ++
    "  in case okInit && okUnfired && okEcho && okBgTimeout && okBgFast && okLiveCancel && (cancelMs < 1500) && okPreCancelled && okLine1 && okPreLine\n" ++
    "    | True -> Console.print c &\"cancel_proc_ok\"\n" ++
    "    | False -> Console.print c &\"cancel_proc_bad\"\n"
  runNativeCaseWithStdin tc "stage3_cancel_token_process_and_readline"
    [("CancelProcTest.xy", cancelProcSrc)] []
    ("line_one\nline_two\n".toUTF8)
    "cancel_proc_ok\n"

  -- 8c. Live open-pipe `Console.readLineCancel` timeout + mid-read `Cancel.trigger` inside `Task.scope` (-O3 & ASan+UBSan)!
  let cancelStdinSrc :=
    "shell module CancelStdinPipe exposing (main)\n\n" ++
    "import Std.Task\nimport Std.Cancel\nimport Std.Time\n\nmain : Console -> Console\n" ++
    "main c =\n" ++
    "  let (tr, tk) = Cancel.new ()\n" ++
    "      tkRef = &tk\n" ++
    "      t0 = Time.monotonicMs ()\n" ++
    "      (c, rTo) = Console.readLineCancel c tkRef 25\n" ++
    "      okTo = case rTo\n" ++
    "        | Err TimedOut -> True\n" ++
    "        | _ -> False\n" ++
    "      (c, okCan) = Task.scopeWith (c, tr) (\\sc (c, tr) ->\n" ++
    "        let sc = Task.spawn sc tr (\\t ->\n" ++
    "              let _ = Time.sleepMs 25\n" ++
    "              in Cancel.trigger t)\n" ++
    "            (c, rCan) = Console.readLineCancel c tkRef (-1)\n" ++
    "            ok = case rCan\n" ++
    "              | Err Cancelled -> True\n" ++
    "              | _ -> False\n" ++
    "        in (sc, (c, ok)))\n" ++
    "      elapsed = Time.monotonicMs () - t0\n" ++
    "      _ = Cancel.closeToken tk\n" ++
    "  in case okTo && okCan && (elapsed < 1000)\n" ++
    "    | True -> Console.print c &\"cancel_stdin_pipe_ok\"\n" ++
    "    | False -> Console.print c &\"cancel_stdin_pipe_bad\"\n"
  do
    let prog <-
      match compileModulesToCore [("CancelStdinPipe.xy", cancelStdinSrc)] with
      | .ok p => pure p
      | .error e =>
        throw <| IO.userError s!"FAIL [stage3_cancel_stdin_pipe]: compile error at {e.file}:{e.span.startPos.line}:{e.span.startPos.col}: {e.message}"
    let outDir : System.FilePath := "out/m3_native"
    IO.FS.createDirAll outDir
    let llPath := outDir / "stage3_cancel_stdin_pipe.ll"
    let ll <-
      match emitLlvmModule prog true with
      | .ok s => pure s
      | .error err => throw <| IO.userError s!"FAIL [stage3_cancel_stdin_pipe]: emitLlvmModule failed: {err}"
    IO.FS.writeFile llPath ll
    match <- verifyLlvmIr tc llPath with
    | .ok () => pure ()
    | .error err => throw <| IO.userError s!"FAIL [stage3_cancel_stdin_pipe]: opt verify failed:\n{err}"
    for (modeName, flags) in ([ ("O3", #["-O3"]), ("asan", #["-O1", "-g", "-fsanitize=address,undefined", "-fno-omit-frame-pointer"]) ] : List (String × Array String)) do
      let binPath := outDir / s!"stage3_cancel_stdin_pipe_{modeName}"
      match <- compileLlvmIr tc llPath ["runtime/xylem_rt.c"] binPath flags with
      | .ok () => pure ()
      | .error err => throw <| IO.userError s!"FAIL [stage3_cancel_stdin_pipe/{modeName}]: clang failed:\n{err}"
      let child <- IO.Process.spawn {
        cmd := binPath.toString
        args := #[]
        env := leakEnv
        stdin := .piped
        stdout := .piped
        stderr := .piped
      }
      -- Keep `child.stdin` open while child runs so stdin genuinely blocks until timed out & cancelled!
      let stdoutStr <- child.stdout.readToEnd
      let stderrStr <- child.stderr.readToEnd
      let ec <- child.wait
      let _ := child.stdin
      if ec != 0 || stdoutStr != "cancel_stdin_pipe_ok\n" then
        throw <| IO.userError s!"FAIL [stage3_cancel_stdin_pipe/{modeName}]: exit={ec} stdout=`{stdoutStr}` stderr=`{stderrStr}`"

  -- 8d. Stage 9 Block 1: `Trap.catchPure` (leak-free recovery across overflow/div0/OOB/assert + Par inline),
  --     `CrashSnapshot` (normal close 0 leaks + fatal trap atomic flush), `File.{rename,sync,size,readChunk,chmod,lock,unlock}`,
  --     `Signal` (real SIGINT capture), and `Os.randomBytes`!
  let trapCoreSrc :=
    "core module PureStep exposing (AppState(..), step)\n\n" ++
    "import Std.Par\n\nrecord AppState = { label : String, nums : Array Int }\n\n" ++
    "step : &AppState -> Int -> String\n" ++
    "step st mode =\n" ++
    "  let tmp1 = String.append (copy st.label) \"_working\"\n" ++
    "      tmpArr = [10, 20, 30, 40]\n" ++
    "      tmpArrRef = &tmpArr\n" ++
    "      tmp1Ref = &tmp1\n" ++
    "      (pA, pB) = Par.join (\\_ -> Array.length tmpArrRef) (\\_ -> String.length tmp1Ref)\n" ++
    "      mapped = Par.map st.nums (\\n -> copy n * 2)\n" ++
    "  in case\n" ++
    "    | mode == 0 -> String.append tmp1 (String.fromInt (pA + pB + Array.length &mapped))\n" ++
    "    | mode == 1 -> String.fromInt (Int.maxValue + 1)\n" ++
    "    | mode == 2 -> String.fromInt (100 / 0)\n" ++
    "    | mode == 3 -> String.fromInt (copy (Array.get &tmpArr 99))\n" ++
    "    | otherwise ->\n" ++
    "      let () = assert False\n" ++
    "      in tmp1\n"
  let trapShellSrc :=
    "shell module TrapRecoveryMain exposing (main)\n" ++
    "import Std.Trap exposing (TrapError(..))\nimport Std.CrashSnapshot\nimport PureStep\n\n" ++
    "isTrapErr : Result TrapError String -> Bool\n" ++
    "isTrapErr r = case r\n" ++
    "  | Err (TrapError msg) -> String.length &msg > 0\n" ++
    "  | Ok _ -> False\n\n" ++
    "main : Console -> Console\n" ++
    "main c =\n" ++
    "  let st = PureStep.AppState { label = \"intact\", nums = [1, 2, 3] }\n" ++
    "      r0 = Trap.catchPure &st (\\s -> PureStep.step s 0)\n" ++
    "      r1 = Trap.catchPure &st (\\s -> PureStep.step s 1)\n" ++
    "      r2 = Trap.catchPure &st (\\s -> PureStep.step s 2)\n" ++
    "      r3 = Trap.catchPure &st (\\s -> PureStep.step s 3)\n" ++
    "      r4 = Trap.catchPure &st (\\s -> PureStep.step s 4)\n" ++
    "      ok0 = case r0\n" ++
    "        | Ok out -> out == \"intact_working21\"\n" ++
    "        | Err _ -> False\n" ++
    "      okTraps = isTrapErr r1 && isTrapErr r2 && isTrapErr r3 && isTrapErr r4\n" ++
    "      okIntact = (copy &st.label == \"intact\") && (Array.length &st.nums == 3)\n" ++
    "      -- Also test clean CrashSnapshot open/commit/close (0 leaks, no recovery file created!)\n" ++
    "      okSnapClean = case CrashSnapshot.open &\"out/stage9_clean_snap.bin\"\n" ++
    "        | Err _ -> False\n" ++
    "        | Ok snap ->\n" ++
    "          let _ = CrashSnapshot.commit &snap &[65u8, 66u8, 67u8]\n" ++
    "              _ = CrashSnapshot.close snap\n" ++
    "          in not (File.exists &\"out/stage9_clean_snap.bin\")\n" ++
    "  in case ok0 && okTraps && okIntact && okSnapClean\n" ++
    "    | True -> Console.print c &\"trap_catch_pure_ok\"\n" ++
    "    | False -> Console.print c &\"trap_catch_pure_bad\"\n"
  runNativeCase tc "stage9_trap_catch_pure_and_clean_snapshot"
    [("PureStep.xy", trapCoreSrc), ("TrapRecoveryMain.xy", trapShellSrc)] []
    "trap_catch_pure_ok\n"

  -- Fatal CrashSnapshot flush test: open snapshot, commit v1 then v2, trigger fatal trap -> verify v2 on disk!
  let fatalSnapPath : System.FilePath := "out/stage9_fatal_snap.bin"
  if <- fatalSnapPath.pathExists then IO.FS.removeFile fatalSnapPath
  let fatalSnapSrc :=
    "shell module FatalSnapMain exposing (main)\n\n" ++
    "import Std.CrashSnapshot\n\nmain : Console -> Console\n" ++
    "main c =\n" ++
    "  case CrashSnapshot.open &\"out/stage9_fatal_snap.bin\"\n" ++
    "    | Err _ -> Console.print c &\"open_err\"\n" ++
    "    | Ok snap ->\n" ++
    "      let _ = CrashSnapshot.commit &snap &[118u8, 49u8]\n" ++
    "          _ = CrashSnapshot.commit &snap &[115u8, 110u8, 97u8, 112u8, 95u8, 118u8, 50u8]\n" ++
    "          () = assert False\n" ++
    "          _ = CrashSnapshot.close snap\n" ++
    "      in c\n"
  do
    let prog <-
      match compileModulesToCore [("FatalSnapMain.xy", fatalSnapSrc)] with
      | .ok p => pure p
      | .error e => throw <| IO.userError s!"FAIL [stage9_fatal_snap]: compile error: {e.message}"
    let outDir : System.FilePath := "out/m3_native"
    IO.FS.createDirAll outDir
    let llPath := outDir / "stage9_fatal_snap.ll"
    let ll <- match emitLlvmModule prog true with | .ok s => pure s | .error err => throw <| IO.userError err
    IO.FS.writeFile llPath ll
    match <- verifyLlvmIr tc llPath with | .ok () => pure () | .error err => throw <| IO.userError err
    let binPath := outDir / "stage9_fatal_snap_O3"
    match <- compileLlvmIr tc llPath ["runtime/xylem_rt.c"] binPath #["-O3"] with
    | .ok () => pure ()
    | .error err => throw <| IO.userError err
    let res <- IO.Process.output { cmd := binPath.toString, args := #[] }
    if res.exitCode == 0 || !containsSubstr res.stderr "xylem trap" then
      throw <| IO.userError s!"FAIL [stage9_fatal_snap]: expected fatal trap, got exit={res.exitCode} stderr=`{res.stderr}`"
    let savedBytes <- IO.FS.readFile fatalSnapPath
    if savedBytes != "snap_v2" then
      throw <| IO.userError s!"FAIL [stage9_fatal_snap]: expected `snap_v2` on disk, got `{savedBytes}`"
    IO.FS.removeFile fatalSnapPath

  -- Files (rename, sync, size, readChunk, chmod, lock/unlock), Signal (real SIGINT), and Os.randomBytes!
  let filesSigRandSrc :=
    "shell module FilesSigRand exposing (main)\n\n" ++
    "import Std.Process\nimport Std.Signal\nimport Std.Os\n\nrunChecks : Unit -> Result IoError Bool\n" ++
    "runChecks () =\n" ++
    "  let tmpP = \"out/stage9_fs_tmp.dat\"\n" ++
    "      dstP = \"out/stage9_fs_dst.dat\"\n" ++
    "      f = try File.openWrite &tmpP\n" ++
    "      defer File.close f\n" ++
    "      () = try File.lock !f\n" ++
    "      () = try File.write !f &\"abcdefghij\"\n" ++
    "      () = try File.sync !f\n" ++
    "      () = try File.unlock !f\n" ++
    "      () = try File.close f\n" ++
    "      () = try File.chmod &tmpP 384\n" ++
    "      () = try File.rename &tmpP &dstP\n" ++
    "      sz = try File.size &dstP\n" ++
    "      rf = try File.openRead &dstP\n" ++
    "      defer File.close rf\n" ++
    "      c1 = try File.readChunk !rf 4\n" ++
    "      c2 = try File.readChunk !rf 4\n" ++
    "      c3 = try File.readChunk !rf 10\n" ++
    "      c4 = try File.readChunk !rf 10\n" ++
    "      () = try File.close rf\n" ++
    "      () = try File.remove &dstP\n" ++
    "      okChunks = (sz == 10) && (Array.length &c1 == 4) && (Array.length &c2 == 4)\n" ++
    "              && (Array.length &c3 == 2) && (Array.length &c4 == 0)\n" ++
    "              && (copy (Array.get &c1 0) == 97u8) && (copy (Array.get &c3 1) == 106u8)\n" ++
    "      r1 = try Os.randomBytes 32\n" ++
    "      r2 = try Os.randomBytes 32\n" ++
    "      okRand = (Array.length &r1 == 32) && (Array.length &r2 == 32) && (r1 != r2)\n" ++
    "            && (case Os.randomBytes (-1)\n" ++
    "                  | Err (OsError _) -> True\n" ++
    "                  | _ -> False)\n" ++
    "      _ = Signal.installInterrupt ()\n" ++
    "      sigBefore = Signal.wasInterrupted ()\n" ++
    "      _ = Process.run &\"sh\" &[\"-c\", \"kill -INT $PPID\"]\n" ++
    "      sigAfter = Signal.wasInterrupted ()\n" ++
    "      _ = Signal.clearInterrupt ()\n" ++
    "      sigCleared = Signal.wasInterrupted ()\n" ++
    "      okSig = (not sigBefore) && sigAfter && (not sigCleared)\n" ++
    "  in Ok (okChunks && okRand && okSig)\n\n" ++
    "main : Console -> Console\n" ++
    "main c =\n" ++
    "  case runChecks ()\n" ++
    "    | Ok True -> Console.print c &\"files_sig_rand_ok\"\n" ++
    "    | Ok False -> Console.print c &\"files_sig_rand_false\"\n" ++
    "    | Err e -> Console.print c &(IoError.debug &e)\n"
  runNativeCase tc "stage9_files_signals_and_os_random"
    [("FilesSigRand.xy", filesSigRandSrc)] []
    "files_sig_rand_ok\n"

  -- 8e. Stage 9 Block 2: `Process.runBytes` (cwd/env/stdin/raw non-UTF-8 bytes/group-kill timeout)
  --     and linear two-way piped `Process.spawn` (writeStdin/closeStdin/readStdout/readStderr/kill/waitCancel/close).
  let procBlock2Src :=
    "shell module ProcBlock2 exposing (main)\n" ++
    "import Std.Cancel exposing (CancelToken)\nimport Std.Process exposing (Child)\nimport Std.Time\nimport Std.String\n\n" ++
    "drainOutLoop : &Child -> &CancelToken -> Array Byte -> Int -> Result IoError (Array Byte)\n" ++
    "drainOutLoop ch tok acc rem decreases rem =\n" ++
    "  case rem <= 0\n" ++
    "    | True -> Ok acc\n" ++
    "    | False ->\n" ++
    "      let chunk = try Process.readStdout ch 64 tok 2000\n" ++
    "      in case Array.length &chunk == 0\n" ++
    "        | True -> Ok acc\n" ++
    "        | False -> drainOutLoop ch tok (Array.append acc chunk) (rem - 1)\n\n" ++
    "runAll : Unit -> Result IoError Bool\n" ++
    "runAll () =\n" ++
    "  let (trig, tok) = Cancel.new ()\n" ++
    "      defer Cancel.closeTrigger trig\n" ++
    "      defer Cancel.closeToken tok\n" ++
    "      envPairs = [(\"XY_B2_KEY\", \"hello_env\"), (\"XY_B2_DUP\", \"first\"), (\"XY_B2_DUP\", \"second\")]\n" ++
    "      inBytes = [105u8, 110u8, 95u8, 111u8, 107u8]\n" ++
    "      (c1, out1, err1) = try Process.runBytes &\"sh\" &[\"-c\", \"pwd; printf '%s|%s|' \\\"$XY_B2_KEY\\\" \\\"$XY_B2_DUP\\\"; cat; printf '\\\\377\\\\376\\\\000'; printf '\\\\377err' >&2\"] &\"/tmp\" &envPairs &inBytes &tok 5000\n" ++
    "      n1 = Array.length &out1\n" ++
    "      okPrefix = case n1 > 3\n" ++
    "        | False -> False\n" ++
    "        | True ->\n" ++
    "          let pre = Slice.toArray (Array.slice &out1 0 (n1 - 3))\n" ++
    "          in case String.fromUtf8 pre\n" ++
    "            | Ok txt -> String.contains &txt &\"/tmp\" && String.contains &txt &\"hello_env|second|in_ok\"\n" ++
    "            | Err _ -> False\n" ++
    "      ok1 = (c1 == 0) && okPrefix\n" ++
    "         && (copy (Array.get &out1 (n1 - 3)) == 255u8)\n" ++
    "         && (copy (Array.get &out1 (n1 - 2)) == 254u8)\n" ++
    "         && (copy (Array.get &out1 (n1 - 1)) == 0u8)\n" ++
    "         && (Array.length &err1 == 4)\n" ++
    "         && (copy (Array.get &err1 0) == 255u8)\n" ++
    "      t0 = Time.monotonicMs ()\n" ++
    "      bgRes = Process.runBytes &\"sh\" &[\"-c\", \"sleep 4 & echo started\"] &\"\" &[] &[] &tok 150\n" ++
    "      elapsed = Time.monotonicMs () - t0\n" ++
    "      okBg = (elapsed < 1000) && (case bgRes\n" ++
    "        | Err TimedOut -> True\n" ++
    "        | _ -> False)\n" ++
    "      ch = try Process.spawn &\"sh\" &[\"-c\", \"read line; echo \\\"got:$line\\\"; echo \\\"err:$line\\\" >&2; exit 7\"] &\"\" &[]\n" ++
    "      defer Process.close ch\n" ++
    "      nw = try Process.writeStdin &ch &[112u8, 105u8, 110u8, 103u8, 10u8]\n" ++
    "      _ = Process.closeStdin &ch\n" ++
    "      sout = try drainOutLoop &ch &tok [] 16\n" ++
    "      serr = try Process.readStderr &ch 64 &tok 2000\n" ++
    "      ec = try Process.waitCancel &ch &tok 2000\n" ++
    "      ecClose = Process.close ch\n" ++
    "      okPipe = (nw == 5) && (ec == 7) && (ecClose == 7)\n" ++
    "            && (case String.fromUtf8 sout\n" ++
    "                  | Ok s -> s == \"got:ping\\n\"\n" ++
    "                  | Err _ -> False)\n" ++
    "            && (case String.fromUtf8 serr\n" ++
    "                  | Ok s -> s == \"err:ping\\n\"\n" ++
    "                  | Err _ -> False)\n" ++
    "      ch2 = try Process.spawn &\"sh\" &[\"-c\", \"sleep 10 & sleep 10\"] &\"\" &[]\n" ++
    "      defer Process.close ch2\n" ++
    "      wTimeout = case Process.waitCancel &ch2 &tok 60\n" ++
    "        | Err TimedOut -> True\n" ++
    "        | _ -> False\n" ++
    "      () = try Process.kill &ch2\n" ++
    "      ec2 = try Process.waitCancel &ch2 &tok 2000\n" ++
    "      _ = Process.close ch2\n" ++
    "      okKill = wTimeout && (ec2 == 137)\n" ++
    "      okBadCwd = case Process.spawn &\"true\" &[] &\"/nonexistent_xylem_dir_xyz\" &[]\n" ++
    "        | Err NotFound -> True\n" ++
    "        | Err _ -> False\n" ++
    "        | Ok badCh ->\n" ++
    "          let _ = Process.close badCh\n" ++
    "          in False\n" ++
    "      _ = Cancel.closeToken tok\n" ++
    "      _ = Cancel.closeTrigger trig\n" ++
    "  in Ok (ok1 && okBg && okPipe && okKill && okBadCwd)\n\n" ++
    "main : Console -> Console\n" ++
    "main c =\n" ++
    "  case runAll ()\n" ++
    "    | Ok True -> Console.print c &\"proc_block2_ok\"\n" ++
    "    | Ok False -> Console.print c &\"proc_block2_false\"\n" ++
    "    | Err e -> Console.print c &(IoError.debug &e)\n"
  let stdStrSrcB2 <- IO.FS.readFile "std/Std/String.xy"
  runNativeCase tc "stage9_process_run_bytes_and_two_way_spawn"
    [("std/Std/String.xy", stdStrSrcB2), ("ProcBlock2.xy", procBlock2Src)] []
    "proc_block2_ok\n"

  -- 8f. Stage 9 OS conveniences: `Dir.cwd`, `File.isDir`, `File.stat` (file/dir/symlink + `FileStat.debug`),
  --     `File.seek` (forward/backward/negative EINVAL), and `Env.all`.
  let osExtraSrc :=
    "shell module OsExtra exposing (main)\n" ++
    "import Std.Process\nimport Std.Dir\nimport Std.Env\nimport Std.String\n\n" ++
    "hasEnvKey : &Array (String, String) -> &String -> Int -> Int -> Bool\n" ++
    "hasEnvKey pairs key i rem decreases rem =\n" ++
    "  case rem <= 0\n" ++
    "    | True -> False\n" ++
    "    | False ->\n" ++
    "      let (k, _v) = copy (Array.get pairs i)\n" ++
    "      in case k == copy key\n" ++
    "        | True -> True\n" ++
    "        | False -> hasEnvKey pairs key (i + 1) (rem - 1)\n\n" ++
    "runChecks : Unit -> Result IoError Bool\n" ++
    "runChecks () =\n" ++
    "  let cwd = try Dir.cwd ()\n" ++
    "      okCwd = String.length &cwd > 0 && File.isDir &cwd && not (File.isDir &\"/nonexistent_xy_dir_999\")\n" ++
    "      p = \"out/stage9_os_seek.dat\"\n" ++
    "      sym = \"out/stage9_os_link.dat\"\n" ++
    "      fw = try File.openWrite &p\n" ++
    "      defer File.close fw\n" ++
    "      () = try File.write !fw &\"0123456789\"\n" ++
    "      () = try File.close fw\n" ++
    "      _ = Process.run &\"ln\" &[\"-sf\", \"stage9_os_seek.dat\", copy &sym]\n" ++
    "      stF = try File.stat &p\n" ++
    "      stD = try File.stat &\"out\"\n" ++
    "      stL = try File.stat &sym\n" ++
    "      okStat = stF.isFile && (not stF.isDir) && (not stF.isSymlink) && (stF.size == 10) && (stF.mtimeMs > 1000000000000)\n" ++
    "            && (not stD.isFile) && stD.isDir && (not stD.isSymlink)\n" ++
    "            && stL.isFile && stL.isSymlink && (stL.size == 10)\n" ++
    "            && (String.contains &(FileStat.debug &stF) &\"size = 10\")\n" ++
    "            && (not (File.isDir &p))\n" ++
    "      fr = try File.openRead &p\n" ++
    "      defer File.close fr\n" ++
    "      pos1 = try File.seek !fr 6\n" ++
    "      tail = try File.readChunk !fr 10\n" ++
    "      pos2 = try File.seek !fr 2\n" ++
    "      mid = try File.readChunk !fr 3\n" ++
    "      badSeekRes = File.seek !fr (-1)\n" ++
    "      badSeek = case badSeekRes\n" ++
    "        | Err (OsError _) -> True\n" ++
    "        | _ -> False\n" ++
    "      () = try File.close fr\n" ++
    "      () = try File.remove &sym\n" ++
    "      () = try File.remove &p\n" ++
    "      okTail = case String.fromUtf8 tail\n" ++
    "        | Ok s -> s == \"6789\"\n" ++
    "        | Err _ -> False\n" ++
    "      okMid = case String.fromUtf8 mid\n" ++
    "        | Ok s -> s == \"234\"\n" ++
    "        | Err _ -> False\n" ++
    "      okSeek = (pos1 == 6) && (pos2 == 2) && badSeek && okTail && okMid\n" ++
    "      envPairs = try Env.all ()\n" ++
    "      okEnv = Array.length &envPairs > 0 && hasEnvKey &envPairs &\"PATH\" 0 (Array.length &envPairs)\n" ++
    "  in Ok (okCwd && okStat && okSeek && okEnv)\n\n" ++
    "main : Console -> Console\n" ++
    "main c =\n" ++
    "  case runChecks ()\n" ++
    "    | Ok True -> Console.print c &\"os_extra_ok\"\n" ++
    "    | Ok False -> Console.print c &\"os_extra_false\"\n" ++
    "    | Err e -> Console.print c &(IoError.debug &e)\n"
  runNativeCase tc "stage9_os_cwd_stat_seek_env_all"
    [("std/Std/String.xy", stdStrSrcB2), ("OsExtra.xy", osExtraSrc)] []
    "os_extra_ok\n"

  -- 9. Layer 4 FFI with Int32, UInt32, UInt64, Float32 + Float32 NaN boundary trap!
  let fixedFfiShimPath : System.FilePath := "out/v1_fixed_ffi_shim.c"
  let fixedFfiShimSrc :=
    "#include <math.h>\n" ++
    "#include <stdint.h>\n" ++
    "int32_t xy_c_i32_add(int32_t a, int32_t b) { return a + b; }\n" ++
    "uint32_t xy_c_u32_mul(uint32_t a, uint32_t b) { return a * b; }\n" ++
    "uint64_t xy_c_u64_xor(uint64_t a, uint64_t b) { return a ^ b; }\n" ++
    "float xy_c_f32_scale(float x, float s) { return x * s; }\n" ++
    "float xy_c_ret_nan_f32(int64_t _x) { return NAN; }\n"
  IO.FS.writeFile fixedFfiShimPath fixedFfiShimSrc
  let fixedFfiMod :=
    "ffi module Ffi.Fixed exposing (i32Add, u32Mul, u64Xor, f32Scale, retNanF32)\n\n" ++
    "foreign i32Add \"xy_c_i32_add\" : Int32 -> Int32 -> Int32\n" ++
    "foreign u32Mul \"xy_c_u32_mul\" : UInt32 -> UInt32 -> UInt32\n" ++
    "foreign u64Xor \"xy_c_u64_xor\" : UInt64 -> UInt64 -> UInt64\n" ++
    "foreign f32Scale \"xy_c_f32_scale\" : Float32 -> Float32 -> Float32\n" ++
    "foreign retNanF32 \"xy_c_ret_nan_f32\" : Int -> Float32\n"
  let fixedFfiShell :=
    "shell module Main exposing (main)\n" ++
    "import Ffi.Fixed\n\n" ++
    "i32 : Int -> Int32\n" ++
    "i32 n = case Int32.fromInt n\n" ++
    "  | Just x -> x\n" ++
    "  | Nothing -> Int32.minValue\n\n" ++
    "u32 : Int -> UInt32\n" ++
    "u32 n = case UInt32.fromInt n\n" ++
    "  | Just x -> x\n" ++
    "  | Nothing -> UInt32.minValue\n\n" ++
    "main : Console -> Console\n" ++
    "main c =\n" ++
    "  let a = i32 (-10)\n" ++
    "      b = i32 52\n" ++
    "      Console.print !c &(String.fromInt (Int32.toInt (Fixed.i32Add a b)))\n" ++
    "      u1 = u32 6\n" ++
    "      u2 = u32 7\n" ++
    "      Console.print !c &(String.fromInt (UInt32.toInt (Fixed.u32Mul u1 u2)))\n" ++
    "      k1 = UInt64.wrappingFromInt 0xF0\n" ++
    "      k2 = UInt64.wrappingFromInt 0x0F\n" ++
    "      Console.print !c &(String.fromInt (UInt64.wrappingToInt (Fixed.u64Xor k1 k2)))\n" ++
    "      f = Fixed.f32Scale (Float32.fromInt 3) (Float32.fromInt 4)\n" ++
    "      fi = case Float32.toInt f\n" ++
    "        | Just n -> n\n" ++
    "        | Nothing -> -1\n" ++
    "      Console.print !c &(String.fromInt fi)\n" ++
    "  in c\n"
  runNativeCase tc "v1_ffi_fixed_width_and_float32"
    [("FfiFixed.xy", fixedFfiMod), ("Main.xy", fixedFfiShell)]
    [fixedFfiShimPath]
    "42\n42\n255\n12\n"
  -- Verify FFI Float32 NaN return traps deterministically at the FFI boundary!
  let f32NanTrapShell :=
    "shell module Main exposing (main)\nimport Ffi.Fixed\n\n" ++
    "main : Console -> Console\n" ++
    "main c =\n" ++
    "  let _x = Fixed.retNanF32 0\n" ++
    "  in Console.print c &(String.fromInt 0)\n"
  let progF32Nan <-
    match compileModulesToCore [("FfiFixed.xy", fixedFfiMod), ("Main.xy", f32NanTrapShell)] with
    | .ok p => pure p
    | .error e => throw <| IO.userError s!"FAIL [v1_ffi_f32_nan_traps]: compile error: {e.message}"
  let llF32NanPath : System.FilePath := "out/m3_native/v1_ffi_f32_nan_traps.ll"
  let llF32Nan <-
    match emitLlvmModule progF32Nan true with
    | .ok s => pure s
    | .error err => throw <| IO.userError s!"FAIL [v1_ffi_f32_nan_traps]: emitLlvmModule failed: {err}"
  IO.FS.writeFile llF32NanPath llF32Nan
  match <- verifyLlvmIr tc llF32NanPath with
  | .ok () => pure ()
  | .error err => throw <| IO.userError s!"FAIL [v1_ffi_f32_nan_traps]: opt verify failed:\n{err}"
  let binF32NanPath : System.FilePath := "out/m3_native/v1_ffi_f32_nan_traps_O3"
  match <- compileLlvmIr tc llF32NanPath [("runtime/xylem_rt.c" : System.FilePath), fixedFfiShimPath] binF32NanPath #["-O3"] with
  | .ok () => pure ()
  | .error err => throw <| IO.userError s!"FAIL [v1_ffi_f32_nan_traps]: clang failed:\n{err}"
  let f32NanOut <- IO.Process.output { cmd := binF32NanPath.toString, args := #[], env := leakEnv }
  if f32NanOut.exitCode == 0 || !containsSubstr f32NanOut.stderr "non-finite float" then
    throw <| IO.userError s!"FAIL [v1_ffi_f32_nan_traps]: expected trap `non-finite float`, got exit={f32NanOut.exitCode} stderr=`{f32NanOut.stderr}`"

  -- 10. Stage 6 Layer 4 FFI: decoupled 2-field C struct views (`&Array Vertex`, `Slice Vertex`, `StrSlice`,
  -- empty buffer 16B-aligned non-null sentinel), uniquely owned `Array T` in-place fill (`void` & `(Array Byte, Int)`),
  -- and boundary NaN validation trap!
  let s6FfiShimPath : System.FilePath := "out/stage6_ffi_views_shim.c"
  let s6FfiShimSrc :=
    "#include <math.h>\n" ++
    "#include <stddef.h>\n" ++
    "#include <stdint.h>\n" ++
    "typedef float xy_vec2 __attribute__((ext_vector_type(2)));\n" ++
    "typedef float xy_vec3 __attribute__((ext_vector_type(3)));\n" ++
    "typedef struct { xy_vec3 pos; xy_vec2 uv; uint32_t color; } CVertex;\n" ++
    "typedef struct { const CVertex *ptr; int64_t len; } XyVertexView;\n" ++
    "typedef struct { const int64_t *ptr; int64_t len; } XyIntView;\n" ++
    "typedef struct { const uint8_t *ptr; int64_t len; } XyStrView;\n" ++
    "typedef struct { double *ptr; int64_t len; } XyMutFloatView;\n" ++
    "typedef struct { uint8_t *ptr; int64_t len; } XyMutByteView;\n" ++
    "int64_t xy_s6_sum_verts(XyVertexView v) {\n" ++
    "  if (sizeof(CVertex) != 32 || offsetof(CVertex, uv) != 16 || offsetof(CVertex, color) != 24) return -999;\n" ++
    "  if (!v.ptr) return -888;\n" ++
    "  int64_t acc = 0;\n" ++
    "  for (int64_t i = 0; i < v.len; i++) {\n" ++
    "    acc += (int64_t)v.ptr[i].pos[0] + (int64_t)v.ptr[i].pos[2] + (int64_t)v.ptr[i].uv[1] + (int64_t)v.ptr[i].color;\n" ++
    "  }\n" ++
    "  return acc;\n" ++
    "}\n" ++
    "int64_t xy_s6_sum_verts_sl(XyVertexView v) { return xy_s6_sum_verts(v); }\n" ++
    "int64_t xy_s6_check_empty(XyIntView v) {\n" ++
    "  if (v.ptr == NULL) return -1;\n" ++
    "  if (((uintptr_t)v.ptr % 16) != 0) return -2;\n" ++
    "  if (v.len != 0) return -3;\n" ++
    "  return 1;\n" ++
    "}\n" ++
    "int64_t xy_s6_check_empty_sl(XyIntView v) { return xy_s6_check_empty(v); }\n" ++
    "int64_t xy_s6_str_sum(XyStrView v) {\n" ++
    "  if (!v.ptr) return -1;\n" ++
    "  int64_t s = 0;\n" ++
    "  for (int64_t i = 0; i < v.len; i++) s += (int64_t)v.ptr[i];\n" ++
    "  return s;\n" ++
    "}\n" ++
    "void xy_s6_fill_floats(XyMutFloatView dst, double base) {\n" ++
    "  for (int64_t i = 0; i < dst.len; i++) dst.ptr[i] = base + (double)i * 2.0;\n" ++
    "}\n" ++
    "int64_t xy_s6_fill_bytes(XyMutByteView dst) {\n" ++
    "  int64_t n = dst.len < 3 ? dst.len : 3;\n" ++
    "  for (int64_t i = 0; i < n; i++) dst.ptr[i] = (uint8_t)(65 + i);\n" ++
    "  return n;\n" ++
    "}\n" ++
    "void xy_s6_fill_nan(XyMutFloatView dst) {\n" ++
    "  if (dst.len > 0) dst.ptr[0] = NAN;\n" ++
    "}\n"
  IO.FS.writeFile s6FfiShimPath s6FfiShimSrc
  let s6FfiMod :=
    "ffi module Ffi.Views exposing (Vertex(..), sumVertsArr, sumVertsSlice, checkEmptyArr, checkEmptySlice, strSum, fillFloats, fillBytes, fillNan)\n\n" ++
    "record Vertex = { pos : Vec3, uv : Vec2, color : UInt32 }\n" ++
    "foreign sumVertsArr \"xy_s6_sum_verts\" : &Array Vertex -> Int\n" ++
    "foreign sumVertsSlice \"xy_s6_sum_verts_sl\" : Slice Vertex -> Int\n" ++
    "foreign checkEmptyArr \"xy_s6_check_empty\" : &Array Int -> Int\n" ++
    "foreign checkEmptySlice \"xy_s6_check_empty_sl\" : Slice Int -> Int\n" ++
    "foreign strSum \"xy_s6_str_sum\" : StrSlice -> Int\n" ++
    "foreign fillFloats \"xy_s6_fill_floats\" : Array Float -> Float -> Array Float\n" ++
    "foreign fillBytes \"xy_s6_fill_bytes\" : Array Byte -> (Array Byte, Int)\n" ++
    "foreign fillNan \"xy_s6_fill_nan\" : Array Float -> Array Float\n"
  let s6FfiShell :=
    "shell module Main exposing (main)\n" ++
    "import Ffi.Views\n\n" ++
    "main : Console -> Console\n" ++
    "main c =\n" ++
    "  let v0 = Views.Vertex { pos = Vec3.new 1.0f32 2.0f32 3.0f32, uv = Vec2.new 4.0f32 5.0f32, color = 10u32 }\n" ++
    "      v1 = Views.Vertex { pos = Vec3.new 10.0f32 20.0f32 30.0f32, uv = Vec2.new 40.0f32 50.0f32, color = 100u32 }\n" ++
    "      verts = [v0, v1]\n" ++
    "      Console.print !c &(String.fromInt (Views.sumVertsArr &verts))\n" ++
    "      Console.print !c &(String.fromInt (Views.sumVertsSlice (Array.slice &verts 1 2)))\n" ++
    "      emptyArr = Array.replicate 0 0\n" ++
    "      Console.print !c &(String.fromInt (Views.checkEmptyArr &emptyArr + Views.checkEmptySlice (Array.asSlice &emptyArr)))\n" ++
    "      txt = \"  ABC  \"\n" ++
    "      Console.print !c &(String.fromInt (Views.strSum (StrSlice.trim (String.asSlice &txt))))\n" ++
    "      fbuf = Array.replicate 3 0.0\n" ++
    "      fbuf = Views.fillFloats fbuf 10.0\n" ++
    "      fsum = case Float.toInt (copy (Array.get &fbuf 0) + copy (Array.get &fbuf 1) + copy (Array.get &fbuf 2))\n" ++
    "        | Just n -> n\n" ++
    "        | Nothing -> -1\n" ++
    "      Console.print !c &(String.fromInt fsum)\n" ++
    "      bbuf = Array.replicate 4 0u8\n" ++
    "      nwritten = Views.fillBytes !bbuf\n" ++
    "      Console.print !c &(String.fromInt (nwritten * 1000 + Byte.toInt (copy (Array.get &bbuf 0)) + Byte.toInt (copy (Array.get &bbuf 2))))\n" ++
    "  in c\n"
  runNativeCase tc "stage6_ffi_decoupled_views_and_owned_fill"
    [("FfiViews.xy", s6FfiMod), ("Main.xy", s6FfiShell)]
    [s6FfiShimPath]
    "209\n190\n2\n198\n36\n3132\n"
  -- Verify C writing NaN into uniquely owned `Array Float` fill buffer traps at the FFI return boundary!
  let s6NanShell :=
    "shell module Main exposing (main)\n" ++
    "import Ffi.Views\n\n" ++
    "main : Console -> Console\n" ++
    "main c =\n" ++
    "  let buf = Array.replicate 2 1.0\n" ++
    "      buf = Views.fillNan buf\n" ++
    "  in Console.print c &(String.fromInt (Array.length &buf))\n"
  let progS6Nan <-
    match compileModulesToCore [("FfiViews.xy", s6FfiMod), ("Main.xy", s6NanShell)] with
    | .ok p => pure p
    | .error e => throw <| IO.userError s!"FAIL [stage6_ffi_owned_fill_nan_traps]: compile error: {e.message}"
  let llS6NanPath : System.FilePath := "out/m3_native/stage6_ffi_owned_fill_nan_traps.ll"
  let llS6Nan <-
    match emitLlvmModule progS6Nan true with
    | .ok s => pure s
    | .error err => throw <| IO.userError s!"FAIL [stage6_ffi_owned_fill_nan_traps]: emitLlvmModule failed: {err}"
  IO.FS.writeFile llS6NanPath llS6Nan
  match <- verifyLlvmIr tc llS6NanPath with
  | .ok () => pure ()
  | .error err => throw <| IO.userError s!"FAIL [stage6_ffi_owned_fill_nan_traps]: opt verify failed:\n{err}"
  let binS6NanPath : System.FilePath := "out/m3_native/stage6_ffi_owned_fill_nan_traps_O3"
  match <- compileLlvmIr tc llS6NanPath [("runtime/xylem_rt.c" : System.FilePath), s6FfiShimPath] binS6NanPath #["-O3"] with
  | .ok () => pure ()
  | .error err => throw <| IO.userError s!"FAIL [stage6_ffi_owned_fill_nan_traps]: clang failed:\n{err}"
  let s6NanOut <- IO.Process.output { cmd := binS6NanPath.toString, args := #[], env := leakEnv }
  if s6NanOut.exitCode == 0 || !containsSubstr s6NanOut.stderr "non-finite float" then
    throw <| IO.userError s!"FAIL [stage6_ffi_owned_fill_nan_traps]: expected trap `non-finite float`, got exit={s6NanOut.exitCode} stderr=`{s6NanOut.stderr}`"

  -- Stage 7: end-to-end project workflow (`xylem.toml`, automatic `src/` + `std/` module resolution, `xylem build`, `xylem test [--filter]`)
  let projDir : System.FilePath := "out/stage7_proj"
  IO.FS.createDirAll (projDir / "src" / "Math")
  IO.FS.writeFile (projDir / "xylem.toml")
    ("[package]\nname = \"stage7_demo\"\nversion = \"0.1.0\"\nentry = \"src/Main.xy\"\n\n[verify]\nno_traps_in_core = false\n")
  IO.FS.writeFile (projDir / "src" / "Math" / "Stats.xy")
    ("core module Math.Stats exposing (median, test_median, test_map_count)\n" ++
     "import Std.Array\n" ++
     "import Std.HashMap\n\n" ++
     "median : Array Int -> Int\n" ++
     "median xs =\n" ++
     "  let s = Array.sort xs\n" ++
     "      n = Array.length &s\n" ++
     "  in case n == 0\n" ++
     "    | True -> 0\n" ++
     "    | False -> copy (Array.get &s (n / 2))\n\n" ++
     "test_median : Unit -> Bool\n" ++
     "test_median () = median [9, 1, 5, 3, 7] == 5\n\n" ++
     "test_map_count : Unit -> Unit\n" ++
     "test_map_count () =\n" ++
     "  let m = HashMap.insert (HashMap.new ()) \"x\" 42\n" ++
     "      () = assert (HashMap.len &m == 1)\n" ++
     "  in ()\n")
  IO.FS.writeFile (projDir / "src" / "Main.xy")
    ("shell module Main exposing (main)\n" ++
     "import Math.Stats\n" ++
     "import Std.Array\n\n" ++
     "main : Console -> Console\n" ++
     "main c =\n" ++
     "  let m = Stats.median [40, 10, 30, 20, 50]\n" ++
     "      sorted = Array.sort [3, 1, 2]\n" ++
     "  in Console.print c &(String.fromInt (m * 10 + copy (Array.get &sorted 0)))\n")
  let xylemBin : System.FilePath := ".lake/build/bin/xylem"
  let projBin : System.FilePath := projDir / "demo_bin"
  let buildProjOut <- IO.Process.output { cmd := xylemBin.toString, args := #["build", (projDir / "src" / "Main.xy").toString, "-o", projBin.toString] }
  if buildProjOut.exitCode != 0 then
    throw <| IO.userError s!"FAIL [stage7_cli_project_build]: exit={buildProjOut.exitCode}\nstdout: {buildProjOut.stdout}\nstderr: {buildProjOut.stderr}"
  let runProjOut <- IO.Process.output { cmd := projBin.toString, args := #[], env := leakEnv }
  if runProjOut.exitCode != 0 || runProjOut.stdout != "301\n" then
    throw <| IO.userError s!"FAIL [stage7_cli_project_run]: exit={runProjOut.exitCode} stdout=`{runProjOut.stdout}` stderr=`{runProjOut.stderr}`"
  let testProjOut <- IO.Process.output { cmd := xylemBin.toString, args := #["test", (projDir / "src" / "Math" / "Stats.xy").toString] }
  if testProjOut.exitCode != 0 || !containsSubstr testProjOut.stdout "2 passed, 0 failed" then
    throw <| IO.userError s!"FAIL [stage7_cli_xylem_test]: exit={testProjOut.exitCode}\nstdout: {testProjOut.stdout}\nstderr: {testProjOut.stderr}"
  let testFilterOut <- IO.Process.output { cmd := xylemBin.toString, args := #["test", (projDir / "src" / "Math" / "Stats.xy").toString, "--filter", "median"] }
  if testFilterOut.exitCode != 0 || !containsSubstr testFilterOut.stdout "1 passed, 0 failed" then
    throw <| IO.userError s!"FAIL [stage7_cli_xylem_test_filter]: exit={testFilterOut.exitCode}\nstdout: {testFilterOut.stdout}\nstderr: {testFilterOut.stderr}"

  -- === Stage 8 native shell test: `try` + `!token` + lexical `defer` / `errdefer` + structured `IoError` (0 FD & 0 heap leaks!) ===
  let s8ShellSrc :=
    "shell module Stage8Shell exposing (main)\n\n" ++
    "copyFile : &String -> &String -> Result IoError Int\n" ++
    "copyFile src dst =\n" ++
    "  let fIn = try File.openRead src\n" ++
    "      defer File.close fIn\n" ++
    "      text = try File.readAll !fIn\n" ++
    "      fOut = try File.openWrite dst\n" ++
    "      defer File.close fOut\n" ++
    "      try File.write !fOut &text\n" ++
    "  in Ok (String.length &text)\n\n" ++
    "openAndCheck : &String -> Result IoError (File, String)\n" ++
    "openAndCheck path =\n" ++
    "  let f = try File.openRead path\n" ++
    "      errdefer File.close f\n" ++
    "      text = try File.readAll !f\n" ++
    "  in Ok (f, text)\n\n" ++
    "manualCloseDisarmsDefer : &String -> Result IoError String\n" ++
    "manualCloseDisarmsDefer path =\n" ++
    "  let f = try File.openRead path\n" ++
    "      defer File.close f\n" ++
    "      text = try File.readAll !f\n" ++
    "      _ = File.close f\n" ++
    "  in Ok text\n\n" ++
    "main : Console -> Console\n" ++
    "main c =\n" ++
    "  let srcPath = \"out/stage8_src.txt\"\n" ++
    "      dstPath = \"out/stage8_dst.txt\"\n" ++
    "      missPath = \"out/stage8_does_not_exist_xyz.txt\"\n" ++
    "      badUtf8Path = \"out/m5_b4_bad_utf8.bin\"\n" ++
    "      _ = case File.openWrite &srcPath\n" ++
    "        | Ok fw ->\n" ++
    "          let _ = File.write !fw &\"stage8-defer-ok\"\n" ++
    "              _ = File.close fw\n" ++
    "          in ()\n" ++
    "        | Err _ -> ()\n" ++
    "      c = case copyFile &srcPath &dstPath\n" ++
    "        | Ok n -> Console.print c &(String.fromInt n)\n" ++
    "        | Err _ -> Console.print c &(String.fromInt (-1))\n" ++
    "      -- Missing source -> NotFound (0 leaks)\n" ++
    "      c = case copyFile &missPath &dstPath\n" ++
    "        | Err NotFound -> Console.print c &\"not-found\"\n" ++
    "        | _ -> Console.print c &\"bad\"\n" ++
    "      -- Bad UTF-8 triggers `errdefer File.close f` on `try File.readAll !f` (0 FD leaks!)\n" ++
    "      c = case openAndCheck &badUtf8Path\n" ++
    "        | Err (InvalidUtf8 off) -> Console.print c &(String.fromInt off)\n" ++
    "        | Ok (f, _) ->\n" ++
    "          let _ = File.close f\n" ++
    "          in Console.print c &(String.fromInt (-2))\n" ++
    "        | Err _ -> Console.print c &(String.fromInt (-3))\n" ++
    "      -- Normal `Ok (f, text)` disarms `errdefer` so caller receives live `f` cleanly\n" ++
    "      c = case openAndCheck &dstPath\n" ++
    "        | Ok (f, text) ->\n" ++
    "          let _ = File.close f\n" ++
    "          in Console.print c &text\n" ++
    "        | Err _ -> Console.print c &\"err\"\n" ++
    "      -- Manual early `File.close f` disarms `defer File.close f` (0 double-close)\n" ++
    "      c = case manualCloseDisarmsDefer &dstPath\n" ++
    "        | Ok text -> Console.print c &text\n" ++
    "        | Err _ -> Console.print c &\"err\"\n" ++
    "  in c\n"
  runNativeCase tc "stage8_shell_ioerror_try_defer_errdefer"
    [("Stage8Shell.xy", s8ShellSrc)] []
    "15\nnot-found\n1\nstage8-defer-ok\nstage8-defer-ok\n"

  -- === Stage 8 CLI workflow test: `no_traps_in_core = false` vs `true`, `xylem verify`, and auto-gate on `xylem build` ===
  let s8Proj : System.FilePath := "out/stage8_proj"
  IO.FS.createDirAll (s8Proj / "src" / "Core")
  IO.FS.writeFile (s8Proj / "src" / "Core" / "Calc.xy")
    ("core module Core.Calc exposing (guardedDiv, unguardedDiv)\n\n" ++
     "guardedDiv : Int -> Int -> Int\n" ++
     "guardedDiv a b =\n" ++
     "  case b > 0 && a >= 0\n" ++
     "    | True -> a / b\n" ++
     "    | False -> 0\n\n" ++
     "unguardedDiv : Int -> Int -> Int\n" ++
     "unguardedDiv a b = a / b\n")
  IO.FS.writeFile (s8Proj / "src" / "Core" / "Calc.hol")
    ("proof Core.Calc\n" ++
     "theorem guarded_zero : guardedDiv 10 0 = 0 by simp [guardedDiv]\n")
  IO.FS.writeFile (s8Proj / "src" / "Main.xy")
    ("shell module Main exposing (main)\n" ++
     "import Core.Calc\n\n" ++
     "main : Console -> Console\n" ++
     "main c = Console.print c &(String.fromInt (Calc.guardedDiv 42 6))\n")
  -- 1. With `no_traps_in_core = false` (default): `xylem verify` passes (0 auto trap VCs) AND `xylem build` succeeds!
  IO.FS.writeFile (s8Proj / "xylem.toml")
    ("[package]\nname = \"s8_demo\"\nentry = \"src/Main.xy\"\n\n[verify]\nno_traps_in_core = false\n")
  let s8VerifyFalse <- IO.Process.output { cmd := xylemBin.toString, args := #["verify", (s8Proj / "src" / "Main.xy").toString] }
  if s8VerifyFalse.exitCode != 0 || !containsSubstr s8VerifyFalse.stdout "verified: Core.Calc (core, 0/0 obligations, 1 theorem(s))" then
    throw <| IO.userError s!"FAIL [stage8_cli_verify_no_traps_false]: exit={s8VerifyFalse.exitCode}\nstdout: {s8VerifyFalse.stdout}\nstderr: {s8VerifyFalse.stderr}"
  let s8Bin : System.FilePath := s8Proj / "s8_bin"
  let s8BuildFalse <- IO.Process.output { cmd := xylemBin.toString, args := #["build", (s8Proj / "src" / "Main.xy").toString, "-o", s8Bin.toString] }
  if s8BuildFalse.exitCode != 0 then
    throw <| IO.userError s!"FAIL [stage8_cli_build_no_traps_false]: exit={s8BuildFalse.exitCode}\nstderr: {s8BuildFalse.stderr}"
  -- 2. Flip `no_traps_in_core = true`: `xylem build` AUTOMATICALLY runs verification and FAILS on `unguardedDiv`!
  IO.FS.writeFile (s8Proj / "xylem.toml")
    ("[package]\nname = \"s8_demo\"\nentry = \"src/Main.xy\"\n\n[verify]\nno_traps_in_core = true\n")
  let s8BuildStrictFail <- IO.Process.output { cmd := xylemBin.toString, args := #["build", (s8Proj / "src" / "Main.xy").toString, "-o", s8Bin.toString] }
  if s8BuildStrictFail.exitCode == 0 || !containsSubstr s8BuildStrictFail.stderr "unguardedDiv_div_by_zero" then
    throw <| IO.userError s!"FAIL [stage8_cli_build_no_traps_true_rejects]: expected trap VC failure, got exit={s8BuildStrictFail.exitCode}\nstderr: {s8BuildStrictFail.stderr}"
  -- 3. Remove `unguardedDiv` (leaving only `guardedDiv`, whose trap VC is proved automatically inside LCF kernel!): `xylem build` succeeds!
  IO.FS.writeFile (s8Proj / "src" / "Core" / "Calc.xy")
    ("core module Core.Calc exposing (guardedDiv)\n\n" ++
     "guardedDiv : Int -> Int -> Int\n" ++
     "guardedDiv a b =\n" ++
     "  case b > 0 && a >= 0\n" ++
     "    | True -> a / b\n" ++
     "    | False -> 0\n")
  let s8BuildStrictOk <- IO.Process.output { cmd := xylemBin.toString, args := #["build", (s8Proj / "src" / "Main.xy").toString, "-o", s8Bin.toString] }
  if s8BuildStrictOk.exitCode != 0 then
    throw <| IO.userError s!"FAIL [stage8_cli_build_no_traps_true_ok]: exit={s8BuildStrictOk.exitCode}\nstderr: {s8BuildStrictOk.stderr}"
  let s8RunOk <- IO.Process.output { cmd := s8Bin.toString, args := #[], env := leakEnv }
  if s8RunOk.exitCode != 0 || s8RunOk.stdout != "7\n" then
    throw <| IO.userError s!"FAIL [stage8_cli_run_strict_ok]: exit={s8RunOk.exitCode} stdout=`{s8RunOk.stdout}` stderr=`{s8RunOk.stderr}`"

  -- === Block 6 Real-World 4-Layer Stress Tests (`examples/log_analyzer` & `examples/ecs_sim`) ===
  -- Stress Test 1: strict log analyzer, including zero-copy parsing, maps and sorting.
  testLogAnalyzer xylemBin

  -- Stress Test 2: 4-Layer ECS/Physics Game Simulation (`no_traps_in_core = true` auto-gated `xylem build`, SlotMap/SecondaryMap/CompactSlotMap, Vec3/Vec4/Float32, Par.map, Std.Array.sortBy, flat C-layout Vertex FFI + Array Float32 FFI fill)
  let ecsVerify <- IO.Process.output { cmd := xylemBin.toString, args := #["verify", "examples/ecs_sim/src/Main.xy"] }
  if ecsVerify.exitCode != 0 || !containsSubstr ecsVerify.stdout "verified: Core.Rules (core, 4/4 obligations, 8 theorem(s))" then
    throw <| IO.userError s!"FAIL [stress_ecs_sim_verify]: exit={ecsVerify.exitCode}\nstdout: {ecsVerify.stdout}\nstderr: {ecsVerify.stderr}"
  let ecsTest <- IO.Process.output { cmd := xylemBin.toString, args := #["test", "examples/ecs_sim/src/Core/Rules.xy"] }
  if ecsTest.exitCode != 0 || !containsSubstr ecsTest.stdout "test result: 2 passed, 0 failed" then
    throw <| IO.userError s!"FAIL [stress_ecs_sim_test]: exit={ecsTest.exitCode}\nstdout: {ecsTest.stdout}\nstderr: {ecsTest.stderr}"
  let ecsBin : System.FilePath := "out/stress_ecs_sim_bin"
  let ecsBuild <- IO.Process.output { cmd := xylemBin.toString, args := #["build", "examples/ecs_sim/src/Main.xy", "-o", ecsBin.toString] }
  if ecsBuild.exitCode != 0 then
    throw <| IO.userError s!"FAIL [stress_ecs_sim_build]: exit={ecsBuild.exitCode}\nstderr: {ecsBuild.stderr}"
  let ecsExpected :=
    "tick=2 bodies=3 front_id=2 reward=2333 tags=2 flags=2 cross=1\n" ++
    "reg_hp=75 hmap_sum=20 vtx_checksum=800\n"
  let ecsRun <- IO.Process.output { cmd := ecsBin.toString, args := #[], env := leakEnv }
  if ecsRun.exitCode != 0 || ecsRun.stdout != ecsExpected then
    throw <| IO.userError s!"FAIL [stress_ecs_sim_run]: exit={ecsRun.exitCode} stdout=`{ecsRun.stdout}` stderr=`{ecsRun.stderr}`"

  -- Stress Test 3: Structured Concurrency + Channels + Linear Resource Lifecycle (`examples/job_broker`)
  let brokerManifest := parseManifest (<- IO.FS.readFile "examples/job_broker/xylem.toml")
  expect "job_broker requires strict core verification" (brokerManifest.toOption.any (·.noTrapsInCore))
  let brokerVerify <- IO.Process.output { cmd := xylemBin.toString, args := #["verify", "examples/job_broker/src/Main.xy"] }
  if brokerVerify.exitCode != 0 || !containsSubstr brokerVerify.stdout "verified: Core.Protocol (core, 18/18 obligations, 22 theorem(s))" then
    throw <| IO.userError s!"FAIL [stress_job_broker_verify]: exit={brokerVerify.exitCode}\nstdout: {brokerVerify.stdout}\nstderr: {brokerVerify.stderr}"
  let brokerTest <- IO.Process.output
    { cmd := xylemBin.toString
    , args := #["test", "examples/job_broker/src/Core/Protocol.xy", "examples/job_broker/src/Format/Metrics.xy"] }
  if brokerTest.exitCode != 0 || !containsSubstr brokerTest.stdout "test result: 6 passed, 0 failed" then
    throw <| IO.userError s!"FAIL [stress_job_broker_test]: exit={brokerTest.exitCode}\nstdout: {brokerTest.stdout}\nstderr: {brokerTest.stderr}"
  let brokerBin : System.FilePath := "out/stress_job_broker_bin"
  let brokerBuild <- IO.Process.output { cmd := xylemBin.toString, args := #["build", "examples/job_broker/src/Main.xy", "-o", brokerBin.toString] }
  if brokerBuild.exitCode != 0 then
    throw <| IO.userError s!"FAIL [stress_job_broker_build]: exit={brokerBuild.exitCode}\nstderr: {brokerBuild.stderr}"
  let brokerExpected :=
    "completed=3 failed=1 workers=2 total=181\n" ++
    "job#1 worker=1 score=90\n" ++
    "job#2 worker=2 score=31\n" ++
    "job#4 worker=2 score=60\n" ++
    "\nacks=3 saved=1 errdefer=1\n"
  let brokerRun <- IO.Process.output { cmd := brokerBin.toString, args := #[], env := leakEnv }
  if brokerRun.exitCode != 0 || brokerRun.stdout != brokerExpected then
    throw <| IO.userError s!"FAIL [stress_job_broker_run]: exit={brokerRun.exitCode} stdout=`{brokerRun.stdout}` stderr=`{brokerRun.stderr}`"

  -- Stress Test 4: Graphs, Cyclic `GcArena.compact`, `Arena`, Recursive `Box` ADTs, & 3-Module Verified Proof DAG (`examples/expr_vm`)
  let vmVerify <- IO.Process.output { cmd := xylemBin.toString, args := #["verify", "examples/expr_vm/src/Main.xy"] }
  if vmVerify.exitCode != 0 ||
     !containsSubstr vmVerify.stdout "verified: Core.Ast (core, 2/2 obligations, 4 theorem(s))" ||
     !containsSubstr vmVerify.stdout "verified: Core.Eval (core, 4/4 obligations, 7 theorem(s))" then
    throw <| IO.userError s!"FAIL [stress_expr_vm_verify]: exit={vmVerify.exitCode}\nstdout: {vmVerify.stdout}\nstderr: {vmVerify.stderr}"
  let vmTest <- IO.Process.output { cmd := xylemBin.toString, args := #["test", "examples/expr_vm/src/Core/Eval.xy"] }
  if vmTest.exitCode != 0 || !containsSubstr vmTest.stdout "test result: 1 passed, 0 failed" then
    throw <| IO.userError s!"FAIL [stress_expr_vm_test]: exit={vmTest.exitCode}\nstdout: {vmTest.stdout}\nstderr: {vmTest.stderr}"
  let vmBin : System.FilePath := "out/stress_expr_vm_bin"
  let vmBuild <- IO.Process.output { cmd := xylemBin.toString, args := #["build", "examples/expr_vm/src/Main.xy", "-o", vmBin.toString] }
  if vmBuild.exitCode != 0 then
    throw <| IO.userError s!"FAIL [stress_expr_vm_build]: exit={vmBuild.exitCode}\nstderr: {vmBuild.stderr}"
  let vmExpected := "val=20 scaled=10 ops=10 gc=4->2->2 stale=1 cyc=30 labels=2/2 sym=42\n"
  let vmRun <- IO.Process.output { cmd := vmBin.toString, args := #[], env := leakEnv }
  if vmRun.exitCode != 0 || vmRun.stdout != vmExpected then
    throw <| IO.userError s!"FAIL [stress_expr_vm_run]: exit={vmRun.exitCode} stdout=`{vmRun.stdout}` stderr=`{vmRun.stderr}`"

  -- === CLI OS Shell Primitives Native Suite (`Process.args`, `Env.get`, `Console.{printRaw,eprint,eprintRaw}`, `File.{openAppend,readBytes,writeBytes,exists,remove}`, `Dir.{createAll,list}`, `Process.run`, `Time`, & `Console -> (Console, Int)` exit code) ===
  let cliOsSrc :=
    "shell module CliOsTest exposing (main)\n" ++
    "import Std.Process\nimport Std.Dir\nimport Std.Env\nimport Std.Time\nimport Std.String\n\n" ++
    "runFsAndProc : &String -> Result IoError String\n" ++
    "runFsAndProc baseDir =\n" ++
    "  let subDir = String.append (copy baseDir) \"/sub\"\n" ++
    "      try Dir.createAll &subDir\n" ++
    "      fPath = String.append (copy subDir) \"/bin.dat\"\n" ++
    "      f = try File.openWrite &fPath\n" ++
    "      defer File.close f\n" ++
    "      rawBytes = [255u8, 0u8, 254u8, 65u8]\n" ++
    "      try File.writeBytes !f &rawBytes\n" ++
    "      _ = File.close f\n" ++
    "      fApp = try File.openAppend &fPath\n" ++
    "      defer File.close fApp\n" ++
    "      extra = [66u8]\n" ++
    "      try File.writeBytes !fApp &extra\n" ++
    "      _ = File.close fApp\n" ++
    "      ex1 = File.exists &fPath\n" ++
    "      fRd = try File.openRead &fPath\n" ++
    "      defer File.close fRd\n" ++
    "      gotBytes = try File.readBytes !fRd\n" ++
    "      _ = File.close fRd\n" ++
    "      okBytes = (Array.length &gotBytes == 5)\n" ++
    "             && (copy (Array.get &gotBytes 0) == 255u8)\n" ++
    "             && (copy (Array.get &gotBytes 1) == 0u8)\n" ++
    "             && (copy (Array.get &gotBytes 4) == 66u8)\n" ++
    "      fPath2 = String.append (copy subDir) \"/a.txt\"\n" ++
    "      f2 = try File.openWrite &fPath2\n" ++
    "      defer File.close f2\n" ++
    "      try File.write !f2 &\"hi\"\n" ++
    "      _ = File.close f2\n" ++
    "      entries = try Dir.list &subDir\n" ++
    "      entryJoin = String.join &entries &\",\"\n" ++
    "      try File.remove &fPath\n" ++
    "      try File.remove &fPath2\n" ++
    "      try File.remove &subDir\n" ++
    "      ex2 = File.exists &fPath\n" ++
    "      (rc1, out1, err1) = try Process.run &\"/bin/echo\" &[\"hi-proc\"]\n" ++
    "      (rc2, out2, err2) = try Process.run &\"/bin/sh\" &[\"-c\", \"echo err-msg >&2; exit 7\"]\n" ++
    "      missingProc = case Process.run &\"/nonexistent_xylem_cmd_9999\" &[]\n" ++
    "        | Err NotFound -> True\n" ++
    "        | _ -> False\n" ++
    "      tNow = Time.nowMs ()\n" ++
    "      tM1 = Time.monotonicMs ()\n" ++
    "      tM2 = Time.monotonicMs ()\n" ++
    "      okAll = ex1 && not ex2 && okBytes && (entryJoin == \"a.txt,bin.dat\")\n" ++
    "           && (rc1 == 0) && (out1 == \"hi-proc\\n\") && (err1 == \"\")\n" ++
    "           && (rc2 == 7) && (out2 == \"\") && (err2 == \"err-msg\\n\")\n" ++
    "           && missingProc && (tNow > 1000000000000) && (tM2 >= tM1)\n" ++
    "  in case okAll\n" ++
    "    | True -> Ok \"fs_proc_ok\"\n" ++
    "    | False -> Ok \"fs_proc_bad\"\n\n" ++
    "main : Console -> (Console, Int)\n" ++
    "main c =\n" ++
    "  let args = case Process.args ()\n" ++
    "        | Ok xs -> xs\n" ++
    "        | Err _ -> []\n" ++
    "      argc = Array.length &args\n" ++
    "      arg1 = case argc >= 2\n" ++
    "        | True -> copy (Array.get &args 1)\n" ++
    "        | False -> \"\"\n" ++
    "      ev1 = case Env.get &\"XYLEM_TEST_ENV_KEY\"\n" ++
    "        | Ok (Just s) -> s\n" ++
    "        | _ -> \"bad\"\n" ++
    "      ev2 = case Env.get &\"XYLEM_TEST_UNSET_99999\"\n" ++
    "        | Ok Nothing -> \"none\"\n" ++
    "        | _ -> \"bad\"\n" ++
    "      fsRes = case runFsAndProc &\"out/cli_os_tmp\"\n" ++
    "        | Ok s -> s\n" ++
    "        | Err e -> IoError.debug &e\n" ++
    "      Console.printRaw !c &\"RAW:\"\n" ++
    "      Console.print !c &(String.append (copy arg1) (String.append \":\" (String.append ev1 (String.append \":\" (String.append ev2 (String.append \":\" fsRes))))))\n" ++
    "      Console.eprintRaw !c &\"ERR:\"\n" ++
    "      Console.eprint !c &\"done\"\n" ++
    "      exitCode = case arg1 == \"--exit42\"\n" ++
    "        | True -> 42\n" ++
    "        | False -> 0\n" ++
    "  in (c, exitCode)\n"
  let cliOsXyPath : System.FilePath := "out/cli_os_test.xy"
  let cliOsBin : System.FilePath := "out/cli_os_test_bin"
  let cliOsLl : System.FilePath := "out/cli_os_test.ll"
  let cliOsAsanBin : System.FilePath := "out/cli_os_test_asan_bin"
  IO.FS.writeFile cliOsXyPath cliOsSrc
  let cliBuild <- IO.Process.output { cmd := xylemBin.toString, args := #["build", cliOsXyPath.toString, "-o", cliOsBin.toString] }
  if cliBuild.exitCode != 0 then
    throw <| IO.userError s!"FAIL [cli_os_shell_build]: exit={cliBuild.exitCode}\nstderr: {cliBuild.stderr}"
  let cliEnv := #[("XYLEM_CHECK_LEAKS", some "1"), ("XYLEM_TEST_ENV_KEY", some "val123"), ("XYLEM_TEST_UNSET_99999", none)]
  let cliRun0 <- IO.Process.output { cmd := cliOsBin.toString, args := #["hello"], env := cliEnv }
  if cliRun0.exitCode != 0 || cliRun0.stdout != "RAW:hello:val123:none:fs_proc_ok\n" || cliRun0.stderr != "ERR:done\n" then
    throw <| IO.userError s!"FAIL [cli_os_shell_run_0]: exit={cliRun0.exitCode} stdout=`{cliRun0.stdout}` stderr=`{cliRun0.stderr}`"
  let cliRun42 <- IO.Process.output { cmd := cliOsBin.toString, args := #["--exit42"], env := cliEnv }
  if cliRun42.exitCode != 42 || cliRun42.stdout != "RAW:--exit42:val123:none:fs_proc_ok\n" || cliRun42.stderr != "ERR:done\n" then
    throw <| IO.userError s!"FAIL [cli_os_shell_run_42]: exit={cliRun42.exitCode} stdout=`{cliRun42.stdout}` stderr=`{cliRun42.stderr}`"
  -- Also run CLI OS shell suite under ASan + UBSan + leak check!
  let cliEmit <- IO.Process.output { cmd := xylemBin.toString, args := #["emit-ll", cliOsXyPath.toString, "-o", cliOsLl.toString] }
  if cliEmit.exitCode != 0 then
    throw <| IO.userError s!"FAIL [cli_os_shell_emit_ll]: stderr={cliEmit.stderr}"
  match <- compileLlvmIr tc cliOsLl [("runtime/xylem_rt.c" : System.FilePath)] cliOsAsanBin #["-O1", "-g", "-fsanitize=address,undefined", "-fno-omit-frame-pointer"] with
  | .ok () => pure ()
  | .error err => throw <| IO.userError s!"FAIL [cli_os_shell_asan_build]: {err}"
  let cliRunAsan <- IO.Process.output { cmd := cliOsAsanBin.toString, args := #["--exit42"], env := cliEnv }
  if cliRunAsan.exitCode != 42 || cliRunAsan.stdout != "RAW:--exit42:val123:none:fs_proc_ok\n" || cliRunAsan.stderr != "ERR:done\n" then
    throw <| IO.userError s!"FAIL [cli_os_shell_asan_run]: exit={cliRunAsan.exitCode} stdout=`{cliRunAsan.stdout}` stderr=`{cliRunAsan.stderr}`"

  -- Block A end-to-end test: local path `[dependencies]`, OS-scoped Objective-C `.m` + `-fobjc-arc`
  -- + `-framework Foundation` linking, opaque linear handle `defer`, and `Time.{monotonicNs, sleepMs}`!
  let depRoot : System.FilePath := "out/block_a_dep_lib"
  let appRoot : System.FilePath := "out/block_a_app"
  let cycARoot : System.FilePath := "out/block_a_cyc_a"
  let cycBRoot : System.FilePath := "out/block_a_cyc_b"
  IO.FS.createDirAll (depRoot / "c")
  IO.FS.createDirAll (depRoot / "src" / "DepLib")
  IO.FS.createDirAll (appRoot / "src")
  IO.FS.createDirAll (cycARoot / "src")
  IO.FS.createDirAll cycBRoot
  IO.FS.writeFile (cycARoot / "xylem.toml") "[package]\nname = \"cyc_a\"\n[dependencies]\nb = \"../block_a_cyc_b\"\n"
  IO.FS.writeFile (cycARoot / "src" / "Main.xy") "core module Main exposing (main)\nmain : Int\nmain = 0\n"
  IO.FS.writeFile (cycBRoot / "xylem.toml") "[package]\nname = \"cyc_b\"\n[dependencies]\na = \"../block_a_cyc_a\"\n"
  let cycRes <- IO.Process.output { cmd := xylemBin.toString, args := #["check", (cycARoot / "src" / "Main.xy").toString] }
  if cycRes.exitCode == 0 || !containsSubstr cycRes.stderr "circular dependency" then
    throw <| IO.userError s!"FAIL [block_a_cycle_detect]: exit={cycRes.exitCode} stderr=`{cycRes.stderr}`"

  IO.FS.writeFile (depRoot / "xylem.toml")
    ("[package]\nname = \"deplib\"\n\n" ++
     "[package.macos]\nc_shims = [\"c/objc_shim.m\"]\nc_flags = [\"-fobjc-arc\"]\nlink_flags = [\"-framework\", \"Foundation\"]\n\n" ++
     "[package.linux]\nc_shims = [\"c/linux_shim.c\"]\n")
  IO.FS.writeFile (depRoot / "c" / "objc_shim.m")
    ("#import <Foundation/Foundation.h>\n#include <stdint.h>\n" ++
     "int64_t xy_block_a_objc_len(int64_t n) {\n" ++
     "  @autoreleasepool {\n" ++
     "    NSString *s = [NSString stringWithFormat:@\"xylem-%lld\", (long long)n];\n" ++
     "    return (int64_t)[s length];\n" ++
     "  }\n" ++
     "}\n")
  IO.FS.writeFile (depRoot / "c" / "linux_shim.c")
    ("#include <stdint.h>\n#include <stdio.h>\n" ++
     "int64_t xy_block_a_objc_len(int64_t n) {\n" ++
     "  char buf[64];\n" ++
     "  return (int64_t)snprintf(buf, sizeof(buf), \"xylem-%lld\", (long long)n);\n" ++
     "}\n")
  IO.FS.writeFile (depRoot / "src" / "DepLib" / "Native.xy")
    ("ffi module DepLib.Native exposing (objcLen)\n\n" ++
     "foreign objcLen \"xy_block_a_objc_len\" : Int -> Int\n")
  IO.FS.writeFile (depRoot / "src" / "DepLib" / "Pure.xy")
    ("core module DepLib.Pure exposing (doubleVal, test_double)\n\n" ++
     "doubleVal : Int -> Int\n" ++
     "doubleVal x = x * 2\n\n" ++
     "test_double : Unit -> Bool\n" ++
     "test_double () = doubleVal 21 == 42\n")
  IO.FS.writeFile (depRoot / "src" / "DepLib" / "Api.xy")
    ("shell module DepLib.Api exposing (Handle, open, measure, close)\n" ++
     "import DepLib.Native\n\n" ++
     "linear record Handle = { seed : Int }\n\n" ++
     "open : Int -> Handle\n" ++
     "open n = Handle { seed = n }\n\n" ++
     "measure : &Handle -> Int\n" ++
     "measure h = Native.objcLen h.seed\n\n" ++
     "close : Handle -> Unit\n" ++
     "close (Handle { seed }) =\n" ++
     "  let _ = seed\n" ++
     "  in ()\n")
  IO.FS.writeFile (appRoot / "xylem.toml")
    ("[package]\nname = \"block_a_app\"\nentry = \"src/Main.xy\"\n\n" ++
     "[dependencies]\ndeplib = \"../block_a_dep_lib\"\n")
  IO.FS.writeFile (appRoot / "src" / "Main.xy")
    ("shell module Main exposing (main)\n" ++
     "import Std.Time\nimport DepLib.Api\n" ++
     "import DepLib.Pure\n\n" ++
     "main : Console -> Console\n" ++
     "main c =\n" ++
     "  let h = Api.open 1234\n" ++
     "      defer Api.close h\n" ++
     "      objcLen = Api.measure &h\n" ++
     "      p = Pure.doubleVal 21\n" ++
     "      t1 = Time.monotonicNs ()\n" ++
     "      () = Time.sleepMs 5\n" ++
     "      t2 = Time.monotonicNs ()\n" ++
     "      okTime = (t2 > t1) && ((t2 - t1) >= 1000000)\n" ++
     "      c = Console.print c &(String.fromInt objcLen)\n" ++
     "      c = Console.print c &(String.fromInt p)\n" ++
     "      c = case okTime\n" ++
     "        | True -> Console.print c &\"time_ok\"\n" ++
     "        | False -> Console.print c &\"time_bad\"\n" ++
     "  in c\n")
  let blockABin : System.FilePath := "out/block_a_app_bin"
  let blockABuild <- IO.Process.output { cmd := xylemBin.toString, args := #["build", (appRoot / "src" / "Main.xy").toString, "-o", blockABin.toString] }
  if blockABuild.exitCode != 0 then
    throw <| IO.userError s!"FAIL [block_a_dep_objc_build]: exit={blockABuild.exitCode}\nstderr: {blockABuild.stderr}"
  let blockARun <- IO.Process.output { cmd := blockABin.toString, args := #[], env := #[("XYLEM_CHECK_LEAKS", some "1")] }
  if blockARun.exitCode != 0 || blockARun.stdout != "10\n42\ntime_ok\n" then
    throw <| IO.userError s!"FAIL [block_a_dep_objc_run]: exit={blockARun.exitCode} stdout=`{blockARun.stdout}` stderr=`{blockARun.stderr}`"
  let blockATest <- IO.Process.output { cmd := xylemBin.toString, args := #["test", (depRoot / "src" / "DepLib" / "Pure.xy").toString] }
  if blockATest.exitCode != 0 || !containsSubstr blockATest.stdout "PASS DepLib.Pure.test_double" then
    throw <| IO.userError s!"FAIL [block_a_dep_test]: exit={blockATest.exitCode} stdout=`{blockATest.stdout}` stderr=`{blockATest.stderr}`"

  -- Block C end-to-end test: reusable `libs/platform` package (Cocoa + Metal + CoreAudio frameworks,
  -- zero per-app C code, real Metal GPU offscreen render + QOI roundtrip + `Platform.Window`/`Platform.Audio` link check).
  let platTestRoot : System.FilePath := "out/block_c_plat_test"
  IO.FS.createDirAll (platTestRoot / "src")
  IO.FS.writeFile (platTestRoot / "xylem.toml")
    ("[package]\nname = \"block_c_plat_test\"\nentry = \"src/Main.xy\"\n\n" ++
     "[dependencies]\nplatform = \"../../libs/platform\"\n")
  IO.FS.writeFile (platTestRoot / "src" / "Main.xy")
    ("shell module Main exposing (main)\n" ++
     "import Std.Math\n" ++
     "import Std.Image\n" ++
     "import Platform.Types\n" ++
     "import Platform.Window\n" ++
     "import Platform.Gfx\n" ++
     "import Platform.Audio\n\n" ++
     "-- Exercise linear Window & AudioStream API types in unreachable branch so all symbols link & typecheck cleanly\n" ++
     "checkLinearApis : Bool -> Bool\n" ++
     "checkLinearApis runLive =\n" ++
     "  case runLive\n" ++
     "    | False -> True\n" ++
     "    | True ->\n" ++
     "      let okW = case Window.open &\"noop\" 64 64\n" ++
     "            | Err _ -> False\n" ++
     "            | Ok win ->\n" ++
     "              let defer Window.close win\n" ++
     "                  _ = Window.pollEvents &win\n" ++
     "              in Window.width &win > 0\n" ++
     "          okA = case Audio.open 44100 1\n" ++
     "            | Err _ -> False\n" ++
     "            | Ok st ->\n" ++
     "              let defer Audio.close st\n" ++
     "                  _ = Audio.queuedSamples &st\n" ++
     "              in True\n" ++
     "      in okW && okA\n\n" ++
     "main : Console -> Console\n" ++
     "main c =\n" ++
     "  let bg = Math.colorRgba 0.05f32 0.1f32 0.25f32 1.0f32\n" ++
     "      fg = Math.colorRgba 0.95f32 0.2f32 0.1f32 1.0f32\n" ++
     "      verts = Types.pushQuad2d [] 16.0f32 16.0f32 32.0f32 32.0f32 &fg 0u32\n" ++
     "      mvp = Math.mat4Ortho 0.0f32 64.0f32 64.0f32 0.0f32 (-1.0f32) 1.0f32\n" ++
     "      okApi = checkLinearApis False && Types.test_platform_types ()\n" ++
     "  in case Gfx.headlessRender 64 64 &bg &verts &mvp\n" ++
     "    | Err _ -> Console.print c &\"plat_render_err\"\n" ++
     "    | Ok (img, backend) ->\n" ++
     "      let (rBg, _gBg, bBg, _aBg) = Image.getPixel &img 2 2\n" ++
     "          (rFg, gFg, bFg, _aFg) = Image.getPixel &img 32 32\n" ++
     "          okPx = (Byte.toInt rFg > 200) && (Byte.toInt gFg < 80) && (Byte.toInt bFg < 60)\n" ++
     "              && (Byte.toInt bBg > Byte.toInt rBg)\n" ++
     "          okQoi = case Image.encodeQoi &img\n" ++
     "            | Err _ -> False\n" ++
     "            | Ok qoi ->\n" ++
     "              case Image.decodeQoi &qoi\n" ++
     "                | Ok img2 -> img == img2\n" ++
     "                | Err _ -> False\n" ++
     "          tag = case backend\n" ++
     "            | Gfx.MetalGpu -> \"metal\"\n" ++
     "            | Gfx.CpuFallback -> \"cpu\"\n" ++
     "      in case okApi && okPx && okQoi\n" ++
     "        | True -> Console.print c &(String.append \"block_c_ok:\" tag)\n" ++
     "        | False -> Console.print c &\"block_c_bad\"\n")
  let blockCBin : System.FilePath := "out/block_c_plat_test_bin"
  let blockCBuild <- IO.Process.output { cmd := xylemBin.toString, args := #["build", (platTestRoot / "src" / "Main.xy").toString, "-o", blockCBin.toString] }
  if blockCBuild.exitCode != 0 then
    throw <| IO.userError s!"FAIL [block_c_platform_build]: exit={blockCBuild.exitCode}\nstderr: {blockCBuild.stderr}"
  let blockCRun <- IO.Process.output { cmd := blockCBin.toString, args := #[], env := #[("XYLEM_CHECK_LEAKS", some "1")] }
  if blockCRun.exitCode != 0 || (blockCRun.stdout != "block_c_ok:metal\n" && blockCRun.stdout != "block_c_ok:cpu\n") then
    throw <| IO.userError s!"FAIL [block_c_platform_run]: exit={blockCRun.exitCode} stdout=`{blockCRun.stdout}` stderr=`{blockCRun.stderr}`"

  -- Stage 9 Block 4 end-to-end test: reusable `libs/net` streaming HTTP/HTTPS client backed by system `libcurl`
  -- (zero compiler changes, zero per-app C code, progressive chunked streaming, POST + headers, timeout,
  -- mid-stream `CancelToken` cancellation, CRLF header injection rejection, and `XYLEM_CHECK_LEAKS=1`).
  let netTestRoot : System.FilePath := "out/block4_net_test"
  IO.FS.createDirAll (netTestRoot / "src")
  IO.FS.writeFile (netTestRoot / "xylem.toml")
    ("[package]\nname = \"block4_net_test\"\nentry = \"src/Main.xy\"\n\n" ++
     "[dependencies]\nnet = \"../../libs/net\"\n")
  IO.FS.writeFile (netTestRoot / "src" / "Main.xy")
    ("shell module Main exposing (main)\n" ++
     "import Std.Task\nimport Std.Cancel exposing (CancelToken)\nimport Std.Process\nimport Std.Time\nimport Std.String\n" ++
     "import Net.Http\n\n" ++
     "findHeader : &Array (String, String) -> &String -> Int -> Int -> Maybe String\n" ++
     "findHeader hs key i rem decreases rem =\n" ++
     "  case rem <= 0\n" ++
     "    | True -> Nothing\n" ++
     "    | False ->\n" ++
     "      let (k, v) = copy (Array.get hs i)\n" ++
     "      in case String.toLower &k == String.toLower key\n" ++
     "        | True -> Just v\n" ++
     "        | False -> findHeader hs key (i + 1) (rem - 1)\n\n" ++
     "readStreamChunks : &Http.HttpStream -> &CancelToken -> Array String -> Result Http.HttpError (Array String)\n" ++
     "partial readStreamChunks st tok acc =\n" ++
     "  let ch = try Http.readChunk st 4096 tok 5000\n" ++
     "  in case Array.length &ch == 0\n" ++
     "    | True -> Ok acc\n" ++
     "    | False ->\n" ++
     "      let s = case String.fromUtf8 ch\n" ++
     "            | Ok txt -> txt\n" ++
     "            | Err _ -> \"\"\n" ++
     "      in readStreamChunks st tok (Array.push acc s)\n\n" ++
     "runNetTest : &String -> Result Http.HttpError Bool\n" ++
     "runNetTest baseUrl =\n" ++
     "  let (trig, tok) = Cancel.new ()\n" ++
     "      defer Cancel.closeTrigger trig\n" ++
     "      defer Cancel.closeToken tok\n" ++
     "      postUrl = String.append (copy baseUrl) \"/echo\"\n" ++
     "      reqHdrs = [(\"X-Xylem-Key\", \"secret42\"), (\"Content-Type\", \"text/plain\")]\n" ++
     "      reqBody = [104u8, 105u8, 95u8, 110u8, 101u8, 116u8]\n" ++
     "      Http.HttpResponse { status = rStatus, headers = rHeaders, body = rBody } =\n" ++
     "        try Http.request &\"POST\" &postUrl &reqHdrs &reqBody &tok 5000\n" ++
     "      bodyTxt = case String.fromUtf8 rBody\n" ++
     "        | Ok s -> s\n" ++
     "        | Err _ -> \"\"\n" ++
     "      okPost = (rStatus == 201)\n" ++
     "            && (bodyTxt == \"key=secret42|body=hi_net\")\n" ++
     "            && (findHeader &rHeaders &\"X-Reply-Tag\" 0 (Array.length &rHeaders) == Just \"xylem-ok\")\n" ++
     "      streamUrl = String.append (copy baseUrl) \"/stream\"\n" ++
     "      st = try Http.openStream &\"GET\" &streamUrl &[] &[] 5000\n" ++
     "      defer Http.close st\n" ++
     "      stCodeBefore = Http.status &st\n" ++
     "      stHdrsBefore = Http.responseHeaders &st\n" ++
     "      chunks = try readStreamChunks &st &tok []\n" ++
     "      stCode = Http.status &st\n" ++
     "      _ = Http.close st\n" ++
     "      joined = String.join &chunks &\"\"\n" ++
     "      okStream = (stCodeBefore == 200) && (Array.length &stHdrsBefore > 0) && (stCode == 200) && (Array.length &chunks >= 2) && (joined == \"chunk1\\nchunk2\\nchunk3\\n\")\n" ++
     "      slowUrl = String.append (copy baseUrl) \"/slow\"\n" ++
     "      t0 = Time.monotonicMs ()\n" ++
     "      slowRes = Http.get &slowUrl &tok 150\n" ++
     "      dtSlow = Time.monotonicMs () - t0\n" ++
     "      okTimeout = (dtSlow < 1000) && (case slowRes\n" ++
     "        | Err Http.HttpTimedOut -> True\n" ++
     "        | _ -> False)\n" ++
     "      (trigC, tokC) = Cancel.new ()\n" ++
     "      t1 = Time.monotonicMs ()\n" ++
     "      cancelOk = Task.scopeWith (trigC, tokC) (\\sc (tr, tk) ->\n" ++
     "        let sc = Task.spawn sc tr (\\myTr ->\n" ++
     "              let _ = Time.sleepMs 80\n" ++
     "                  _ = Cancel.trigger myTr\n" ++
     "              in ())\n" ++
     "            resC = Http.get &slowUrl &tk 5000\n" ++
     "            _ = Cancel.closeToken tk\n" ++
     "            ok = case resC\n" ++
     "              | Err Http.HttpCancelled -> True\n" ++
     "              | _ -> False\n" ++
     "        in (sc, ok))\n" ++
     "      dtCancel = Time.monotonicMs () - t1\n" ++
     "      okCancel = cancelOk && (dtCancel < 1000)\n" ++
     "      -- Header CRLF injection rejected cleanly without leaking handle\n" ++
     "      badHdrs = [(\"X-Bad\", \"val\\r\\nInjected: 1\")]\n" ++
     "      okInjectRej = case Http.request &\"GET\" &postUrl &badHdrs &[] &tok 2000\n" ++
     "        | Err (Http.HttpInvalidRequest _) -> True\n" ++
     "        | _ -> False\n" ++
     "      _ = Cancel.closeToken tok\n" ++
     "      _ = Cancel.closeTrigger trig\n" ++
     "  in Ok (okPost && okStream && okTimeout && okCancel && okInjectRej)\n\n" ++
     "main : Console -> Console\n" ++
     "main c =\n" ++
     "  case Process.args ()\n" ++
     "    | Err _ -> Console.print c &\"args_err\"\n" ++
     "    | Ok argv ->\n" ++
     "      case Array.length &argv < 2\n" ++
     "        | True -> Console.print c &\"missing_url\"\n" ++
     "        | False ->\n" ++
     "          let url = copy (Array.get &argv 1)\n" ++
     "          in case runNetTest &url\n" ++
     "            | Ok True -> Console.print c &\"libs_net_ok\"\n" ++
     "            | Ok False -> Console.print c &\"libs_net_false\"\n" ++
     "            | Err e -> Console.print c &(Http.errorToString &e)\n")
  let netTestBin : System.FilePath := "out/block4_net_test_bin"
  let netBuild <- IO.Process.output { cmd := xylemBin.toString, args := #["build", (netTestRoot / "src" / "Main.xy").toString, "-o", netTestBin.toString] }
  if netBuild.exitCode != 0 then
    throw <| IO.userError s!"FAIL [stage9_block4_net_build]: exit={netBuild.exitCode}\nstderr: {netBuild.stderr}"
  let netHarnessPy : String :=
    "import http.server, socketserver, threading, time, subprocess, os, sys\n" ++
    "class H(http.server.BaseHTTPRequestHandler):\n" ++
    "    protocol_version = 'HTTP/1.1'\n" ++
    "    def log_message(self, fmt, *args): pass\n" ++
    "    def do_POST(self):\n" ++
    "        n = int(self.headers.get('Content-Length', '0'))\n" ++
    "        body = self.rfile.read(n).decode('utf-8', errors='replace')\n" ++
    "        key = self.headers.get('X-Xylem-Key', '')\n" ++
    "        out = f'key={key}|body={body}'.encode('utf-8')\n" ++
    "        self.send_response(201)\n" ++
    "        self.send_header('X-Reply-Tag', 'xylem-ok')\n" ++
    "        self.send_header('Content-Length', str(len(out)))\n" ++
    "        self.end_headers()\n" ++
    "        self.wfile.write(out)\n" ++
    "    def do_GET(self):\n" ++
    "        if self.path == '/stream':\n" ++
    "            self.send_response(200)\n" ++
    "            self.send_header('Transfer-Encoding', 'chunked')\n" ++
    "            self.send_header('Content-Type', 'text/plain')\n" ++
    "            self.end_headers()\n" ++
    "            for part in [b'chunk1\\n', b'chunk2\\n', b'chunk3\\n']:\n" ++
    "                self.wfile.write(f'{len(part):x}\\r\\n'.encode() + part + b'\\r\\n')\n" ++
    "                self.wfile.flush()\n" ++
    "                time.sleep(0.05)\n" ++
    "            self.wfile.write(b'0\\r\\n\\r\\n')\n" ++
    "            self.wfile.flush()\n" ++
    "        elif self.path == '/slow':\n" ++
    "            self.send_response(200)\n" ++
    "            self.send_header('Transfer-Encoding', 'chunked')\n" ++
    "            self.end_headers()\n" ++
    "            try:\n" ++
    "                self.wfile.write(b'5\\r\\nstart\\r\\n')\n" ++
    "                self.wfile.flush()\n" ++
    "                time.sleep(2.0)\n" ++
    "                self.wfile.write(b'0\\r\\n\\r\\n')\n" ++
    "                self.wfile.flush()\n" ++
    "            except BrokenPipeError:\n" ++
    "                pass\n" ++
    "        else:\n" ++
    "            self.send_response(404)\n" ++
    "            self.send_header('Content-Length', '0')\n" ++
    "            self.end_headers()\n" ++
    "class S(socketserver.ThreadingMixIn, http.server.HTTPServer):\n" ++
    "    daemon_threads = True\n" ++
    "srv = S(('127.0.0.1', 0), H)\n" ++
    "port = srv.server_address[1]\n" ++
    "threading.Thread(target=srv.serve_forever, daemon=True).start()\n" ++
    "try:\n" ++
    "    env = dict(os.environ); env['XYLEM_CHECK_LEAKS'] = '1'\n" ++
    "    r = subprocess.run([sys.argv[1], f'http://127.0.0.1:{port}'], capture_output=True, text=True, env=env, timeout=15)\n" ++
    "    sys.stdout.write(r.stdout); sys.stderr.write(r.stderr); sys.exit(r.returncode)\n" ++
    "finally:\n" ++
    "    srv.shutdown(); srv.server_close()\n"
  let netRun <- IO.Process.output { cmd := "python3", args := #["-c", netHarnessPy, netTestBin.toString] }
  if netRun.exitCode != 0 || netRun.stdout != "libs_net_ok\n" then
    throw <| IO.userError s!"FAIL [stage9_block4_net_run]: exit={netRun.exitCode} stdout=`{netRun.stdout}` stderr=`{netRun.stderr}`"

  -- Real encrypted HTTPS/TLS verification + `Net.Sse` incremental streaming test (offline ephemeral CA cert)
  let tlsTestRoot : System.FilePath := "out/stage9_tls_sse_test"
  IO.FS.createDirAll (tlsTestRoot / "src")
  IO.FS.writeFile (tlsTestRoot / "xylem.toml")
    ("[package]\nname = \"stage9_tls_sse_test\"\nentry = \"src/Main.xy\"\n\n" ++
     "[dependencies]\nnet = \"../../libs/net\"\n")
  IO.FS.writeFile (tlsTestRoot / "src" / "Main.xy")
    ("shell module Main exposing (main)\n" ++
     "import Std.Cancel exposing (CancelToken)\nimport Std.Process\nimport Net.Http\n" ++
     "import Net.Sse\n\n" ++
     "streamSseLoop : &Http.HttpStream -> &CancelToken -> Sse.SseParser -> Array Sse.SseEvent -> Result Http.HttpError (Array Sse.SseEvent)\n" ++
     "partial streamSseLoop st tok parser acc =\n" ++
     "  let ch = try Http.readChunk st 4096 tok 5000\n" ++
     "  in case Array.length &ch == 0\n" ++
     "    | True -> Ok (Array.append acc (Sse.finish parser))\n" ++
     "    | False ->\n" ++
     "      let (parser2, evs) = Sse.feedBytes parser &ch\n" ++
     "      in streamSseLoop st tok parser2 (Array.append acc evs)\n\n" ++
     "runTlsTest : &String -> &String -> Result Http.HttpError Bool\n" ++
     "runTlsTest httpsUrl caPath =\n" ++
     "  let okUnit = Sse.test_sse_parser ()\n" ++
     "      (trig, tok) = Cancel.new ()\n" ++
     "      defer Cancel.closeTrigger trig\n" ++
     "      defer Cancel.closeToken tok\n" ++
     "      okRejected = case Http.get httpsUrl &tok 5000\n" ++
     "        | Err (Http.HttpTransportError _ _) -> True\n" ++
     "        | _ -> False\n" ++
     "      st = try Http.openStreamWithCa &\"GET\" httpsUrl &[] &[] caPath 5000\n" ++
     "      defer Http.close st\n" ++
     "      evs = try streamSseLoop &st &tok (Sse.new ()) []\n" ++
     "      code = Http.status &st\n" ++
     "      _ = Http.close st\n" ++
     "      okEvs = (code == 200) && (Array.length &evs == 2)\n" ++
     "           && (copy (Array.get &evs 0) == Sse.SseEvent { event = \"token\", payload = \"hello\", id = \"1\" })\n" ++
     "           && (copy (Array.get &evs 1) == Sse.SseEvent { event = \"message\", payload = \"[DONE]\", id = \"1\" })\n" ++
     "      _ = Cancel.closeToken tok\n" ++
     "      _ = Cancel.closeTrigger trig\n" ++
     "  in Ok (okUnit && okRejected && okEvs)\n\n" ++
     "main : Console -> Console\n" ++
     "main c =\n" ++
     "  case Process.args ()\n" ++
     "    | Err _ -> Console.print c &\"args_err\"\n" ++
     "    | Ok argv ->\n" ++
     "      case Array.length &argv < 3\n" ++
     "        | True -> Console.print c &\"missing_args\"\n" ++
     "        | False ->\n" ++
     "          let url = copy (Array.get &argv 1)\n" ++
     "              ca  = copy (Array.get &argv 2)\n" ++
     "          in case runTlsTest &url &ca\n" ++
     "            | Ok True -> Console.print c &\"tls_sse_ok\"\n" ++
     "            | Ok False -> Console.print c &\"tls_sse_false\"\n" ++
     "            | Err e -> Console.print c &(Http.errorToString &e)\n")
  let tlsTestBin : System.FilePath := "out/stage9_tls_sse_bin"
  let tlsBuild <- IO.Process.output { cmd := xylemBin.toString, args := #["build", (tlsTestRoot / "src" / "Main.xy").toString, "-o", tlsTestBin.toString] }
  if tlsBuild.exitCode != 0 then
    throw <| IO.userError s!"FAIL [stage9_tls_sse_build]: exit={tlsBuild.exitCode}\nstderr: {tlsBuild.stderr}"
  let tlsHarnessPy : String :=
    "import http.server, socketserver, ssl, threading, time, subprocess, tempfile, os, sys\n" ++
    "with tempfile.TemporaryDirectory() as td:\n" ++
    "    cfg = os.path.join(td, 'openssl.cnf')\n" ++
    "    cert = os.path.join(td, 'cert.pem')\n" ++
    "    key = os.path.join(td, 'key.pem')\n" ++
    "    with open(cfg, 'w') as f:\n" ++
    "        f.write('[req]\\ndistinguished_name = dn\\nx509_extensions = v3_req\\nprompt = no\\n[dn]\\nCN = 127.0.0.1\\n[v3_req]\\nbasicConstraints = CA:TRUE\\nsubjectAltName = IP:127.0.0.1, DNS:localhost\\n')\n" ++
    "    subprocess.run(['openssl', 'req', '-x509', '-newkey', 'rsa:2048', '-nodes', '-keyout', key, '-out', cert, '-days', '1', '-config', cfg, '-extensions', 'v3_req'], check=True, capture_output=True)\n" ++
    "    class H(http.server.BaseHTTPRequestHandler):\n" ++
    "        protocol_version = 'HTTP/1.1'\n" ++
    "        def log_message(self, fmt, *args): pass\n" ++
    "        def do_GET(self):\n" ++
    "            self.send_response(200)\n" ++
    "            self.send_header('Content-Type', 'text/event-stream')\n" ++
    "            self.send_header('Transfer-Encoding', 'chunked')\n" ++
    "            self.end_headers()\n" ++
    "            for part in [b'event: token\\nid: 1\\ndata: hel', b'lo\\n\\n', b'data: [DONE]\\n\\n']:\n" ++
    "                self.wfile.write(f'{len(part):x}\\r\\n'.encode() + part + b'\\r\\n')\n" ++
    "                self.wfile.flush()\n" ++
    "                time.sleep(0.03)\n" ++
    "            self.wfile.write(b'0\\r\\n\\r\\n')\n" ++
    "            self.wfile.flush()\n" ++
    "    class S(socketserver.ThreadingMixIn, http.server.HTTPServer):\n" ++
    "        daemon_threads = True\n" ++
    "    srv = S(('127.0.0.1', 0), H)\n" ++
    "    ctx = ssl.SSLContext(ssl.PROTOCOL_TLS_SERVER)\n" ++
    "    ctx.load_cert_chain(certfile=cert, keyfile=key)\n" ++
    "    srv.socket = ctx.wrap_socket(srv.socket, server_side=True)\n" ++
    "    port = srv.server_address[1]\n" ++
    "    threading.Thread(target=srv.serve_forever, daemon=True).start()\n" ++
    "    try:\n" ++
    "        env = dict(os.environ); env['XYLEM_CHECK_LEAKS'] = '1'\n" ++
    "        r = subprocess.run([sys.argv[1], f'https://127.0.0.1:{port}/sse', cert], capture_output=True, text=True, env=env, timeout=15)\n" ++
    "        sys.stdout.write(r.stdout); sys.stderr.write(r.stderr); sys.exit(r.returncode)\n" ++
    "    finally:\n" ++
    "        srv.shutdown(); srv.server_close()\n"
  let tlsRun <- IO.Process.output { cmd := "python3", args := #["-c", tlsHarnessPy, tlsTestBin.toString] }
  if tlsRun.exitCode != 0 || tlsRun.stdout != "tls_sse_ok\n" then
    throw <| IO.userError s!"FAIL [stage9_tls_sse_run]: exit={tlsRun.exitCode} stdout=`{tlsRun.stdout}` stderr=`{tlsRun.stderr}`"

  -- Block D end-to-end tests:
  -- 1. Pure Xylem immediate-mode UI library (`libs/ui`, diamond dep on `libs/platform`, zero C code)
  let uiTest <- IO.Process.output
    { cmd := xylemBin.toString
    , args := #["test", "libs/ui/src/Ui/Font.xy", "libs/ui/src/Ui/Widgets.xy"] }
  if uiTest.exitCode != 0
      || !containsSubstr uiTest.stdout "PASS Ui.Font.test_ui_font"
      || !containsSubstr uiTest.stdout "PASS Ui.Widgets.test_ui_widgets" then
    throw <| IO.userError s!"FAIL [block_d_ui_test]: exit={uiTest.exitCode} stdout=`{uiTest.stdout}` stderr=`{uiTest.stderr}`"

  -- 2. Demo 1: Standalone pure Xylem CLI utility (`examples/json_cli`)
  -- The build below must run the strict verifier, including the library calls in Core.Query.
  let manifest := parseManifest (<- IO.FS.readFile "examples/json_cli/xylem.toml")
  expect "json_cli requires strict core verification" (manifest.toOption.any (·.noTrapsInCore))
  let jsonCliUnit <- IO.Process.output
    { cmd := xylemBin.toString
    , args := #["test", "examples/json_cli/src/Core/Query.xy"] }
  if jsonCliUnit.exitCode != 0 || !containsSubstr jsonCliUnit.stdout "PASS Core.Query.test_query_stats_and_path" then
    throw <| IO.userError s!"FAIL [block_d_json_cli_test]: exit={jsonCliUnit.exitCode} stdout=`{jsonCliUnit.stdout}` stderr=`{jsonCliUnit.stderr}`"
  let jsonCliBin : System.FilePath := "out/test_json_cli_bin"
  let jsonCliBuild <- IO.Process.output
    { cmd := xylemBin.toString
    , args := #["build", "examples/json_cli/src/Main.xy", "-o", jsonCliBin.toString] }
  if jsonCliBuild.exitCode != 0 then
    throw <| IO.userError s!"FAIL [block_d_json_cli_build]: exit={jsonCliBuild.exitCode}\nstderr: {jsonCliBuild.stderr}"
  let jsonDir : System.FilePath := "out/test_json_cli_fixtures"
  IO.FS.createDirAll jsonDir
  IO.FS.writeFile (jsonDir / "good.json") "{\"server\":{\"host\":\"xylem.dev\",\"port\":443},\"features\":[\"core\",\"metal\"],\"ok\":true}\n"
  IO.FS.writeFile (jsonDir / "broken.json") "{bad json\n"
  let jcStats <- IO.Process.output
    { cmd := jsonCliBin.toString, args := #["stats", (jsonDir / "good.json").toString], env := leakEnv }
  if jcStats.exitCode != 0 || jcStats.stdout != "nodes=8 objects=2 arrays=1 strings=3 numbers=1 bools=1 nulls=0\n" then
    throw <| IO.userError s!"FAIL [block_d_json_cli_stats]: exit={jcStats.exitCode} stdout=`{jcStats.stdout}` stderr=`{jcStats.stderr}`"
  let jcQueryEq <- IO.Process.output
    { cmd := jsonCliBin.toString, args := #["query", (jsonDir / "good.json").toString, "--key=server.host"], env := leakEnv }
  if jcQueryEq.exitCode != 0 || jcQueryEq.stdout != "\"xylem.dev\"\n" then
    throw <| IO.userError s!"FAIL [block_d_json_cli_query_eq]: exit={jcQueryEq.exitCode} stdout=`{jcQueryEq.stdout}` stderr=`{jcQueryEq.stderr}`"
  let jcQuerySp <- IO.Process.output
    { cmd := jsonCliBin.toString, args := #["query", (jsonDir / "good.json").toString, "--key", "server.port"], env := leakEnv }
  if jcQuerySp.exitCode != 0 || jcQuerySp.stdout != "443\n" then
    throw <| IO.userError s!"FAIL [block_d_json_cli_query_sp]: exit={jcQuerySp.exitCode} stdout=`{jcQuerySp.stdout}` stderr=`{jcQuerySp.stderr}`"
  let jcMissing <- IO.Process.output
    { cmd := jsonCliBin.toString, args := #["query", (jsonDir / "good.json").toString, "--key=server.nope"], env := leakEnv }
  if jcMissing.exitCode != 1 || !containsSubstr jcMissing.stderr "key not found: server.nope" then
    throw <| IO.userError s!"FAIL [block_d_json_cli_missing]: exit={jcMissing.exitCode} stdout=`{jcMissing.stdout}` stderr=`{jcMissing.stderr}`"
  let jcScan <- IO.Process.output
    { cmd := jsonCliBin.toString, args := #["scan", jsonDir.toString], env := leakEnv }
  if jcScan.exitCode != 1 || jcScan.stdout != "valid=1 invalid=1\n" then
    throw <| IO.userError s!"FAIL [block_d_json_cli_scan]: exit={jcScan.exitCode} stdout=`{jcScan.stdout}` stderr=`{jcScan.stderr}`"
  let jcUsage <- IO.Process.output { cmd := jsonCliBin.toString, args := #[], env := leakEnv }
  if jcUsage.exitCode != 2 || !containsSubstr jcUsage.stderr "usage: json_cli" then
    throw <| IO.userError s!"FAIL [block_d_json_cli_usage]: exit={jcUsage.exitCode} stderr=`{jcUsage.stderr}`"

  -- 3. Demo 2: 100% Pure Xylem verified GUI + Game app (`examples/gui_game_demo`, zero per-app C/FFI!)
  let guiVerify <- IO.Process.output
    { cmd := xylemBin.toString
    , args := #["verify", "examples/gui_game_demo/src/Main.xy"] }
  if guiVerify.exitCode != 0 || !containsSubstr guiVerify.stdout "verified: Core.Game (core, 11/11 obligations, 15 theorem(s))" then
    throw <| IO.userError s!"FAIL [block_d_gui_verify]: exit={guiVerify.exitCode} stdout=`{guiVerify.stdout}` stderr=`{guiVerify.stderr}`"
  let guiUnit <- IO.Process.output
    { cmd := xylemBin.toString
    , args := #["test", "examples/gui_game_demo/src/Core/Game.xy", "examples/gui_game_demo/src/Format/Scene.xy"] }
  if guiUnit.exitCode != 0
      || !containsSubstr guiUnit.stdout "PASS Core.Game.test_game_rules"
      || !containsSubstr guiUnit.stdout "PASS Format.Scene.test_scene_build" then
    throw <| IO.userError s!"FAIL [block_d_gui_test]: exit={guiUnit.exitCode} stdout=`{guiUnit.stdout}` stderr=`{guiUnit.stderr}`"
  let guiBin : System.FilePath := "out/test_gui_game_demo_bin"
  let guiBuild <- IO.Process.output
    { cmd := xylemBin.toString
    , args := #["build", "examples/gui_game_demo/src/Main.xy", "-o", guiBin.toString] }
  if guiBuild.exitCode != 0 then
    throw <| IO.userError s!"FAIL [block_d_gui_build]: exit={guiBuild.exitCode}\nstderr: {guiBuild.stderr}"
  let guiRun <- IO.Process.output
    { cmd := guiBin.toString, args := #["--headless"], env := leakEnv }
  if guiRun.exitCode != 0
      || (!containsSubstr guiRun.stdout "gui_demo_ok:backend=metal:score=25:hp=85:verts="
          && !containsSubstr guiRun.stdout "gui_demo_ok:backend=cpu:score=25:hp=85:verts=") then
    throw <| IO.userError s!"FAIL [block_d_gui_headless_run]: exit={guiRun.exitCode} stdout=`{guiRun.stdout}` stderr=`{guiRun.stderr}`"
  if !(<- System.FilePath.pathExists "out/gui_game_frame.qoi") || !(<- System.FilePath.pathExists "out/gui_game_sfx.wav") then
    throw <| IO.userError "FAIL [block_d_gui_outputs]: expected out/gui_game_frame.qoi and out/gui_game_sfx.wav"

  -- 4. Demo 3: Classic Snake game (`examples/snake`, 100% pure Xylem, zero C code, `no_traps_in_core = true`!)
  let snakeVerify <- IO.Process.output
    { cmd := xylemBin.toString
    , args := #["verify", "examples/snake/src/Main.xy"] }
  if snakeVerify.exitCode != 0
      || !containsSubstr snakeVerify.stdout "verified: Core.Rules (core, 9/9 obligations, 17 theorem(s))"
      || !containsSubstr snakeVerify.stdout "verified: Core.Game (core, 26/26 obligations, 59 theorem(s))"
      || !containsSubstr snakeVerify.stdout "verified: Core.History (core, 28/28 obligations, 50 theorem(s))"
      || !containsSubstr snakeVerify.stdout "verified: Core.Play (core, 4/4 obligations, 18 theorem(s))" then
    throw <| IO.userError s!"FAIL [snake_verify]: exit={snakeVerify.exitCode} stdout=`{snakeVerify.stdout}` stderr=`{snakeVerify.stderr}`"
  let snakeUnit <- IO.Process.output
    { cmd := xylemBin.toString
    , args := #["test", "examples/snake/src/Core/Rules.xy", "examples/snake/src/Core/Game.xy",
                "examples/snake/src/Core/Play.xy", "examples/snake/src/Core/History.xy",
                "examples/snake/src/Format/Recording.xy", "examples/snake/src/Format/Inspect.xy",
                "examples/snake/src/Format/Input.xy", "examples/snake/src/Format/Render.xy"] }
  if snakeUnit.exitCode != 0
      || !containsSubstr snakeUnit.stdout "PASS Core.Rules.test_snake_rules"
      || !containsSubstr snakeUnit.stdout "PASS Core.Game.test_snake_gameplay"
      || !containsSubstr snakeUnit.stdout "PASS Core.Game.test_snake_tail"
      || !containsSubstr snakeUnit.stdout "PASS Core.Game.test_snake_replay"
      || !containsSubstr snakeUnit.stdout "PASS Core.Game.test_snake_food"
      || !containsSubstr snakeUnit.stdout "PASS Core.Play.test_play_record"
      || !containsSubstr snakeUnit.stdout "PASS Core.Play.test_play_clock"
      || !containsSubstr snakeUnit.stdout "PASS Core.History.test_history"
      || !containsSubstr snakeUnit.stdout "PASS Format.Inspect.test_inspect"
      || !containsSubstr snakeUnit.stdout "PASS Format.Recording.test_recording"
      || !containsSubstr snakeUnit.stdout "PASS Format.Input.test_snake_keys"
      || !containsSubstr snakeUnit.stdout "PASS Format.Render.test_snake_render" then
    throw <| IO.userError s!"FAIL [snake_test]: exit={snakeUnit.exitCode} stdout=`{snakeUnit.stdout}` stderr=`{snakeUnit.stderr}`"
  let snakeBin : System.FilePath := "out/snake"
  let snakeBuild <- IO.Process.output
    { cmd := xylemBin.toString
    , args := #["build", "examples/snake/src/Main.xy", "-o", snakeBin.toString] }
  if snakeBuild.exitCode != 0 then
    throw <| IO.userError s!"FAIL [snake_build]: exit={snakeBuild.exitCode}\nstderr: {snakeBuild.stderr}"
  let snakeRun <- IO.Process.output
    { cmd := snakeBin.toString, args := #["--headless"], env := leakEnv }
  if snakeRun.exitCode != 0
      || (!containsSubstr snakeRun.stdout "snake_ok:backend=metal:score=10:len=4:verts="
          && !containsSubstr snakeRun.stdout "snake_ok:backend=cpu:score=10:len=4:verts=") then
    throw <| IO.userError s!"FAIL [snake_headless_run]: exit={snakeRun.exitCode} stdout=`{snakeRun.stdout}` stderr=`{snakeRun.stderr}`"
  if !(<- System.FilePath.pathExists "out/snake_frame.qoi") then
    throw <| IO.userError "FAIL [snake_outputs]: expected out/snake_frame.qoi"
  let recording <- IO.Process.output
    { cmd := "python3", args := #["Tests/GameRecording.py", snakeBin.toString] }
  if recording.exitCode != 0 then
    throw <| IO.userError s!"FAIL [snake_recording]: {recording.stderr}{recording.stdout}"
  IO.print recording.stdout

  -- Discriminating runtime regression test 1 (surfaced by stateful libFuzzer + ASan on runtime/xylem_rt.c):
  -- `xylem_debug_float` previously formatted `%f` into `char buf[64]` and passed the untruncated `snprintf`
  -- return length `n` to `xylem_str_from_lit`, causing a stack-buffer-over-read for any finite `|v| >= 1e56`.
  -- Now uses shortest round-trip Dragon4 formatting across `String.fromFloat`, `Float.debug`, and `Vec*.debug`.
  let bigFloatSrc :=
    "shell module FuzzRegBigFloat exposing (main)\n\n" ++
    "record BigF = { v : Float, q : Vec4 } deriving (Debug)\n\n" ++
    "main : Console -> Console\n" ++
    "main c =\n" ++
    "  let s100 = String.fromFloat 1.0e100\n" ++
    "      sMax = String.fromFloat (-1.7976931348623157e308)\n" ++
    "      bf = BigF { v = 1.0e100, q = Vec4.new 3.4e38f32 (-3.4e38f32) 1.0f32 0.0f32 }\n" ++
    "      dbg = BigF.debug &bf\n" ++
    "      okFmt = (s100 == \"1e100\") && (sMax == \"-1.7976931348623157e308\") && (String.length &dbg > 40)\n" ++
    "      c = Console.print c &s100\n" ++
    "      c = Console.print c &sMax\n" ++
    "      c = Console.print c &(case okFmt\n" ++
    "            | True -> \"big_float_ok\"\n" ++
    "            | False -> \"big_float_bad\")\n" ++
    "  in c\n"
  runNativeCase tc "fuzz_reg_rt_debug_float_large_no_stack_overflow"
    [("FuzzRegBigFloat.xy", bigFloatSrc)] []
    "1e100\n-1.7976931348623157e308\nbig_float_ok\n"

  -- Discriminating runtime regression test 2 (surfaced by stateful libFuzzer on runtime/xylem_rt.c):
  -- `xylem_qsort_str_cmp` previously returned `xylem_str_cmp(sa, sb)` (Xylem Ordering tag 0/1/2) directly
  -- to C `qsort` instead of `xylem_str_cmp(sa, sb) - 1` (-1/0/+1), breaking `Dir.list` alphabetical sort.
  let dirSortSrc :=
    "shell module FuzzRegDirSort exposing (main)\n\n" ++
    "import Std.Dir\n\ntouchFile : &String -> &String -> Result IoError Unit\n" ++
    "touchFile dir name =\n" ++
    "  let p = String.append (copy dir) (String.append \"/\" (copy name))\n" ++
    "      f = try File.openWrite &p\n" ++
    "      defer File.close f\n" ++
    "      _ = File.close f\n" ++
    "  in Ok ()\n\n" ++
    "rmFile : &String -> &String -> Result IoError Unit\n" ++
    "rmFile dir name =\n" ++
    "  let p = String.append (copy dir) (String.append \"/\" (copy name))\n" ++
    "  in File.remove &p\n\n" ++
    "joinLoop : &(Array String) -> Int -> String -> String\n" ++
    "partial joinLoop xs idx acc =\n" ++
    "  case idx >= Array.length xs\n" ++
    "    | True -> acc\n" ++
    "    | False ->\n" ++
    "      let item = copy (Array.get xs idx)\n" ++
    "          next = case idx == 0\n" ++
    "            | True -> item\n" ++
    "            | False -> String.append acc (String.append \",\" item)\n" ++
    "      in joinLoop xs (idx + 1) next\n\n" ++
    "runSortTest : &String -> Result IoError String\n" ++
    "runSortTest dir =\n" ++
    "  let try Dir.createAll dir\n" ++
    "      try touchFile dir &\"z01.txt\"\n" ++
    "      try touchFile dir &\"b02.txt\"\n" ++
    "      try touchFile dir &\"aa03.txt\"\n" ++
    "      try touchFile dir &\"m04.txt\"\n" ++
    "      try touchFile dir &\"a05.txt\"\n" ++
    "      try touchFile dir &\"006.txt\"\n" ++
    "      try touchFile dir &\"zz07.txt\"\n" ++
    "      try touchFile dir &\"k08.txt\"\n" ++
    "      try touchFile dir &\"c09.txt\"\n" ++
    "      try touchFile dir &\"p10.txt\"\n" ++
    "      try touchFile dir &\"d11.txt\"\n" ++
    "      try touchFile dir &\"q12.txt\"\n" ++
    "      entries = try Dir.list dir\n" ++
    "      joined = joinLoop &entries 0 \"\"\n" ++
    "      try rmFile dir &\"z01.txt\"\n" ++
    "      try rmFile dir &\"b02.txt\"\n" ++
    "      try rmFile dir &\"aa03.txt\"\n" ++
    "      try rmFile dir &\"m04.txt\"\n" ++
    "      try rmFile dir &\"a05.txt\"\n" ++
    "      try rmFile dir &\"006.txt\"\n" ++
    "      try rmFile dir &\"zz07.txt\"\n" ++
    "      try rmFile dir &\"k08.txt\"\n" ++
    "      try rmFile dir &\"c09.txt\"\n" ++
    "      try rmFile dir &\"p10.txt\"\n" ++
    "      try rmFile dir &\"d11.txt\"\n" ++
    "      try rmFile dir &\"q12.txt\"\n" ++
    "      try File.remove dir\n" ++
    "  in Ok joined\n\n" ++
    "main : Console -> Console\n" ++
    "main c =\n" ++
    "  let res = case runSortTest &\"out/fuzz_reg_dir_sort_tmp\"\n" ++
    "        | Ok s -> s\n" ++
    "        | Err e -> IoError.debug &e\n" ++
    "  in Console.print c &res\n"
  runNativeCase tc "fuzz_reg_rt_dir_list_sorted_order"
    [("FuzzRegDirSort.xy", dirSortSrc)] []
    "006.txt,a05.txt,aa03.txt,b02.txt,c09.txt,d11.txt,k08.txt,m04.txt,p10.txt,q12.txt,z01.txt,zz07.txt\n"

  -- Linear `SlotMap.update` & `CompactSlotMap.update` native test (-O3 + ASan/UBSan + zero leaks)
  let linearUpdSrc :=
    "shell module LinearSlotMapUpd exposing (Ticket(..), main)\n\n" ++
    "import Std.SlotMap\nimport Std.CompactSlotMap\n\nlinear record Ticket = { id : Int, tag : String }\n\n" ++
    "bumpTicket : Ticket -> Ticket\n" ++
    "bumpTicket t =\n" ++
    "  let Ticket { id, tag } = t\n" ++
    "  in Ticket { id = id + 100, tag = String.append tag \"+\" }\n\n" ++
    "consumeTicket : Int -> Ticket -> Int\n" ++
    "consumeTicket acc t =\n" ++
    "  let Ticket { id, tag } = t\n" ++
    "  in acc + id + String.length &tag\n\n" ++
    "main : Console -> Console\n" ++
    "main c =\n" ++
    "  let sm = SlotMap.new ()\n" ++
    "      (sm, id1) = SlotMap.insert sm (Ticket { id = 7, tag = \"go\" })\n" ++
    "      (sm, ok1) = SlotMap.update sm id1 bumpTicket\n" ++
    "      total1 = SlotMap.drain sm 0 consumeTicket\n" ++
    "      csm = CompactSlotMap.new ()\n" ++
    "      (csm, cid1) = CompactSlotMap.insert csm (Ticket { id = 9, tag = \"ok\" })\n" ++
    "      (csm, ok2) = CompactSlotMap.update csm cid1 bumpTicket\n" ++
    "      total2 = CompactSlotMap.drain csm 0 consumeTicket\n" ++
    "      c = Console.print c &(String.fromInt (case ok1 && ok2\n" ++
    "            | True -> total1 * 1000 + total2\n" ++
    "            | False -> -1))\n" ++
    "  in c\n"
  runNativeCase tc "slotmap_update_linear_elements"
    [("LinearSlotMapUpd.xy", linearUpdSrc)] []
    "110112\n"

private def assertVerifyOk (name : String) (xySrc : String) (holSrc : String)
    (minObligations : Nat) (minTheorems : Nat) : IO Unit := do
  match verifyModulesWithProof [(s!"{name}.xy", xySrc)] s!"{name}.hol" holSrc with
  | .error e =>
    throw <| IO.userError s!"FAIL [{name}]: expected verification success, got:\n  {e}"
  | .ok rep =>
    if rep.obligationsTotal < minObligations then
      throw <| IO.userError s!"FAIL [{name}]: expected at least {minObligations} obligation(s), got {rep.obligationsTotal}"
    if rep.layer == .core && rep.obligationsProved != rep.obligationsTotal then
      throw <| IO.userError s!"FAIL [{name}]: core module proved {rep.obligationsProved}/{rep.obligationsTotal} obligations"
    if rep.theoremsProved.length < minTheorems then
      throw <| IO.userError s!"FAIL [{name}]: expected at least {minTheorems} proved theorem(s), got {rep.theoremsProved.length}"
    -- Independently audit EVERY produced LCF `Thm` has zero undischarged hypotheses!
    for (tname, th) in rep.theoremsProved do
      if !th.hyps.isEmpty then
        throw <| IO.userError s!"FAIL [{name}]: theorem `{tname}` has undischarged hypotheses!"

private def assertVerifyReject (name : String) (xySrc : String) (holSrc : String)
    (expectedSubstr : String) : IO Unit := do
  match verifyModulesWithProof [(s!"{name}.xy", xySrc)] s!"{name}.hol" holSrc with
  | .ok rep =>
    throw <| IO.userError s!"FAIL [{name}]: expected verification rejection containing `{expectedSubstr}`, but succeeded ({rep.obligationsProved}/{rep.obligationsTotal} obligations)"
  | .error e =>
    if !containsSubstr e expectedSubstr then
      throw <| IO.userError s!"FAIL [{name}]: expected error containing `{expectedSubstr}`, got:\n  {e}"

private def testMilestone4VerificationSuite : IO Unit := do
  -- === Positive LCF HOL / Isar Verification Tests ===

  -- 1. Safe arithmetic, bounded interval multiplication, call-site preconditions, & Isar commutativity theorem
  let safeArithXy :=
    "core module SafeArith exposing (safeAdd, safeMul, combo)\n\n" ++
    "safeAdd : Int -> Int -> Int\n" ++
    "safeAdd a b = a + b\n\n" ++
    "safeMul : Int -> Int -> Int\n" ++
    "safeMul a b = a * b\n\n" ++
    "combo : Int -> Int\n" ++
    "combo x = safeAdd (safeMul x 2) 10\n"
  let safeArithHol :=
    "proof SafeArith\n\n" ++
    "requires safeAdd (a : Int) (b : Int) : -1000000 <= a /\\ a <= 1000000 /\\ -1000000 <= b /\\ b <= 1000000\n" ++
    "requires safeMul (a : Int) (b : Int) : -1000 <= a /\\ a <= 1000 /\\ -1000 <= b /\\ b <= 1000\n" ++
    "requires combo (x : Int) : -100 <= x /\\ x <= 100\n\n" ++
    "discharge_all by simp [safeMul]\n\n" ++
    "theorem safeAdd_comm : forall (a : Int) (b : Int). safeAdd a b = safeAdd b a\n" ++
    "proof\n" ++
    "  fix a : Int\n" ++
    "  fix b : Int\n" ++
    "  unfold safeAdd\n" ++
    "  show a + b = b + a by arith\n" ++
    "qed\n"
  assertVerifyOk "m4_verify_safe_arith_and_precond" safeArithXy safeArithHol 4 5

  -- 2. Euclidean division/mod + short-circuit `&&` LHS assumption propagation!
  let euclidXy :=
    "core module SafeEuclid exposing (safeDiv, checkedRatio)\n\n" ++
    "safeDiv : Int -> Int -> Int\n" ++
    "safeDiv a b = a / b\n\n" ++
    "checkedRatio : Int -> Int -> Bool\n" ++
    "checkedRatio a b = (b != 0) && (b != -1) && (a / b >= 0)\n"
  let euclidHol :=
    "proof SafeEuclid\n\n" ++
    "requires safeDiv (a : Int) (b : Int) : b != 0 /\\ ~(a = i64Min /\\ b = -1)\n\n" ++
    "discharge_all by arith\n"
  assertVerifyOk "m4_verify_euclid_and_short_circuit" euclidXy euclidHol 2 2

  -- 3. Finite-only Float + Array/String bounds VCs + lifetime erasure (`&Array Int`, `&String`)
  let floatArrXy :=
    "core module SafeBounds exposing (safeSqrt, safeNeg, safeGet, safeByteAt)\n\n" ++
    "safeSqrt : Float -> Float\n" ++
    "safeSqrt x = Float.sqrt x\n\n" ++
    "safeNeg : Float -> Float\n" ++
    "safeNeg x = -x\n\n" ++
    "safeGet : &(Array Int) -> Int -> Int\n" ++
    "safeGet arr idx = copy (Array.get arr idx)\n\n" ++
    "safeByteAt : &String -> Int -> Byte\n" ++
    "safeByteAt s idx = String.byteAt s idx\n"
  let floatArrHol :=
    "proof SafeBounds\n\n" ++
    "requires safeSqrt (x : Float) : Float.le 0.0 x\n" ++
    "requires safeGet (arr : Array Int) (idx : Int) : 0 <= idx /\\ idx < Array.length arr\n" ++
    "requires safeByteAt (s : String) (idx : Int) : 0 <= idx /\\ idx < String.length s\n\n" ++
    "discharge_all by arith\n"
  assertVerifyOk "m4_verify_float_and_array" floatArrXy floatArrHol 4 4

  -- 4. `decreases` termination VCs + inductive overflow invariant + mutual recursion!
  let decXy :=
    "core module TotalLoop exposing (sumTo, isEven, isOdd)\n\n" ++
    "sumTo : Int -> Int -> Int\n" ++
    "sumTo n acc decreases n =\n" ++
    "  case n <= 0\n" ++
    "    | True -> acc\n" ++
    "    | False -> sumTo (n - 1) (acc + n)\n\n" ++
    "isEven : Int -> Bool\n" ++
    "isEven n decreases n =\n" ++
    "  case n <= 0\n" ++
    "    | True -> True\n" ++
    "    | False -> isOdd (n - 1)\n\n" ++
    "isOdd : Int -> Bool\n" ++
    "isOdd n decreases n =\n" ++
    "  case n <= 0\n" ++
    "    | True -> False\n" ++
    "    | False -> isEven (n - 1)\n"
  let decHol :=
    "proof TotalLoop\n\n" ++
    "requires sumTo (n : Int) (acc : Int) : 0 <= n /\\ n <= 1000 /\\ 0 <= acc /\\ acc + n * 1000 <= 1000000000\n" ++
    "requires isEven (n : Int) : 0 <= n\n" ++
    "requires isOdd (n : Int) : 0 <= n\n\n" ++
    "discharge_all by arith\n"
  assertVerifyOk "m4_verify_decreases_and_mutual" decXy decHol 10 10

  -- Independent recursive loops have independent measures. Starting an
  -- inner loop with a larger counter must still check its precondition.
  let nested := r#"core module Nested exposing (outer)

inner : Int -> Int
inner n decreases n =
  case
    | n <= 0 -> 0
    | otherwise -> inner (n - 1)

outer : Int -> Int
outer n decreases n =
  case
    | n <= 0 -> inner 100
    | otherwise -> outer (n - 1)
"#
  let nestedProof := "proof Nested\nrequires inner (n : Int) : 0 <= n\ndischarge_all by arith\n"
  assertVerifyOk "independent_measures" nested nestedProof 6 6
  assertVerifyReject "independent_precondition" (nested.replace "inner 100" "inner (-1)") nestedProof
    "outer_precondition_inner"
  assertVerifyReject "independent_argument" (nested.replace "inner 100" "inner (n - 1)") nestedProof
    "outer_int_overflow"

  -- 5. Structured Isar `cases`, `have`, `exact`, and `unfold` over `absVal`
  let absXy :=
    "core module AbsMod exposing (absVal)\n\n" ++
    "absVal : Int -> Int\n" ++
    "absVal x =\n" ++
    "  case x < 0\n" ++
    "    | True -> -x\n" ++
    "    | False -> x\n"
  let absHol :=
    "proof AbsMod\n\n" ++
    "requires absVal (x : Int) : x > i64Min\n\n" ++
    "discharge_all by arith\n\n" ++
    "theorem absVal_nonneg : forall (x : Int). absVal x >= 0\n" ++
    "proof\n" ++
    "  fix x : Int\n" ++
    "  unfold absVal\n" ++
    "  cases x < 0\n" ++
    "    case True =>\n" ++
    "      have hpos : -x >= 0 by arith\n" ++
    "      show (case | x < 0 -> -x | otherwise -> x) >= 0 by arith\n" ++
    "    case False =>\n" ++
    "      show (case | x < 0 -> -x | otherwise -> x) >= 0 by arith\n" ++
    "qed\n"
  assertVerifyOk "m4_verify_isar_cases_and_have" absXy absHol 1 2

  let xy := "core module G exposing (x)\nx : Int\nx = 1\n"
  let header := "proof G\ntheorem choice : "
  let nested := HolTerm.ite (.imp (.boolLit true) (.boolLit false)) (.intLit 1)
                  (.ite (.boolLit true) (.intLit 2) (.intLit 3))
  expect "renders guarded terms" (nested.render.startsWith "(case |")
  assertVerifyOk "hol_guard_roundtrip" xy
    (header ++ "(case\n | (True -> False) -> 1\n | True -> 2\n | otherwise -> 3) = " ++ nested.render ++ " by refl\n") 0 1
  assertVerifyOk "hol_guard_implication" xy
    (header ++ "True -> (case | True -> True | otherwise -> False) by arith\n") 0 1
  assertVerifyReject "hol_old_conditional" xy (header ++ "(if True then 1 else 2) = 1 by arith\n") "use `case |"
  assertVerifyReject "hol_guard_needs_default" xy (header ++ "(case | True -> 1) = 1 by arith\n") "otherwise"
  assertVerifyReject "hol_guard_missing_arrow" xy (header ++ "(case | True | otherwise -> 2) = 2 by arith\n") "after guard condition"
  assertVerifyReject "hol_guard_early_default" xy (header ++ "(case | otherwise -> 1 | True -> 2) = 1 by arith\n") "expected `)`"

  assertVerifyReject "hol_guard_condition_type" xy (header ++ "(case | 1 -> 2 | otherwise -> 3) = 2 by arith\n") "guard condition must be Bool"
  assertVerifyReject "hol_guard_branch_types" xy (header ++ "(case | True -> True | otherwise -> 3) = True by arith\n") "mismatched types"
  assertVerifyReject "hol_guard_false_goal" xy (header ++ "(case | False -> 3 | otherwise -> 4) = 3 by arith\n") "failed to discharge goal: ((case |"

  -- 6. Automatic structural ADT recursion + LCF structural `induction` theorem (Stage 5: `Box` erases cleanly in HOL!)
  let natXy :=
    "core module NatProof exposing (MyNat(..), addNat)\n\n" ++
    "data MyNat = Z | S (Box MyNat)\n\n" ++
    "addNat : MyNat -> MyNat -> MyNat\n" ++
    "addNat a b =\n" ++
    "  case a\n" ++
    "    | Z -> b\n" ++
    "    | S k -> S (Box.new (addNat (Box.unbox k) b))\n"
  let natHol :=
    "proof NatProof\n\n" ++
    "theorem addNat_right_zero : forall (n : MyNat). addNat n Z = n\n" ++
    "proof\n" ++
    "  induction n\n" ++
    "    case Z =>\n" ++
    "      unfold addNat\n" ++
    "      show Z = Z by refl\n" ++
    "    case S (k : MyNat) =>\n" ++
    "      unfold addNat\n" ++
    "      by simp\n" ++
    "qed\n\n" ++
    "theorem addNat_succ_zero_left : forall (k : MyNat). addNat (S Z) k = S k\n" ++
    "proof\n" ++
    "  fix k : MyNat\n" ++
    "  unfold addNat\n" ++
    "  unfold addNat\n" ++
    "  show S k = S k by refl\n" ++
    "qed\n"
  assertVerifyOk "m4_verify_structural_induction_adt" natXy natHol 0 2

  -- 7. Layer 2 `pure` optional proof file (zero mandatory trap VCs + lightweight theorem!)
  let pureXy :=
    "format module PureHelper exposing (inc, double)\n\n" ++
    "inc : Int -> Int\n" ++
    "inc x = x + 1\n\n" ++
    "double : Int -> Int\n" ++
    "double x = x + x\n"
  let pureHol :=
    "proof PureHelper\n\n" ++
    "theorem double_inc : forall (x : Int). double (inc x) = inc (inc (double x))\n" ++
    "proof\n" ++
    "  fix x : Int\n" ++
    "  by simp [double, inc]\n" ++
    "qed\n"
  match verifyModulesWithProof [("PureHelper.xy", pureXy)] "PureHelper.hol" pureHol with
  | .error e => throw <| IO.userError s!"FAIL [m4_verify_layer2_pure_optional_proof]: {e}"
  | .ok rep =>
    expect "format module has zero mandatory obligations" (rep.obligationsTotal == 0 && rep.obligationsProved == 0)
    expect "format module proved 1 lightweight theorem" (rep.theoremsProved.length == 1)

  -- === Adversarial Soundness Rejection Tests (LCF kernel & VC completeness cannot be cheated!) ===

  -- R1: Undischarged `core` overflow VC (no `requires` & no discharge)
  assertVerifyReject "m4_reject_undischarged_overflow_vc"
    "core module BadAdd exposing (add)\n\nadd : Int -> Int -> Int\nadd a b = a + b\n"
    "proof BadAdd\n"
    "undischarged Layer 1 `core` proof obligation"

  -- R2: Overflow VC cannot be discharged by `arith` without sufficient bounds
  assertVerifyReject "m4_reject_unprovable_overflow_vc"
    "core module BadAdd2 exposing (add)\n\nadd : Int -> Int -> Int\nadd a b = a + b\n"
    "proof BadAdd2\ndischarge_all by arith\n"
    "failed to discharge `add_int_overflow_1`"

  -- R3: `a / b` missing `~(a = i64Min /\ b = -1)` guard MUST be rejected!
  assertVerifyReject "m4_reject_div_missing_i64min_guard"
    "core module BadDiv exposing (badDiv)\n\nbadDiv : Int -> Int -> Int\nbadDiv a b = a / b\n"
    "proof BadDiv\nrequires badDiv (a : Int) (b : Int) : b != 0\ndischarge_all by arith\n"
    "failed to discharge `badDiv_div_by_zero_1`"

  -- R4: Caller violating callee `requires` precondition MUST be rejected!
  assertVerifyReject "m4_reject_caller_violates_precond"
    "core module BadCall exposing (safeDiv, caller)\n\nsafeDiv : Int -> Int -> Int\nsafeDiv a b = a / b\n\ncaller : Int -> Int -> Int\ncaller x y = safeDiv x y\n"
    "proof BadCall\nrequires safeDiv (a : Int) (b : Int) : b != 0 /\\ ~(a = i64Min /\\ b = -1)\ndischarge_all by arith\n"
    "failed to discharge `caller_precondition_safeDiv_1`"

  -- R5: Off-by-one `Array.get` bounds (`<=` instead of `<`) MUST be rejected!
  assertVerifyReject "m4_reject_array_oob_vc"
    "core module BadIdx exposing (badGet)\n\nbadGet : &(Array Int) -> Int -> Int\nbadGet arr i = copy (Array.get arr i)\n"
    "proof BadIdx\nrequires badGet (arr : Array Int) (i : Int) : 0 <= i /\\ i <= Array.length arr\ndischarge_all by arith\n"
    "failed to discharge `badGet_index_bounds_1`"

  -- R6: `decreases` missing `0 <= n` precondition MUST fail `decreases` VC!
  assertVerifyReject "m4_reject_bad_decreases_vc"
    "core module BadDec exposing (cd)\n\ncd : Int -> Int\ncd n decreases n =\n  case n == 0\n    | True -> 0\n    | False -> cd (n - 1)\n"
    "proof BadDec\ndischarge_all by arith\n"
    "failed to discharge"

  -- R7: False arithmetic theorem MUST be rejected!
  assertVerifyReject "m4_reject_false_theorem_arith"
    "core module Trivial exposing (idInt)\n\nidInt : Int -> Int\nidInt x = x\n"
    "proof Trivial\ntheorem bogus : forall (x : Int). x + 1 = x by arith\n"
    "arith failed to discharge goal"

  -- R8: Subtle false implication (`x > 0 -> x > 1`, counterexample `x = 1`) MUST be rejected!
  assertVerifyReject "m4_reject_false_theorem_implication"
    "core module Trivial2 exposing (idInt)\n\nidInt : Int -> Int\nidInt x = x\n"
    "proof Trivial2\ntheorem bogus2 : forall (x : Int). x > 0 -> x > 1 by arith\n"
    "arith failed to discharge goal"

  -- R9: Isar `show` with wrong formula MUST be rejected!
  assertVerifyReject "m4_reject_wrong_show_goal"
    "core module Trivial3 exposing (idInt)\n\nidInt : Int -> Int\nidInt x = x\n"
    "proof Trivial3\ntheorem badShow : forall (x : Int). x = x\nproof\n  fix x : Int\n  show x + 1 = x + 1 by arith\nqed\n"
    "does not match active goal"

  -- R10: Incomplete ADT induction (missing `S` branch) MUST be rejected!
  assertVerifyReject "m4_reject_missing_induction_branch"
    natXy
    "proof NatProof\ntheorem badInd : forall (n : MyNat). addNat n Z = n\nproof\n  induction n\n    case Z =>\n      by simp [addNat]\nqed\n"
    "missing induction branch for constructor `S`"

  -- R11: Wrong constructor field type in `induction` (`Bool` instead of `MyNat`) MUST be rejected by `Thm.adtInduction`!
  assertVerifyReject "m4_reject_wrong_induction_field_type"
    natXy
    "proof NatProof\ntheorem badIndTy : forall (n : MyNat). 0 = 0\nproof\n  induction n\n    case Z =>\n      by refl\n    case S (k : Bool) =>\n      by refl\nqed\n"
    "field types do not match constructor signature"

  -- R12: Mismatched proof header `proof OtherMod` MUST be rejected!
  assertVerifyReject "m4_reject_wrong_proof_header"
    "core module RealMod exposing (idInt)\n\nidInt : Int -> Int\nidInt x = x\n"
    "proof OtherMod\n"
    "does not match Xylem module `RealMod`"

  -- === Milestone 5 Soundness Regression Suite (HOL-0-1 .. HOL-0-6 & Kernel Hardening) ===

  -- R13 (HOL-0-1): ADT `case` with wildcard catch-all MUST expand all remaining ctors (never collapse to constant)!
  let colorWildXy :=
    "core module ColorWild exposing (Color(..), tag)\n\n" ++
    "data Color = Red | Blue | Green\n\n" ++
    "tag : Color -> Int\n" ++
    "tag c =\n" ++
    "  case c\n" ++
    "    | Red -> 1\n" ++
    "    | _ -> 2\n"
  assertVerifyReject "m5_reject_adt_wildcard_false_thm"
    colorWildXy
    "proof ColorWild\ntheorem false_tag : tag Blue = 1\nproof\n  unfold tag\n  by refl\nqed\n"
    "`refl` failed: `2` ≠ `1`"
  assertVerifyOk "m5_verify_adt_wildcard_true_thms"
    colorWildXy
    "proof ColorWild\ntheorem tag_red : tag Red = 1 by simp [tag]\ntheorem tag_blue : tag Blue = 2 by simp [tag]\ntheorem tag_green : tag Green = 2 by simp [tag]\n"
    0 3

  -- R14 (HOL-0-2): First-class trapping builtins MUST be rejected in Layer 1 `core`!
  assertVerifyReject "m5_reject_first_class_int_quot"
    "core module FcQuot exposing (main)\n\nmain : Int\nmain =\n  let f = Int.quot\n  in f 1 0\n"
    "proof FcQuot\ndischarge_all by arith\n"
    "trapping builtin"
  assertVerifyReject "m5_reject_first_class_array_get"
    "core module FcArrGet exposing (bad)\n\nbad : &(Array Int) -> Int\nbad a =\n  let f = Array.get\n  in copy (f a 99)\n"
    "proof FcArrGet\ndischarge_all by arith\n"
    "trapping builtin"
  assertVerifyReject "m5_reject_first_class_float_sqrt"
    "core module FcSqrt exposing (bad)\n\nbad : Float -> Float\nbad a =\n  let f = Float.sqrt\n  in f a\n"
    "proof FcSqrt\ndischarge_all by arith\n"
    "trapping builtin"

  -- R15 (HOL-0-3): Constructor pattern binder shadowing MUST NOT capture outer `let` or outer `requires`!
  assertVerifyReject "m5_reject_ctor_pattern_shadow_let"
    "core module ShadowCtor exposing (Wrap(..), boom)\n\ndata Wrap = Wrap Int\n\nboom : Wrap -> Int\nboom b =\n  let x = 5\n      y = x\n  in case b\n       | Wrap x -> (10 / x) + y - y\n"
    "proof ShadowCtor\ndischarge_all by arith\n"
    "failed to discharge `boom_div_by_zero_1`"
  assertVerifyReject "m5_reject_ctor_pattern_shadow_param_requires"
    "core module ShadowParam exposing (Wrap(..), boom)\n\ndata Wrap = Wrap Int\n\nboom : Int -> Wrap -> Int\nboom x b =\n  let y = x\n  in case b\n       | Wrap x -> (10 / x) + y - y\n"
    "proof ShadowParam\nrequires boom (x : Int) (b : Wrap) : x > 0 /\\ x < 100\ndischarge_all by arith\n"
    "failed to discharge `boom_div_by_zero_1`"

  -- R16 (HOL-0-4): First-class reference to a `requires`-guarded function MUST be rejected!
  assertVerifyReject "m5_reject_first_class_requires_bypass"
    "core module FcPrecond exposing (safeDiv, main)\n\nsafeDiv : Int -> Int -> Int\nsafeDiv a b = a / b\n\nmain : Int\nmain =\n  let g = safeDiv\n  in g 1 0\n"
    "proof FcPrecond\nrequires safeDiv (a : Int) (b : Int) : b != 0 /\\ ~(a = i64Min /\\ b = -1)\ndischarge_all by arith\n"
    "has a `requires` precondition and cannot be used as a first-class value"

  -- R17 (HOL-0-5): Lambda parameter shadowing MUST shadow outer `env` and universally quantify!
  assertVerifyReject "m5_reject_lambda_param_shadow_trap"
    "core module ShadowLam exposing (main)\n\nmain : Int\nmain =\n  let x = 5\n      f = \\x -> 10 / x\n  in f (x - x)\n"
    "proof ShadowLam\ndischarge_all by arith\n"
    "failed to discharge `main_div_by_zero_1`"
  assertVerifyOk "m5_verify_total_lambda_and_first_class_total_fn"
    "core module TotalHo exposing (idInt, useTotal)\n\nidInt : Int -> Int\nidInt x = x\n\nuseTotal : Int -> Bool\nuseTotal n =\n  let f = idInt\n      g = \\x -> x == 0\n  in g (f n)\n"
    "proof TotalHo\ndischarge_all by arith\n"
    0 0

  -- R18 (HOL-0-6): Flat tuple & record destructuring translate soundly (zero free vars); nested patterns fail closed!
  let recDestructXy :=
    "core module RecDestruct exposing (Pair(..), fstRec)\n\n" ++
    "record Pair = { a : Int, b : Int }\n\n" ++
    "fstRec : Pair -> Int\n" ++
    "fstRec p =\n" ++
    "  let Pair { a, b = _ } = p\n" ++
    "  in a\n"
  assertVerifyReject "m5_reject_record_destruct_false_thm"
    recDestructXy
    "proof RecDestruct\ntheorem bogus : fstRec (Pair 1 2) = fstRec (Pair 99 2)\nproof\n  unfold fstRec\n  by refl\nqed\n"
    "`refl` failed: `1` ≠ `99`"
  assertVerifyOk "m5_verify_record_destruct_true_thm"
    recDestructXy
    "proof RecDestruct\ntheorem fst_is_one : fstRec (Pair 1 2) = 1 by simp [fstRec]\n"
    0 1
  assertVerifyOk "m5_verify_tuple_destruct_true_thm"
    "core module TupDestruct exposing (fstPair, main)\n\nfstPair : (Int, Int) -> Int\nfstPair p =\n  let (a, _b) = p\n  in a\n\nmain : Int\nmain = fstPair (1, 2)\n"
    "proof TupDestruct\ntheorem main_is_one : main = 1\nproof\n  unfold main\n  by simp [fstPair]\nqed\n"
    0 1
  assertVerifyOk "m5_verify_nested_tuple_destruct_true_thm"
    "core module NestedTup exposing (getA, main)\n\ngetA : ((Int, Int), Int) -> Int\ngetA t =\n  let ((a, _b), _c) = t\n  in a\n\nmain : Int\nmain = getA ((1, 2), 3)\n"
    "proof NestedTup\ntheorem main_is_one : main = 1\nproof\n  unfold main\n  by simp [getA]\nqed\n"
    0 1
  assertVerifyReject "m5_verify_nested_tuple_destruct_false_thm"
    "core module NestedTup exposing (getA, main)\n\ngetA : ((Int, Int), Int) -> Int\ngetA t =\n  let ((a, _b), _c) = t\n  in a\n\nmain : Int\nmain = getA ((1, 2), 3)\n"
    "proof NestedTup\ntheorem bogus : main = 99\nproof\n  unfold main\n  by simp [getA]\nqed\n"
    "failed"

  -- R19: Byte arithmetic VCs (`HolTerm.inByte` / `HolTerm.byteToInt`)
  let byteArithXy :=
    "core module SafeByte exposing (safeByteAdd, safeByteSub)\n\n" ++
    "safeByteAdd : Byte -> Byte -> Byte\n" ++
    "safeByteAdd a b = a + b\n\n" ++
    "safeByteSub : Byte -> Byte -> Byte\n" ++
    "safeByteSub a b = a - b\n"
  assertVerifyOk "m5_verify_byte_add_sub"
    byteArithXy
    "proof SafeByte\nrequires safeByteAdd (a : Byte) (b : Byte) : Byte.toInt a + Byte.toInt b <= 255\nrequires safeByteSub (a : Byte) (b : Byte) : Byte.toInt b <= Byte.toInt a\ndischarge_all by arith\n"
    2 2
  assertVerifyReject "m5_reject_unguarded_byte_add"
    "core module BadByte exposing (badAdd)\n\nbadAdd : Byte -> Byte -> Byte\nbadAdd a b = a + b\n"
    "proof BadByte\ndischarge_all by arith\n"
    "failed to discharge `badAdd_byte_overflow_1`"

  -- R20: Capture-avoiding alpha-renaming when inner binder shadows outer param referenced by `let`
  let capturePureXy :=
    "format module CapAvoidPure exposing (Wrap(..), combine)\n\n" ++
    "data Wrap = Wrap Int\n\n" ++
    "combine : Int -> Wrap -> Int\n" ++
    "combine x b =\n" ++
    "  let y = x\n" ++
    "  in case b\n" ++
    "       | Wrap x -> x + y\n"
  assertVerifyOk "m5_verify_capture_avoiding_pure"
    capturePureXy
    "proof CapAvoidPure\ntheorem combine_val : combine 10 (Wrap 3) = 13 by simp [combine]\n"
    0 1
  assertVerifyReject "m5_reject_capture_bug_value"
    capturePureXy
    "proof CapAvoidPure\ntheorem bogus_cap : combine 10 (Wrap 3) = 6 by simp [combine]\n"
    "arith failed to discharge goal"
  let captureCoreXy :=
    "core module CapAvoidCore exposing (Wrap(..), sameAsOuter)\n\n" ++
    "data Wrap = Wrap Int\n\n" ++
    "sameAsOuter : Int -> Wrap -> Bool\n" ++
    "sameAsOuter x b =\n" ++
    "  let y = x\n" ++
    "  in case b\n" ++
    "       | Wrap x -> x == y\n"
  assertVerifyOk "m5_verify_capture_avoiding_core"
    captureCoreXy
    "proof CapAvoidCore\ntheorem diff_false : sameAsOuter 10 (Wrap 3) = False by simp [sameAsOuter]\ntheorem same_true : sameAsOuter 10 (Wrap 10) = True by simp [sameAsOuter]\n"
    0 2
  assertVerifyReject "m5_reject_capture_avoiding_core_bogus"
    captureCoreXy
    "proof CapAvoidCore\ntheorem bogus_same : sameAsOuter 10 (Wrap 3) = True by simp [sameAsOuter]\n"
    "arith failed to discharge goal"

  -- R21: Isar rejects duplicate `requires` and unbound free variables in `requires`
  assertVerifyReject "m5_reject_duplicate_requires"
    "core module DupReq exposing (f)\n\nf : Int -> Int\nf x = x\n"
    "proof DupReq\nrequires f (x : Int) : x > 0\nrequires f (x : Int) : x < 0\n"
    "duplicate `requires` declaration"
  assertVerifyReject "m5_reject_unbound_var_in_requires"
    "core module UnboundReq exposing (f)\n\nf : Int -> Int\nf x = x\n"
    "proof UnboundReq\nrequires f (x : Int) : y > 0\n"
    "unknown identifier `y`"

  -- R22 (C3-1-1): Var vs 0-arg Const key collision in arithDecide MUST NOT discharge `1 / 0`!
  assertVerifyReject "m5_reject_render_clash_var_vs_const"
    ("core module RenderClash exposing (c0, getC0, bad)\n\n" ++
     "c0 : Int\nc0 = 0\n\n" ++
     "getC0 : Int -> Int\ngetC0 _ = c0\n\n" ++
     "bad : Int -> Int\nbad c0 =\n  case c0 - getC0 0\n    | 0 -> 1\n    | _ -> 1 / 0\n")
    "proof RenderClash\ndischarge_all by simp [getC0]\n"
    "failed to discharge"

  -- R23 (C3-1-5): ADT induction eigenvariable clashing with free var in goal MUST be rejected!
  -- Counterexample to false theorem: r = Z, n = S (S Z) => neither Z nor S Z!
  assertVerifyReject "m5_reject_induction_eigenvariable_goal_clash"
    natXy
    ("proof NatProof\n" ++
     "theorem bogus_ind : forall (r : MyNat) (n : MyNat). n = Z \\/ n = S r\n" ++
     "proof\n" ++
     "  fix r : MyNat\n" ++
     "  induction n\n" ++
     "    case Z =>\n" ++
     "      by arith\n" ++
     "    case S (r : MyNat) =>\n" ++
     "      by arith\n" ++
     "qed\n")
    "clashes with free variable in induction goal"

  -- R24 (C3-1-9): Unfolding `requires`-guarded recursive `decreases` fn outside its precondition MUST be rejected!
  let reqRecXy :=
    "core module ReqRec exposing (down)\n\n" ++
    "down : Int -> Int\n" ++
    "down x decreases x =\n" ++
    "  case x == 0\n" ++
    "    | True -> 0\n" ++
    "    | False -> down (x - 1)\n"
  assertVerifyReject "m5_reject_unconditional_unfold_guarded_rec"
    reqRecXy
    ("proof ReqRec\n" ++
     "requires down (x : Int) : 0 <= x\n" ++
     "discharge_all by arith\n" ++
     "theorem bogus_neg : forall (y : Int). y = down (-1 - 1) -> down (-1) = y\n" ++
     "proof\n" ++
     "  fix y : Int\n" ++
     "  assume h : y = down (-1 - 1)\n" ++
     "  unfold down\n" ++
     "  by arith\n" ++
     "qed\n")
    "arith failed to discharge goal: (0 <= -1)"
  assertVerifyOk "m5_verify_guarded_rec_unfold_inside_precond"
    reqRecXy
    ("proof ReqRec\n" ++
     "requires down (x : Int) : 0 <= x\n" ++
     "discharge_all by arith\n" ++
     "theorem down_zero : down 0 = 0\n" ++
     "proof\n" ++
     "  unfold down\n" ++
     "  by arith\n" ++
     "qed\n")
    2 3

  -- R25 (C3-1-10): `requires main` MUST be rejected!
  assertVerifyReject "m5_reject_requires_main"
    "core module MainReq exposing (main)\n\nmain : Int\nmain = 10 / 2\n"
    "proof MainReq\nrequires main : 1 = 1\ndischarge_all by arith\n"
    "entry point `main` cannot carry an unproved `requires`"

  -- R25b (C3-1-17): Shadowed `decreases` loops in `core` MUST ALSO fail HOL `decreases` VCs!
  assertVerifyReject "m5_reject_core_shadow_alias_decreases_vc"
    ("core module ShadowDecCore exposing (loop)\n\n" ++
     "loop : Int -> Int\n" ++
     "loop n decreases n =\n" ++
     "  case n <= 0\n" ++
     "    | True -> 0\n" ++
     "    | False ->\n" ++
     "      let n = n + 1\n" ++
     "      in loop (n - 1)\n")
    "proof ShadowDecCore\nrequires loop (n : Int) : 0 <= n /\\ n <= 100\ndischarge_all by arith\n"
    "failed to discharge"

  -- R26 (C3-1-13): Char literal pattern match in `core` exports distinctly & verifies!
  let charCoreXy :=
    "core module CharMatch exposing (isA)\n\n" ++
    "isA : Char -> Int\n" ++
    "isA c =\n" ++
    "  case c\n" ++
    "    | 'a' -> 1\n" ++
    "    | _ -> 2\n"
  assertVerifyOk "m5_verify_char_match_true"
    charCoreXy
    "proof CharMatch\ntheorem a_is_1 : isA 'a' = 1 by simp [isA]\ntheorem b_is_2 : isA 'b' = 2 by simp [isA]\n"
    0 2
  assertVerifyReject "m5_reject_char_match_false"
    charCoreXy
    "proof CharMatch\ntheorem bogus_char : isA 'b' = 1 by simp [isA]\n"
    "arith failed to discharge goal"

  -- R27 (C3-1-12): Colliding ADT `displayName` across modules MUST be rejected by HOL exporter!
  let dupAdtModA :=
    "core module ModA exposing (Tag(..), mkA)\n\ndata Tag = TagA Int\n\nmkA : Int -> Tag\nmkA n = TagA n\n"
  let dupAdtModB :=
    "core module ModB exposing (Tag(..), useBoth)\nimport ModA\n\ndata Tag = TagB Int\n\nuseBoth : Int -> Tag\nuseBoth n =\n  let _ = ModA.mkA n\n  in TagB n\n"
  match verifyModulesWithProof [("ModA.xy", dupAdtModA), ("ModB.xy", dupAdtModB)] "ModB.hol" "proof ModB\n" with
  | .ok _ => throw <| IO.userError "FAIL [m5_reject_colliding_adt_display_name]: expected rejection, got ok"
  | .error e =>
    if !containsSubstr e "ambiguous colliding ADT/record display name" then
      throw <| IO.userError s!"FAIL [m5_reject_colliding_adt_display_name]: unexpected error: {e}"

  -- R28 (C3-1-20, C3-1-21, C3-1-22): Isar negative/scientific floats, Inf rejection, dup obligation/theorem, `fix` capture
  assertVerifyOk "m5_verify_isar_neg_and_sci_float"
    "core module FloatLitMod exposing (f)\n\nf : Float -> Float\nf x = x\n"
    "proof FloatLitMod\ntheorem fl_ok : Float.isFinite (-1.5) /\\ Float.isFinite (1.25e-2) by arith\n"
    0 1
  assertVerifyReject "m5_reject_isar_inf_float_literal"
    "core module FloatInfMod exposing (idF)\n\nidF : Float -> Float\nidF x = x\n"
    "proof FloatInfMod\ntheorem bogus_inf : Float.isFinite 1.0e400 by arith\n"
    "not finite"
  assertVerifyReject "m5_reject_duplicate_theorem"
    "core module DupThm exposing (f)\n\nf : Int -> Int\nf x = x\n"
    "proof DupThm\ntheorem t1 : 1 = 1 by refl\ntheorem t1 : 2 = 2 by refl\n"
    "duplicate `theorem` name `t1`"
  assertVerifyReject "m5_reject_duplicate_obligation"
    "core module DupObl exposing (f)\n\nf : Int -> Int\nf x = x + 1\n"
    "proof DupObl\nrequires f (x : Int) : 0 <= x /\\ x <= 10\nobligation f_int_overflow_1 : by arith\nobligation f_int_overflow_1 : by arith\n"
    "duplicate `obligation` proof"
  assertVerifyReject "m5_reject_fix_rename_capture"
    "core module FixCap exposing (f)\n\nf : Int -> Int\nf x = x\n"
    ("proof FixCap\n" ++
     "theorem bogus_fix : forall (x : Int) (y : Int). x = y\n" ++
     "proof\n" ++
     "  fix y : Int\n" ++
     "  fix y : Int\n" ++
     "  by refl\n" ++
     "qed\n")
    "clashes with existing free variable"

  -- R29 (C2-1-11): Block comment before `proof` header & unmatched multi-module header rejection
  assertVerifyOk "m5_b3_proof_header_block_comment"
    "core module CmtMod exposing (idInt)\n\nidInt : Int -> Int\nidInt x = x\n"
    "{- leading block comment {- nested -} -}\nproof CmtMod\ntheorem ok : 1 = 1 by refl\n"
    0 1
  match verifyModulesWithProof
      [("MA.xy", "core module MA exposing (a)\na : Int\na = 1\n"),
       ("MB.xy", "core module MB exposing (b)\nb : Int\nb = 2\n")]
      "Wrong.hol" "proof NonExistent\n" with
  | .ok _ => throw <| IO.userError "FAIL [m5_b3_unmatched_multi_module_proof_header]: expected rejection, got ok"
  | .error e =>
    if !containsSubstr e "does not match any input Xylem module" then
      throw <| IO.userError s!"FAIL [m5_b3_unmatched_multi_module_proof_header]: unexpected error: {e}"

  -- R30 (REG1-1 / REG2A-2): Direct 1-step probes proving mutual-rec `f`, `h`, AND transitive caller `g`
  -- are ALL stripped from `thy.defs` before `decreases` VCs are discharged (each passes on `f7fb505`!).
  let boomXy :=
    "core module Boom exposing (f, h, g)\n\n" ++
    "f : Int -> Int\n" ++
    "f x decreases x =\n" ++
    "  let x = x + 1\n" ++
    "  in h (x - 1)\n\n" ++
    "h : Int -> Int\n" ++
    "h x decreases x =\n" ++
    "  let x = x + 1\n" ++
    "  in f (x - 1) + 1\n\n" ++
    "g : Int -> Int\n" ++
    "g x = f x\n"
  assertVerifyReject "m5_reg1_1_rec_f_stripped_before_decreases"
    boomXy
    "proof Boom\ntheorem peek_f : f 0 = h ((0 + 1) - 1) by simp [f]\n"
    "arith failed to discharge goal"
  assertVerifyReject "m5_reg1_1_rec_h_stripped_before_decreases"
    boomXy
    "proof Boom\ntheorem peek_h : h 0 = f ((0 + 1) - 1) + 1 by simp [h]\n"
    "arith failed to discharge goal"
  assertVerifyReject "m5_reg1_1_transitive_caller_stripped_before_decreases"
    boomXy
    "proof Boom\ntheorem peek_g : g 0 = f 0 by simp [g]\n"
    "arith failed to discharge goal"

  -- R31 (REG1-8 / REG2A-4): Unknown char/string escapes rejected & Isar float exponent bounds aligned!
  assertVerifyReject "m5_reg1_8_isar_unknown_char_escape"
    "core module EscMod exposing (c)\n\nc : Char\nc = 'a'\n"
    "proof EscMod\ntheorem bad : '\\q' = 'q' by refl\n"
    "unknown character escape"
  assertVerifyReject "m5_reg1_8_isar_unknown_str_escape"
    "core module EscMod2 exposing (s)\n\ns : String\ns = \"a\"\n"
    "proof EscMod2\ntheorem bad : \"\\q\" = \"q\" by refl\n"
    "unknown escape"
  let floatIdXy := "core module FloatExpMod exposing (idF)\n\nidF : Float -> Float\nidF x = x\n"
  let balZero500 := String.ofList (List.replicate 500 '0')
  assertVerifyOk "m5_reg1_8_isar_float_underflow_and_balanced_exp"
    floatIdXy
    ("proof FloatExpMod\n" ++
     "theorem tiny_underflow : 1.0e-500 = 0.0 by refl\n" ++
     "theorem balanced_one : 0." ++ balZero500 ++ "1e501 = 1.0 by refl\n")
    0 2
  assertVerifyReject "m5_reg1_8_isar_float_huge_exp_nonfinite"
    floatIdXy
    "proof FloatExpMod\ntheorem huge : Float.isFinite 1.0e999999999999999999 by arith\n"
    "not finite"

  -- R32 (Deep S1 C3-S1-1..10, SEAM-S1-2..3, C2-S1-7):
  -- C3-S1-1: uninhabited ADT induction rejected in HolKernel / Isar
  assertVerifyReject "s1_c3_1_reject_uninhabited_loop_induction"
    "core module LoopMod exposing (Loop(..))\n\ndata Loop = Mk (Box Loop)\n"
    ("proof LoopMod\n" ++
     "theorem bogus : forall (x : Loop). False\n" ++
     "proof\n" ++
     "  induction x\n" ++
     "    case Mk (y : Loop) =>\n" ++
     "      by arith\n" ++
     "qed\n")
    "not provably inhabited"
  -- C3-S1-2 Counterexample A: local `foo` must NEVER collide with imported `ModA.foo`
  let modAFoo := "format module ModA exposing (foo)\n\nfoo : Int -> Int\nfoo x = x + 1\n"
  let modBFoo := "format module ModB exposing (foo, bar)\nimport ModA\n\nfoo : Int -> Int\nfoo _x = 0\n\nbar : Int -> Int\nbar x = ModA.foo x\n"
  match verifyModulesWithProof [("ModA.xy", modAFoo), ("ModB.xy", modBFoo)] "ModB.hol"
      "proof ModB\ntheorem bogus : bar 5 = 0 by simp [bar, foo]\n" with
  | .ok _ => throw <| IO.userError "FAIL [s1_c3_2_local_vs_imported_fn]: expected rejection, got ok"
  | .error e =>
    if !containsSubstr e "arith failed to discharge goal" then
      throw <| IO.userError s!"FAIL [s1_c3_2_local_vs_imported_fn]: unexpected error: {e}"
  -- C3-S1-2 Counterexample B: `ModA.helper` vs `ModC.helper` must stay distinct
  let modAHelp := "format module ModA exposing (helper)\n\nhelper : Int -> Int\nhelper _x = 1\n"
  let modCHelp := "format module ModC exposing (helper)\n\nhelper : Int -> Int\nhelper _x = 0\n"
  let modBDiff := "format module ModB exposing (diff)\nimport ModA\nimport ModC\n\ndiff : Int -> Int\ndiff x = ModA.helper x - ModC.helper x\n"
  match verifyModulesWithProof [("ModA.xy", modAHelp), ("ModC.xy", modCHelp), ("ModB.xy", modBDiff)] "ModB.hol"
      "proof ModB\ntheorem bogus : forall (x : Int). diff x = 0 by simp [diff]\n" with
  | .ok _ => throw <| IO.userError "FAIL [s1_c3_2_two_imported_fns]: expected rejection, got ok"
  | .error e =>
    if !containsSubstr e "arith failed to discharge goal" then
      throw <| IO.userError s!"FAIL [s1_c3_2_two_imported_fns]: unexpected error: {e}"
  -- C3-S1-3: user binder `i64Min` and user function `inI64` must NOT be hijacked
  assertVerifyOk "s1_c3_3_user_inI64_and_i64Min_not_hijacked"
    "core module HijackMod exposing (i64Min, inI64)\n\ni64Min : Int\ni64Min = 0\n\ninI64 : Int -> Bool\ninI64 _x = False\n"
    ("proof HijackMod\n" ++
     "theorem t_min : i64Min = 0 by simp [i64Min]\n" ++
     "theorem t_fn : inI64 5 = False by simp [inI64]\n" ++
     "theorem t_var : forall (i64Min : Int). i64Min = i64Min by arith\n")
    0 3
  -- C3-S1-4: raw newline in string, `1e2` without dot, and `123abc` rejected in Isar lexer
  assertVerifyReject "s1_c3_4_isar_raw_newline_in_str"
    floatIdXy "proof FloatExpMod\ntheorem t : \"a\nb\" = \"a\" by refl\n" "unterminated string literal"
  assertVerifyReject "s1_c3_4_isar_sci_without_dot"
    floatIdXy "proof FloatExpMod\ntheorem t : Float.isFinite 1e2 by arith\n" "requires a decimal fractional part"
  assertVerifyReject "s1_c3_4_isar_int_word_boundary"
    floatIdXy "proof FloatExpMod\ntheorem t : 123abc = 123 by refl\n" "immediately following integer literal"
  -- C3-S1-5 & C3-S1-10: polymorphic `Just 1`, tuple type, and `Int.quot` work; colliding ctors/fns rejected
  assertVerifyOk "s1_c3_5_10_poly_ctor_tuple_and_quot"
    "core module PolyHol exposing (wrap, fstPair)\n\nwrap : Int -> Maybe Int\nwrap x = Just x\n\nfstPair : (Int, Int) -> Int\nfstPair p = let (a, _b) = p in a\n"
    ("proof PolyHol\n" ++
     "theorem t_just : wrap 7 = Just 7 by simp [wrap]\n" ++
     "theorem t_pair : forall (p : (Int, Int)). fstPair p = fstPair p by arith\n" ++
     "theorem t_quot : Int.quot 6 2 = Int.quot 6 2 by refl\n")
    0 3
  -- REG-S1A-6: discriminating negative tests for `hasDupStrings allCtorNames` and `allFnDisplayNames`
  let dupCtorA := "core module CtorA exposing (T1(..), mk1)\n\ndata T1 = Mk Int\n\nmk1 : Int -> T1\nmk1 n = Mk n\n"
  let dupCtorB := "core module CtorB exposing (T2(..), mk2)\nimport CtorA\n\ndata T2 = Mk Int\n\nmk2 : Int -> T2\nmk2 n =\n  let _ = CtorA.mk1 n\n  in Mk n\n"
  match verifyModulesWithProof [("CtorA.xy", dupCtorA), ("CtorB.xy", dupCtorB)] "CtorB.hol" "proof CtorB\n" with
  | .ok _ => throw <| IO.userError "FAIL [reg_s1a_6_colliding_ctor_names]: expected rejection, got ok"
  | .error e =>
    if !containsSubstr e "ambiguous colliding constructor/record name" then
      throw <| IO.userError s!"FAIL [reg_s1a_6_colliding_ctor_names]: unexpected error: {e}"
  let sp0 : Span := Span.point { offset := 0, line := 1, col := 1 }
  let dupFnMod : TModule :=
    { file := "DupFn.xy", layer := .core, name := "DupFn", exports := []
    , adts := [], records := [], foreigns := [], subst := []
    , functions :=
        [ { name := "DupFn$f1", displayName := "f", quantVars := [], linearVars := [], eqVars := []
          , params := [], retTy := .int, body := .intLit 1 sp0, span := sp0 }
        , { name := "DupFn$f2", displayName := "f", quantVars := [], linearVars := [], eqVars := []
          , params := [], retTy := .int, body := .intLit 2 sp0, span := sp0 } ] }
  match exportModuleToHol dupFnMod with
  | .ok _ => throw <| IO.userError "FAIL [reg_s1a_6_dup_local_fn_display_name]: expected rejection, got ok"
  | .error e =>
    if !containsSubstr e "duplicate local function display name" then
      throw <| IO.userError s!"FAIL [reg_s1a_6_dup_local_fn_display_name]: unexpected error: {e}"
  -- C3-S1-9: `requires` on Layer 2 `pure` module rejected fail-closed
  assertVerifyReject "s1_c3_9_reject_requires_on_pure"
    "format module PureReq exposing (f)\n\nf : Int -> Int\nf x = x\n"
    "proof PureReq\nrequires f (x : Int) : False\n"
    "only supported on Layer 1 `core` modules"
  -- C2-S1-7: `proof\tMod`, `proof{-c-}Mod`, `proof\nMod` route cleanly in multi-module verify
  let rModA := "core module RModA exposing (a)\na : Int\na = 1\n"
  let rModB := "format module RModB exposing (b)\nimport RModA\nb : Int\nb = RModA.a\n"
  for (lbl, hdr) in [("tab", "proof\tRModA\n"), ("blk", "proof{-c-}RModA\n"), ("nl", "proof\nRModA\n")] do
    match verifyModulesWithProof [("RModA.xy", rModA), ("RModB.xy", rModB)] "RModA.hol"
        (hdr ++ "theorem ok : a = 1 by simp [a]\n") with
    | .ok _ => pure ()
    | .error e => throw <| IO.userError s!"FAIL [s1_c2_7_header_{lbl}]: {e}"
  -- SEAM-S1-2: `exportModulesToHol` refuses to silently drop upstream `core` VCs
  match exportModulesToHol [("RModA.xy", rModA), ("RModB.xy", rModB)] with
  | .ok _ => throw <| IO.userError "FAIL [s1_seam_2_export_omits_core]: expected rejection, got ok"
  | .error e =>
    if !containsSubstr e.message "cannot silently omit upstream Layer 1 `core`" then
      throw <| IO.userError s!"FAIL [s1_seam_2_export_omits_core]: unexpected error: {e.message}"
  -- SEAM-S1-3: `HolExport` emits canonical builtin names (never Lean `Xylem.Core.BuiltinOp.*`)
  match exportModulesToHol [("CmpHol.xy", "format module CmpHol exposing (f)\nf : Float -> Float -> Ordering\nf a b = Float.compare &a &b\n")] with
  | .error e => throw <| IO.userError s!"FAIL [s1_seam_3_hol_builtin_name]: {e.message}"
  | .ok exp =>
    let rendered := exp.render
    if containsSubstr rendered "BuiltinOp." || !containsSubstr rendered "Float.compare" then
      throw <| IO.userError s!"FAIL [s1_seam_3_hol_builtin_name]: bad rendered builtin name:\n{rendered}"

  -- Stage 1: unannotated `core` module verified end-to-end by built-in LCF HOL/Isar verifier
  assertVerifyOk "stage1_hol_unannotated_core_module"
    "core module UnannotHol exposing (double, id)\n\ndouble x = x * 2\n\nid x = x\n"
    ("proof UnannotHol\n" ++
     "requires double (x : Int) : -4611686018427387904 <= x /\\ x <= 4611686018427387903\n" ++
     "obligation double_int_overflow_1 : by arith\n" ++
     "theorem t_double : double 21 = 42 by simp [double]\n")
    1 1

  -- Stage 3: Layer 1 `core` `Par.join` verified end-to-end by built-in LCF HOL/Isar verifier!
  assertVerifyOk "stage3_hol_par_join_core_verified"
    ("core module ParHol exposing (bothInc)\n\n" ++
     "import Std.Par\n\nbothInc : Int -> (Int, Int)\n" ++
     "bothInc x = Par.join (\\_u -> x + 1) (\\_u -> x + 2)\n")
    ("proof ParHol\n" ++
     "requires bothInc (x : Int) : -1000 <= x /\\ x <= 1000\n" ++
     "discharge_all by arith\n")
    2 2

  -- Layer 1 `core` `assert` VC + `Int.minValue`/`Int.maxValue` constants discharged by `arith`!
  assertVerifyOk "v1_hol_assert_and_int_bounds_verified"
    ("core module AssertHol exposing (checkedPos, boundsOk)\n\n" ++
     "checkedPos : Int -> Int\n" ++
     "checkedPos x =\n" ++
     "  let () = assert (x >= 0)\n" ++
     "  in x + 1\n\n" ++
     "boundsOk : Int -> Bool\n" ++
     "boundsOk x =\n" ++
     "  let () = assert (Int.minValue < Int.maxValue)\n" ++
     "  in x >= Int.minValue\n")
    ("proof AssertHol\n" ++
     "requires checkedPos (x : Int) : 0 <= x /\\ x <= 1000\n" ++
     "discharge_all by arith\n")
    3 3

  assertVerifyReject "v1_hol_unprovable_assert_rejected"
    ("core module BadAssertHol exposing (badCheck)\n\n" ++
     "badCheck : Int -> Int\n" ++
     "badCheck x =\n" ++
     "  let () = assert (x > 100)\n" ++
     "  in x\n")
    ("proof BadAssertHol\n" ++
     "requires badCheck (x : Int) : 0 <= x /\\ x <= 1000\n" ++
     "discharge_all by arith\n")
    "badCheck_assertion_1"

  -- Stage 4: Layer 1 `core` bit-shift VCs, zero-VC bit counts, and typed literal / fixed-width `case` export!
  assertVerifyOk "stage4_hol_shifts_bitcounts_and_typed_lits_verified"
    ("core module ShiftHol exposing (safeShift, bitStats, tagByte)\n\n" ++
     "safeShift : Int -> Int -> Int\n" ++
     "safeShift x n = Int.shl (Int.rotl x 3) n\n\n" ++
     "bitStats : Byte -> (Int, Int, Int)\n" ++
     "bitStats b = (Byte.countOnes b, Byte.leadingZeros b, Byte.trailingZeros b)\n\n" ++
     "tagByte : Byte -> Int32\n" ++
     "tagByte b =\n" ++
     "  case b\n" ++
     "    | 0u8 -> 0i32\n" ++
     "    | 0xFFu8 -> -1i32\n" ++
     "    | _ -> 42i32\n")
    ("proof ShiftHol\n" ++
     "requires safeShift (x : Int) (n : Int) : 0 <= n /\\ n < 64\n" ++
     "requires bitStats (b : Byte) : True\n" ++
     "obligation safeShift_invalid_shift_1 : by arith\n" ++
     "obligation safeShift_invalid_shift_2 : by arith\n")
    2 2

  assertVerifyReject "stage4_hol_unguarded_byte_shift_rejected"
    ("core module BadShiftHol exposing (badShift)\n\n" ++
     "badShift : Byte -> Int -> Byte\n" ++
     "badShift b n = Byte.shl b n\n")
    ("proof BadShiftHol\n" ++
     "requires badShift (b : Byte) (n : Int) : 0 <= n /\\ n <= 8\n" ++
     "discharge_all by arith\n")
    "badShift_invalid_shift_1"

  -- Stage 5: Transparent `Box a` erasure (`Box.new`, `Box.unbox`, `Box.get`) in HOL export enables clean Isar-HOL structural induction!
  assertVerifyOk "stage5_hol_box_recursive_induction_verified"
    ("core module BoxNatHol exposing (MyNat(..), addNat, depthCap)\n\n" ++
     "data MyNat = Z | S (Box MyNat)\n\n" ++
     "addNat : MyNat -> MyNat -> MyNat\n" ++
     "addNat a b =\n" ++
     "  case a\n" ++
     "    | Z -> b\n" ++
     "    | S p -> S (Box.new (addNat (Box.unbox p) b))\n\n" ++
     "depthCap : &MyNat -> Int\n" ++
     "depthCap n =\n" ++
     "  case n\n" ++
     "    | Z -> 0\n" ++
     "    | S p ->\n" ++
     "      case Box.get p\n" ++
     "        | Z -> 1\n" ++
     "        | S _ -> 2\n")
    ("proof BoxNatHol\n" ++
     "theorem add_zero_right : forall (n : MyNat). addNat n Z = n\n" ++
     "proof\n" ++
     "  induction n\n" ++
     "    case Z =>\n" ++
     "      unfold addNat\n" ++
     "      show Z = Z by refl\n" ++
     "    case S (p : MyNat) =>\n" ++
     "      unfold addNat\n" ++
     "      show S (addNat p Z) = S p by simp\n" ++
     "qed\n" ++
     "theorem depth_one : depthCap (S Z) = 1\n" ++
     "proof\n" ++
     "  unfold depthCap\n" ++
     "  show 1 = 1 by refl\n" ++
     "qed\n")
    0 2

  -- Stage 6: HOL export & VCs for Slice / StrSlice (trapping bounds VCs proved by `arith`; `try*` / `asSlice` = 0 VCs)
  assertVerifyOk "stage6_hol_slices_and_strslice_verified"
    ("core module SliceHol exposing (safeHead, safeSliceLen, safeByte, safeTryOps)\n\n" ++
     "safeHead : Slice Int -> Int\n" ++
     "safeHead sl = copy (Slice.get sl 0)\n\n" ++
     "safeSliceLen : &Array Int -> Int -> Int\n" ++
     "safeSliceLen arr n =\n" ++
     "  let sl = Array.slice arr 0 n\n" ++
     "  in Slice.len sl\n\n" ++
     "safeByte : StrSlice -> Byte\n" ++
     "safeByte s = StrSlice.byteAt s 0\n\n" ++
     "safeTryOps : &Array Int -> &String -> (Int, Int)\n" ++
     "safeTryOps arr s =\n" ++
     "  let sl = Array.asSlice arr\n" ++
     "      sv = String.asSlice s\n" ++
     "      _m1 = Array.trySlice arr 0 5\n" ++
     "      _m2 = Slice.tryGet sl 99\n" ++
     "      _m3 = StrSlice.trySub sv 0 1\n" ++
     "  in (Slice.len sl, StrSlice.len sv)\n")
    ("proof SliceHol\n" ++
     "requires safeHead (sl : Array Int) : 1 <= Array.length sl\n" ++
     "requires safeSliceLen (arr : Array Int) (n : Int) : 0 <= n /\\ n <= Array.length arr\n" ++
     "requires safeByte (s : String) : 1 <= String.length s\n" ++
     "requires safeTryOps (arr : Array Int) (s : String) : True\n" ++
     "discharge_all by arith\n")
    3 3

  assertVerifyReject "stage6_hol_unguarded_slice_get_rejected"
    ("core module BadSliceHol exposing (badHead)\n\n" ++
     "badHead : Slice Int -> Int\n" ++
     "badHead sl = copy (Slice.get sl 0)\n")
    ("proof BadSliceHol\n" ++
     "discharge_all by arith\n")
    "badHead_index_bounds_1"

  assertVerifyReject "stage6_hol_unguarded_string_slice_rejected"
    ("core module BadStrSliceHol exposing (badSub)\n\n" ++
     "badSub : &String -> StrSlice\n" ++
     "badSub s = String.slice s 0 1\n")
    ("proof BadStrSliceHol\n" ++
     "requires badSub (s : String) : 1 <= String.length s\n" ++
     "discharge_all by arith\n")
    "badSub_slice_bounds_1"

  -- Stage 7: HOL export & VCs for Array.pop (0 VCs), Array.replace (bounds VC), Ord.compare, Hash.hash
  assertVerifyOk "stage7_hol_array_pop_replace_ord_hash"
    ("core module Stage7Hol exposing (safeReplace, popAndHash, cmpInt)\n\n" ++
     "safeReplace : Array Int -> Int -> (Array Int, Int)\n" ++
     "safeReplace arr v = Array.replace arr 0 v\n\n" ++
     "popAndHash : Array Int -> (Array Int, Maybe Int, UInt64)\n" ++
     "popAndHash arr =\n" ++
     "  let h = Hash.hash &arr\n" ++
     "      (arr, m) = Array.pop arr\n" ++
     "  in (arr, m, h)\n\n" ++
     "cmpInt : Int -> Int -> Ordering\n" ++
     "cmpInt a b = Ord.compare &a &b\n")
    ("proof Stage7Hol\n" ++
     "requires safeReplace (arr : Array Int) (v : Int) : 1 <= Array.length arr\n" ++
     "requires popAndHash (arr : Array Int) : True\n" ++
     "requires cmpInt (a : Int) (b : Int) : True\n" ++
     "discharge_all by arith\n")
    1 1

  assertVerifyReject "stage7_hol_unguarded_array_replace_rejected"
    ("core module BadReplaceHol exposing (badReplace)\n\n" ++
     "badReplace : Array Int -> Int -> (Array Int, Int)\n" ++
     "badReplace arr v = Array.replace arr 0 v\n")
    ("proof BadReplaceHol\n" ++
     "discharge_all by arith\n")
    "badReplace_index_bounds_1"

  -- === Stage 8 Modular Verification Suite: `no_traps_in_core`, Bottom-Up Verified Interfaces, Opaque Exports, & Strict `requires` Boundary ===
  -- 1. Default `noTrapsInCore = false`: zero auto trap VCs while behavioral theorems still prove in LCF kernel!
  match verifyModulesWithProof
      [("DefaultMod.xy", "core module DefaultMod exposing (divAdd)\n\ndivAdd : Int -> Int -> Int\ndivAdd a b = (a / b) + 1\n")]
      "DefaultMod.hol"
      "proof DefaultMod\ntheorem t_divAdd : divAdd 10 2 = 6 by simp [divAdd]\n"
      false with
  | .error e => throw <| IO.userError s!"FAIL [stage8_default_no_traps_false]: {e}"
  | .ok rep =>
    if rep.obligationsTotal != 0 || rep.theoremsProved.length != 1 then
      throw <| IO.userError s!"FAIL [stage8_default_no_traps_false]: expected 0 obs & 1 thm, got {rep.obligationsTotal} / {rep.theoremsProved.length}"

  -- 2. Bottom-up Verified Interfaces across `Core.Base -> Core.Mid -> App.Fmt` (with opaque export + `requires` + cross-module `exact` & `unfold`)!
  let s8BaseXy :=
    "core module Core.Base exposing (Secret, makeSecret, getSecret, inc, safeDiv)\n\n" ++
    "data Secret = Secret Int\n\n" ++
    "makeSecret : Int -> Secret\nmakeSecret n = Secret n\n\n" ++
    "getSecret : Secret -> Int\ngetSecret s = case s\n  | Secret n -> n\n\n" ++
    "inc : Int -> Int\ninc x = x + 1\n\n" ++
    "safeDiv : Int -> Int -> Int\nsafeDiv a b = a / b\n"
  let s8BaseHol :=
    "proof Core.Base\n" ++
    "requires safeDiv (a : Int) (b : Int) : b != 0 /\\ ~(a = i64Min /\\ b = -1)\n" ++
    "theorem secret_roundtrip : forall (n : Int). getSecret (makeSecret n) = n\n" ++
    "proof\n" ++
    "  fix n : Int\n" ++
    "  unfold makeSecret\n" ++
    "  unfold getSecret\n" ++
    "  show n = n by refl\n" ++
    "qed\n"
  let s8MidXy :=
    "core module Core.Mid exposing (checkedDiv, incTwice, readBack)\n" ++
    "import Core.Base\n\n" ++
    "checkedDiv : Int -> Int -> Maybe Int\n" ++
    "checkedDiv a b =\n" ++
    "  case b > 0 && a >= 0\n" ++
    "    | True -> Just (Base.safeDiv a b)\n" ++
    "    | False -> Nothing\n\n" ++
    "incTwice : Int -> Int\nincTwice x = Base.inc (Base.inc x)\n\n" ++
    "readBack : Int -> Int\nreadBack n = Base.getSecret (Base.makeSecret n)\n"
  let s8MidHol :=
    "proof Core.Mid\n" ++
    "discharge_all by arith\n" ++
    "theorem incTwice_5 : incTwice 5 = 7 by simp [incTwice, Core.Base.inc]\n" ++
    "theorem readBack_eq : forall (n : Int). readBack n = n\n" ++
    "proof\n" ++
    "  fix n : Int\n" ++
    "  unfold readBack\n" ++
    "  by exact Core.Base.secret_roundtrip\n" ++
    "qed\n"
  let s8FmtXy :=
    "format module App.Fmt exposing (run)\n" ++
    "import Core.Mid\n\n" ++
    "run : Int -> Int\n" ++
    "run n = case Mid.checkedDiv n 2\n" ++
    "  | Just q -> q\n" ++
    "  | Nothing -> 0\n"
  match verifyProjectModules
      [("Core/Base.xy", s8BaseXy), ("Core/Mid.xy", s8MidXy), ("App/Fmt.xy", s8FmtXy)]
      [("Core/Base.xy", "Core/Base.hol", s8BaseHol), ("Core/Mid.xy", "Core/Mid.hol", s8MidHol)]
      false with
  | .error e => throw <| IO.userError s!"FAIL [stage8_bottom_up_verified_interfaces]: {e}"
  | .ok reps =>
    if reps.length != 3 then
      throw <| IO.userError s!"FAIL [stage8_bottom_up_verified_interfaces]: expected 3 module reports, got {reps.length}"

  -- 3. Opaque export protection: downstream `.hol` CANNOT unfold `Core.Base.makeSecret`/`Core.Base.getSecret` (use hidden `Secret` ctor)!
  let s8OpaqueLeakHol :=
    "proof Core.Mid\n" ++
    "discharge_all by arith\n" ++
    "theorem leak : Core.Base.getSecret (Core.Base.makeSecret 1) = 1 by simp [Core.Base.makeSecret, Core.Base.getSecret]\n"
  match verifyProjectModules
      [("Core/Base.xy", s8BaseXy), ("Core/Mid.xy", s8MidXy)]
      [("Core/Base.xy", "Core/Base.hol", s8BaseHol), ("Core/Mid.xy", "Core/Mid.hol", s8OpaqueLeakHol)]
      false with
  | .ok _ => throw <| IO.userError "FAIL [stage8_opaque_export_blocks_unfold]: expected unfold failure on opaque def"
  | .error _ => pure ()

  -- 4. Unproved call to upstream `requires`-guarded function from `core` MUST be rejected!
  let s8BadMidXy :=
    "core module Core.BadMid exposing (boom)\n" ++
    "import Core.Base\n\n" ++
    "boom : Int -> Int -> Int\nboom a b = Base.safeDiv a b\n"
  match verifyProjectModules
      [("Core/Base.xy", s8BaseXy), ("Core/BadMid.xy", s8BadMidXy)]
      [("Core/Base.xy", "Core/Base.hol", s8BaseHol)]
      false with
  | .ok _ => throw <| IO.userError "FAIL [stage8_reject_unproved_upstream_requires]: expected failure"
  | .error e =>
    if !containsSubstr e "precondition_Core.Base.safeDiv" then
      throw <| IO.userError s!"FAIL [stage8_reject_unproved_upstream_requires]: unexpected `{e}`"

  -- 5. Strict `requires` boundary: unverified `format` and `shell` callers CANNOT call `requires`-guarded `core` functions!
  let s8BadFmtXy :=
    "format module App.BadFmt exposing (bad)\n" ++
    "import Core.Base\n\n" ++
    "bad : Int -> Int -> Int\nbad a b = Base.safeDiv a b\n"
  match verifyProjectModules
      [("Core/Base.xy", s8BaseXy), ("App/BadFmt.xy", s8BadFmtXy)]
      [("Core/Base.xy", "Core/Base.hol", s8BaseHol)]
      false with
  | .ok _ => throw <| IO.userError "FAIL [stage8_reject_format_requires_boundary]: expected failure"
  | .error e =>
    if !containsSubstr e "unverified `format` module `App.BadFmt` cannot call `requires`-guarded" then
      throw <| IO.userError s!"FAIL [stage8_reject_format_requires_boundary]: unexpected `{e}`"

  let s8BadShellXy :=
    "shell module Main exposing (main)\n" ++
    "import Core.Base\n\n" ++
    "main : Console -> Console\nmain c = Console.print c &(String.fromInt (Base.safeDiv 10 0))\n"
  match verifyProjectModules
      [("Core/Base.xy", s8BaseXy), ("Main.xy", s8BadShellXy)]
      [("Core/Base.xy", "Core/Base.hol", s8BaseHol)]
      false with
  | .ok _ => throw <| IO.userError "FAIL [stage8_reject_shell_requires_boundary]: expected failure"
  | .error e =>
    if !containsSubstr e "unverified `shell` module `Main` cannot call `requires`-guarded" then
      throw <| IO.userError s!"FAIL [stage8_reject_shell_requires_boundary]: unexpected `{e}`"

  -- 6. Opt-in `noTrapsInCore = true` auto-proves routine guarded trap VCs inside the LCF kernel (even with no `.hol` file!)
  match verifyProjectModules
      [("AutoOk.xy", "core module AutoOk exposing (f)\n\nf : Int -> Int\nf x = case x > 0 && x < 100\n  | True -> (x + 1) / x\n  | False -> 0\n")]
      []
      true with
  | .error e => throw <| IO.userError s!"FAIL [stage8_no_traps_true_auto_proves]: {e}"
  | .ok reps =>
    match reps with
    | [r] =>
      if r.obligationsTotal < 2 || r.obligationsProved != r.obligationsTotal then
        throw <| IO.userError s!"FAIL [stage8_no_traps_true_auto_proves]: expected >=2 auto-proved VCs, got {r.obligationsProved}/{r.obligationsTotal}"
    | _ => throw <| IO.userError "FAIL [stage8_no_traps_true_auto_proves]: expected 1 report"

  -- 7. Opt-in `noTrapsInCore = true` rejects unguarded trap sites!
  match verifyProjectModules
      [("AutoBad.xy", "core module AutoBad exposing (f)\n\nf : Int -> Int -> Int\nf a b = a / b\n")]
      []
      true with
  | .ok _ => throw <| IO.userError "FAIL [stage8_no_traps_true_rejects_unguarded]: expected failure"
  | .error e =>
    if !containsSubstr e "f_div_by_zero" then
      throw <| IO.userError s!"FAIL [stage8_no_traps_true_rejects_unguarded]: unexpected `{e}`"

  -- === Block 6 HOL Export Bugfix Regressions ===
  -- 1. Opaque external modules with colliding private ctors (`Empty`) & private type (`Slot`) do NOT collide in downstream HOL export!
  let holOpA :=
    "core module HolOpA exposing (MapA, newA)\n\n" ++
    "data Slot = Empty | Full Int\n" ++
    "record MapA = { s : Slot }\n" ++
    "newA : Int -> MapA\nnewA n = MapA { s = Full n }\n"
  let holOpB :=
    "core module HolOpB exposing (MapB, newB)\n\n" ++
    "data Node = Empty | Leaf Int\n" ++
    "record MapB = { n : Node }\n" ++
    "newB : Int -> MapB\nnewB n = MapB { n = Leaf n }\n"
  let holOpC :=
    "core module HolOpC exposing (Slot(..), useBoth)\n" ++
    "import HolOpA\n" ++
    "import HolOpB\n\n" ++
    "data Slot = LocalA | LocalB\n" ++
    "useBoth : Int -> (HolOpA.MapA, HolOpB.MapB, Int)\n" ++
    "useBoth x =\n" ++
    "  let s = LocalA\n" ++
    "      tag = case s\n" ++
    "        | LocalA -> 1\n" ++
    "        | LocalB -> 2\n" ++
    "  in (HolOpA.newA x, HolOpB.newB x, tag)\n"
  match verifyProjectModules
      [("HolOpA.xy", holOpA), ("HolOpB.xy", holOpB), ("HolOpC.xy", holOpC)]
      []
      false with
  | .error e => throw <| IO.userError s!"FAIL [block6_reg_hol_opaque_private_ctors_no_collision]: {e}"
  | .ok _ => pure ()

  -- 2. Referenced opaque external type whose display name collides with a local type MUST still fail closed in HOL export!
  let holOpCollision :=
    "core module HolOpColl exposing (MapA(..), bad)\n" ++
    "import HolOpA\n\n" ++
    "record MapA = { v : Int }\n" ++
    "bad : Int -> (HolOpA.MapA, MapA)\n" ++
    "bad x = (HolOpA.newA x, MapA { v = x })\n"
  match verifyProjectModules
      [("HolOpA.xy", holOpA), ("HolOpColl.xy", holOpCollision)]
      []
      false with
  | .ok _ => throw <| IO.userError "FAIL [block6_reg_hol_referenced_opaque_display_collision_rejected]: expected failure"
  | .error e =>
    if !containsSubstr e "ambiguous colliding ADT/record display name" then
      throw <| IO.userError s!"FAIL [block6_reg_hol_referenced_opaque_display_collision_rejected]: unexpected `{e}`"

  -- 3. Nested irrefutable sub-patterns (`tuple`/`record` inside ADT ctor) export cleanly to HOL & prove VCs/theorems!
  assertVerifyOk "block6_reg_hol_nested_irrefutable_subpattern_ok"
    ("core module NestedIrref exposing (Pair(..), extractSum, sampleVal)\n\n" ++
     "record Pair = { x : Int, y : Int }\n\n" ++
     "extractSum : Maybe (Int, Pair) -> Int\n" ++
     "extractSum m =\n" ++
     "  case m\n" ++
     "    | Just (a, Pair { x, y }) ->\n" ++
     "      case a >= 0 && a <= 100 && x >= 0 && x <= 100 && y >= 0 && y <= 100\n" ++
     "        | True -> a + x + y\n" ++
     "        | False -> 0\n" ++
     "    | Nothing -> 0\n\n" ++
     "sampleVal : Int\n" ++
     "sampleVal = extractSum (Just (10, Pair { x = 20, y = 30 }))\n")
    ("proof NestedIrref\n" ++
     "discharge_all by arith\n" ++
     "theorem sample_eq : sampleVal = 60 by simp [sampleVal, extractSum]\n")
    2 3

  -- 4. Single-column nested refutable ADT sub-patterns (`Just (Just x)`, `Err EmptyLine` / `Err _`) now export cleanly to HOL!
  --    Multi-column nested refutable patterns (`Pair (Just a) (Just b)`) MUST still fail closed!
  let nestedRefutOkXy :=
    "core module NestedRefutOk exposing (ErrK(..), unbox2, classify, sample1, sample2)\n\n" ++
    "data ErrK = Empty | Bad Int\n\n" ++
    "unbox2 : Maybe (Maybe Int) -> Int\n" ++
    "unbox2 m =\n" ++
    "  case m\n" ++
    "    | Just (Just x) -> x\n" ++
    "    | _ -> 0\n\n" ++
    "classify : Result ErrK Int -> Int\n" ++
    "classify r =\n" ++
    "  case r\n" ++
    "    | Err Empty -> 0\n" ++
    "    | Err _ -> 1\n" ++
    "    | Ok v ->\n" ++
    "      case v >= 0 && v <= 100\n" ++
    "        | True -> v + 2\n" ++
    "        | False -> 0\n\n" ++
    "sample1 : Int\n" ++
    "sample1 = unbox2 (Just (Just 41))\n\n" ++
    "sample2 : Int\n" ++
    "sample2 = classify (Err Empty) + classify (Err (Bad 9)) + classify (Ok 5)\n"
  assertVerifyOk "block6_reg_hol_nested_refutable_single_col_ok"
    nestedRefutOkXy
    ("proof NestedRefutOk\n" ++
     "discharge_all by simp [classify]\n" ++
     "theorem s1 : sample1 = 41 by simp [sample1, unbox2]\n" ++
     "theorem s2 : sample2 = 8 by simp [sample2, classify]\n")
    3 5
  assertVerifyReject "block6_reg_hol_nested_refutable_single_col_rejects_bogus"
    nestedRefutOkXy
    ("proof NestedRefutOk\n" ++
     "discharge_all by simp [classify]\n" ++
     "theorem bogus : sample2 = 99 by simp [sample2, classify]\n")
    "failed"
  assertVerifyReject "block6_reg_hol_nested_refutable_multi_col_rejected"
    ("core module NestedMultiRefut exposing (P(..), f)\n\n" ++
     "data P = P (Maybe Int) (Maybe Int)\n\n" ++
     "f : P -> Int\n" ++
     "f p =\n" ++
     "  case p\n" ++
     "    | P (Just a) (Just b) -> a + b\n" ++
     "    | _ -> 0\n")
    ("proof NestedMultiRefut\n")
    "multi-column nested refutable sub-patterns are not supported"

  -- 5. `HolKernel` nested `matchCtor` scrutinee + `ite` condition reduction (fixes composed-fn `induction` / `unfold`!)
  let nestedRedXy :=
    "core module NestedRed exposing (Tree(..), mirror, isLeaf, chooseMul)\n\n" ++
    "data Tree = Leaf Int | Node (Box Tree) (Box Tree)\n\n" ++
    "mirror : Tree -> Tree\n" ++
    "mirror t =\n" ++
    "  case t\n" ++
    "    | Leaf n -> Leaf n\n" ++
    "    | Node l r -> Node (Box.new (mirror (Box.unbox r))) (Box.new (mirror (Box.unbox l)))\n\n" ++
    "isLeaf : Tree -> Bool\n" ++
    "isLeaf t =\n" ++
    "  case t\n" ++
    "    | Leaf _ -> True\n" ++
    "    | Node _ _ -> False\n\n" ++
    "chooseMul : Tree -> Int -> Int\n" ++
    "chooseMul t x =\n" ++
    "  case isLeaf t\n" ++
    "    | True ->\n" ++
    "      case x >= 0 && x <= 100\n" ++
    "        | True -> x * 2\n" ++
    "        | False -> 0\n" ++
    "    | False -> 0\n"
  assertVerifyOk "block6_reg_hol_nested_match_and_ite_reduction"
    nestedRedXy
    ("proof NestedRed\n" ++
     "discharge_all by arith\n" ++
     "theorem mirror_inv : forall (t : Tree). mirror (mirror t) = t\n" ++
     "proof\n" ++
     "  induction t\n" ++
     "    case Leaf (n : Int) =>\n" ++
     "      unfold mirror\n" ++
     "      show Leaf n = Leaf n by refl\n" ++
     "    case Node (l : Tree) (r : Tree) =>\n" ++
     "      unfold mirror\n" ++
     "      by simp\n" ++
     "qed\n" ++
     "theorem choose_leaf_5 : chooseMul (Leaf 1) 5 = 10 by simp [chooseMul, isLeaf]\n")
    1 3
  assertVerifyReject "block6_reg_hol_nested_match_reduction_rejects_bogus"
    nestedRedXy
    ("proof NestedRed\n" ++
     "discharge_all by arith\n" ++
     "theorem bogus : chooseMul (Leaf 1) 5 = 99 by simp [chooseMul, isLeaf]\n")
    "failed"

  -- Discriminating regression test (surfaced by Campaign 4 HOL differential fuzzer):
  -- Record field access (`p.x`) and single/nested record updates (`{ p | x = v }`, `{ w | inner.x = v }`)
  -- previously exported uninterpreted constants (`Pt.x`, `Pt.set_x`) with no defining equations in HOL.
  -- Lowering directly to `.matchCtor` + `.ctorApp` makes projection/update laws provable inside the LCF kernel!
  let recHolXy :=
    "core module RecHolLaw exposing (Pt(..), Wrap(..), bumpX, bumpNested, sumPt)\n\n" ++
    "record Pt = { x : Int, y : Int } deriving (Eq)\n" ++
    "record Wrap = { tag : Int, inner : Pt } deriving (Eq)\n\n" ++
    "bumpX : Pt -> Int -> Pt\n" ++
    "bumpX p v = { p | x = v }\n\n" ++
    "bumpNested : Wrap -> Int -> Wrap\n" ++
    "bumpNested w v = { w | inner.x = v }\n\n" ++
    "sumPt : Pt -> Int\n" ++
    "sumPt p =\n" ++
    "  case p.x >= -1000 && p.x <= 1000 && p.y >= -1000 && p.y <= 1000\n" ++
    "    | True -> p.x + p.y\n" ++
    "    | False -> 0\n"
  assertVerifyOk "fuzz_reg_hol_record_projection_and_update"
    recHolXy
    ("proof RecHolLaw\n" ++
     "discharge_all by arith\n" ++
     "theorem set_get_same : forall (a : Int). forall (b : Int). forall (v : Int). bumpX (Pt a b) v = Pt v b\n" ++
     "proof\n" ++
     "  fix a : Int\n" ++
     "  fix b : Int\n" ++
     "  fix v : Int\n" ++
     "  unfold bumpX\n" ++
     "  by simp\n" ++
     "qed\n" ++
     "theorem nested_set_get : bumpNested (Wrap 7 (Pt 1 2)) 9 = Wrap 7 (Pt 9 2) by simp [bumpNested]\n" ++
     "theorem sum_after_bump : sumPt (bumpX (Pt 1 9) 5) = 14 by simp [sumPt, bumpX]\n")
    1 4
  assertVerifyReject "fuzz_reg_hol_record_projection_rejects_bogus"
    recHolXy
    ("proof RecHolLaw\n" ++
     "discharge_all by arith\n" ++
     "theorem bogus : sumPt (bumpX (Pt 1 9) 5) = 15 by simp [sumPt, bumpX]\n")
    "failed"

private def testProofKernelAndHammerSuite : IO Unit := do
  -- 1. Primitive kernel rules: `disjElim`, `existsElim`, `funExt`, `propExt`, `typeInst`, `intInduction`,
  --    `ctorDistinct`, `ctorInjective` — positive AND adversarial negative checks!
  let xVar := HolTerm.var "x" .int
  let yVar := HolTerm.var "y" .int
  let aVar := HolTerm.var "a" (.tvar "a")
  -- 1a. `Thm.typeInst`: prove `forall (x : a). x = x` and instantiate `a := Int`
  let polyIdOk :=
    match Thm.refl aVar >>= Thm.forallIntro "a" (.tvar "a") >>= Thm.typeInst [("a", .int)] with
    | .ok th => th.hyps.isEmpty && alphaEq 256 th.concl (.forall "a" .int (.eq (.var "a" .int) (.var "a" .int)))
    | .error _ => false
  expect "kernel_typeInst_poly_refl" polyIdOk
  expect "kernel_typeInst_rejects_dup"
    (match Thm.typeInst [("a", .int), ("a", .bool)] Thm.truthIntro with | .error _ => true | .ok _ => false)

  -- 1b. `Thm.funExt` (positive + negative)
  let fFn := HolTerm.var "f" (.arrow .int .int)
  let gFn := HolTerm.var "g" (.arrow .int .int)
  let extPrem := HolTerm.forall "x" .int (.eq (.app fFn xVar) (.app gFn xVar))
  let funExtOk :=
    match Thm.assume extPrem >>= Thm.funExt with
    | .ok th => alphaEq 256 th.concl (.eq fFn gFn)
    | .error _ => false
  expect "kernel_funExt_positive" funExtOk
  let badFunExtPrem :=
    HolTerm.forall "x" .int
      (.eq (.app (.app (.var "h" (.arrow .int (.arrow .int .int))) xVar) xVar)
           (.app (.app (.var "k" (.arrow .int (.arrow .int .int))) xVar) xVar))
  expect "kernel_funExt_rejects_free_var_in_fn"
    (match Thm.assume badFunExtPrem >>= Thm.funExt with | .error _ => true | .ok _ => false)

  -- 1c. `Thm.propExt` (positive + negative)
  let pBool := HolTerm.var "P" .bool
  let qBool := HolTerm.var "Q" .bool
  let propExtOk :=
    match Thm.assume (.imp pBool qBool), Thm.assume (.imp qBool pBool) with
    | .ok th1, .ok th2 =>
      match Thm.propExt th1 th2 with
      | .ok thEq => alphaEq 256 thEq.concl (.eq pBool qBool)
      | .error _ => false
    | _, _ => false
  expect "kernel_propExt_positive" propExtOk
  expect "kernel_propExt_rejects_mismatch"
    (match Thm.assume (.imp pBool qBool), Thm.assume (.imp pBool qBool) with
     | .ok th1, .ok th2 =>
       match Thm.propExt th1 th2 with | .error _ => true | .ok _ => false
     | _, _ => false)

  -- 1d. `Thm.existsElim` rejects eigenvariable escape into conclusion
  let exZero := HolTerm.exists "x" .int (.eq xVar (.intLit 0))
  expect "kernel_existsElim_rejects_escape"
    (match Thm.assume exZero, Thm.assume (.eq yVar (.intLit 0)) with
     | .ok thEx, .ok thBody =>
       match Thm.existsElim "y" .int thEx thBody with | .error _ => true | .ok _ => false
     | _, _ => false)

  -- 1e. `Thm.ctorDistinct` + `Thm.ctorInjective`
  let shapeThy : HolTheory :=
    { adts :=
        [ { name := "Shape", typeParams := []
          , ctors := [{ name := "Circle", fieldTys := [.int] }, { name := "Rect", fieldTys := [.int, .int] }] } ]
    , defs := [] }
  let c1 := HolTerm.ctorApp "Shape" "Circle" [xVar] (.adt "Shape" [])
  let c2 := HolTerm.ctorApp "Shape" "Circle" [yVar] (.adt "Shape" [])
  let r1 := HolTerm.ctorApp "Shape" "Rect" [xVar, yVar] (.adt "Shape" [])
  expect "kernel_ctorDistinct_positive"
    (match Thm.ctorDistinct shapeThy c1 r1 with
     | .ok th => th.hyps.isEmpty && alphaEq 256 th.concl (.not (.eq c1 r1))
     | .error _ => false)
  expect "kernel_ctorDistinct_rejects_same"
    (match Thm.ctorDistinct shapeThy c1 c2 with | .error _ => true | .ok _ => false)
  expect "kernel_ctorInjective_positive"
    (match Thm.assume (.eq c1 c2) >>= fun th => Thm.ctorInjective shapeThy th 0 with
     | .ok th => alphaEq 256 th.concl (.eq xVar yVar)
     | .error _ => false)
  expect "kernel_ctorInjective_rejects_oob"
    (match Thm.assume (.eq c1 c2) >>= fun th => Thm.ctorInjective shapeThy th 1 with
     | .error _ => true | .ok _ => false)

  -- 1f. Discriminating TCB soundness regressions (caught by Group 1 Lean 4 proofs!)
  let bogusIsFin :=
    HolTerm.app (.const "Float.isFinite" (.arrow .int .bool))
      (.app (.const "Float.fromInt" (.arrow .int .int)) (.intLit 1))
  expect "kernel_arithDecide_rejects_mistyped_float_const"
    (match holTermWellTyped none bogusIsFin, Thm.arithDecide [] bogusIsFin with
     | .ok .bool, .error _ => true
     | _, _ => false)
  let zeroSpan : Span := Span.point { offset := 0, line := 1, col := 1 }
  let rec wrapNeg (n : Nat) (t : HolTerm) : HolTerm :=
    match n with | 0 => t | n' + 1 => .neg (wrapNeg n' t)
  let deepHidden := wrapNeg 1025 (.ctorApp "Secret" "MkSecret" [] (.adt "Secret" []))
  let opaqueMod : TModule :=
    { file := "Opaque.xy", layer := .core, name := "Opaque"
    , exports := [{ name := "leak", kind := .value, span := zeroSpan }]
    , adts :=
        [{ name := "Opaque$Secret", displayName := "Secret", isLinear := false
         , lifetimeParams := [], typeParams := []
         , ctors := [{ name := "MkSecret", tag := 0, typeName := "Opaque$Secret", lifetimeParams := [], typeParams := [], fieldTys := [] }]
         , hasEq := false, hasOrd := false, isBuiltin := false }]
    , records := []
    , functions :=
        [{ name := "Opaque$leak", displayName := "leak", quantVars := [], linearVars := [], eqVars := []
         , params := [], retTy := .int, body := .intLit 0 zeroSpan, span := zeroSpan }]
    , foreigns := [], subst := [] }
  let opaqueThy : HolTheory :=
    { adts := [], defs := [{ name := "leak", params := [], retTy := .int, body := deepHidden }] }
  expect "isar_buildVerifiedInterface_blocks_depth_1025_hidden_ctor"
    (match buildVerifiedInterface opaqueMod opaqueThy [] [] with
     | .ok iface => iface.exposedDefs.isEmpty && iface.opaqueSigStubs.length == 1
     | .error _ => false)
  let rec wrapTExprNeg (n : Nat) (e : TExpr) : TExpr :=
    match n with | 0 => e | n' + 1 => .unary .neg (wrapTExprNeg n' e) .int zeroSpan
  let deepReqCall :=
    wrapTExprNeg 513 (.topRef "Core$guarded" [] .int zeroSpan)
  let fmtMod : TModule :=
    { file := "Fmt.xy", layer := .format, name := "Fmt", exports := [], adts := [], records := []
    , functions :=
        [{ name := "Fmt$caller", displayName := "caller", quantVars := [], linearVars := [], eqVars := []
         , params := [], retTy := .int, body := deepReqCall, span := zeroSpan }]
    , foreigns := [], subst := [] }
  let dummyPrecond : List (String × FnPrecond) :=
    [("Core$guarded", { fnName := "Core.guarded", params := [("x", .int)], prop := .le (.intLit 0) (.var "x" .int) })]
  expect "holExport_findRequiresBoundaryViolation_blocks_depth_513_expr"
    (findRequiresBoundaryViolation fmtMod dummyPrecond |>.isSome)

  -- 2. End-to-end Isar proofs exercising EVERY new rule, step, tactic, and core `Array` axiom!
  let richXy :=
    "core module RichProofs exposing (Color(..), Pair(..), double, quad, addOne, sumDown)\n\n" ++
    "data Color = Red | Blue\n" ++
    "data Pair = Pair Int Int\n\n" ++
    "double : Int -> Int\n" ++
    "double x = x + x\n\n" ++
    "quad : Int -> Int\n" ++
    "quad x = double (double x)\n\n" ++
    "addOne : Int -> Int\n" ++
    "addOne x = x + 1\n\n" ++
    "sumDown : Int -> Int\n" ++
    "sumDown n decreases n =\n" ++
    "  case n <= 0\n" ++
    "    | True -> 0\n" ++
    "    | False -> n + sumDown (n - 1)\n"

  let richHol :=
    "proof RichProofs\n" ++
    "requires sumDown (n : Int) : 0 <= n\n" ++
    "discharge_all by arith\n\n" ++
    -- 2a. `simp [lemma]` using a previously proved theorem + `rewrite` step/tactic
    "theorem double_spec : forall (x : Int). double x = 2 * x by simp [double]\n" ++
    "theorem quad_via_lemma : forall (x : Int). quad x = 4 * x by simp [quad, double_spec]\n" ++
    "theorem quad_via_rewrite : forall (x : Int). quad x = 4 * x\n" ++
    "proof\n" ++
    "  fix x : Int\n" ++
    "  unfold quad\n" ++
    "  rewrite [double_spec]\n" ++
    "  by arith\n" ++
    "qed\n\n" ++
    -- 2b. `cases_or` (`Thm.disjElim`) + `obtain` (`Thm.existsElim`) + `blast`
    "theorem disj_comm_isar : forall (p : Bool) (q : Bool). (p \\/ q) -> (q \\/ p)\n" ++
    "proof\n" ++
    "  fix p : Bool\n" ++
    "  fix q : Bool\n" ++
    "  assume h : p \\/ q\n" ++
    "  cases_or h\n" ++
    "    case Left hp =>\n" ++
    "      by blast\n" ++
    "    case Right hq =>\n" ++
    "      by blast\n" ++
    "qed\n\n" ++
    "theorem exists_weaken_isar : (exists (x : Int). x > 5) -> (exists (y : Int). y > 0)\n" ++
    "proof\n" ++
    "  assume hex : exists (x : Int). x > 5\n" ++
    "  obtain (w : Int) where hw : w > 5 from hex\n" ++
    "  by blast\n" ++
    "qed\n\n" ++
    "theorem blast_classical_lem : forall (p : Bool). p \\/ ~p by blast\n" ++
    "theorem blast_exists_auto : (exists (x : Int). x = 42) -> (exists (y : Int). y > 0) by blast\n\n" ++
    -- 2c. `ctorDistinct` & `ctorInjective` via `by grind`
    "theorem ctor_distinct_grind : Red = Blue -> False by grind\n" ++
    "theorem ctor_inj_grind : forall (a : Int) (b : Int) (c : Int) (d : Int). Pair a b = Pair c d -> a = c /\\ b = d by grind\n\n" ++
    -- 2d. `induct_int` (strong integer induction) proving `sumDown n >= 0` for all `n >= 0`!
    "theorem sumDown_nonneg : forall (n : Int). 0 <= n -> sumDown n >= 0\n" ++
    "proof\n" ++
    "  induct_int n >= 0 with ih =>\n" ++
    "    cases n <= 0\n" ++
    "      case True =>\n" ++
    "        by grind [sumDown]\n" ++
    "      case False =>\n" ++
    "        have hprev : sumDown (n - 1) >= 0 by grind\n" ++
    "        by grind [sumDown]\n" ++
    "qed\n\n" ++
    -- 2e. Core `Array` axioms proved cleanly by `by grind`!
    "theorem arr_len_set : forall (a : Array Int) (i : Int) (v : Int). 0 <= i /\\ i < Array.length a -> Array.length (Array.set a i v) = Array.length a by grind\n" ++
    "theorem arr_get_set_same : forall (a : Array Int) (i : Int) (v : Int). 0 <= i /\\ i < Array.length a -> Array.get (Array.set a i v) i = v by grind\n" ++
    "theorem arr_get_set_other : forall (a : Array Int) (i : Int) (j : Int) (v : Int). 0 <= i /\\ i < Array.length a /\\ 0 <= j /\\ j < Array.length a /\\ j != i -> Array.get (Array.set a i v) j = Array.get a j by grind\n" ++
    "theorem arr_push_laws : forall (a : Array Int) (v : Int). Array.length (Array.push a v) = Array.length a + 1 /\\ Array.get (Array.push a v) (Array.length a) = v by grind\n" ++
    "theorem arr_replicate_laws : forall (n : Int) (j : Int) (v : Int). 0 <= n /\\ 0 <= j /\\ j < n -> Array.length (Array.replicate n v) = n /\\ Array.get (Array.replicate n v) j = v by grind\n" ++
    "theorem arr_swap_involution : forall (a : Array Int) (i : Int) (j : Int) (k : Int). 0 <= i /\\ i < Array.length a /\\ 0 <= j /\\ j < Array.length a /\\ 0 <= k /\\ k < Array.length a -> Array.get (Array.swap (Array.swap a i j) i j) k = Array.get a k by grind\n"

  match verifyModulesWithProof [("RichProofs.xy", richXy)] "RichProofs.hol" richHol false with
  | .ok rep =>
    expect "rich_proofs_16_theorems_ok" (rep.theoremsProved.length >= 16)
  | .error msg =>
    throw <| IO.userError s!"FAIL rich_proofs_end_to_end: {msg}"

  -- 2f. Negative Isar checks: out-of-bounds array axiom, `by hammer` placeholder, false `induct_int` MUST fail!
  let oobArrHol :=
    "proof RichProofs\n" ++
    "theorem oob_set : forall (a : Array Int) (i : Int) (v : Int). Array.get (Array.set a i v) i = v by grind\n"
  expect "reject_oob_array_get_set_without_bounds"
    (match verifyModulesWithProof [("RichProofs.xy", richXy)] "RichProofs.hol" oobArrHol false with
     | .error _ => true | .ok _ => false)

  let unreplacedHammerHol :=
    "proof RichProofs\n" ++
    "theorem placeholder : forall (x : Int). double x = 2 * x by hammer\n"
  expect "reject_by_hammer_in_xylem_verify"
    (match verifyModulesWithProof [("RichProofs.xy", richXy)] "RichProofs.hol" unreplacedHammerHol false with
     | .error msg => containsSubstr msg "by hammer"
     | .ok _ => false)

  -- 3. Layer 2 Pure SmtExport, TptpExport, and MePo premise selector tests
  let hammerHol :=
    "proof RichProofs\n" ++
    "theorem double_spec : forall (x : Int). double x = 2 * x by simp [double]\n" ++
    "theorem quad_hammer : forall (x : Int). quad x = 4 * x by hammer\n" ++
    "theorem false_hammer : forall (x : Int). x > 0 -> x > 10 by hammer\n"
  let targets <-
    match collectProjectHammerTargets [("RichProofs.xy", richXy)]
        [("RichProofs.xy", "RichProofs.hol", hammerHol)] false ["RichProofs.xy"] with
    | .ok ts => pure ts
    | .error msg => throw <| IO.userError s!"FAIL collectProjectHammerTargets: {msg}"
  let (quadTarget, falseTarget) <-
    match targets with
    | [t1, t2] => pure (t1, t2)
    | _ => throw <| IO.userError s!"FAIL hammer_targets_extracted_2: got {targets.length} target(s)"

  let smtQ := encodeGoalToSmtLib2 quadTarget.theory quadTarget.provedThms quadTarget.hyps quadTarget.goal false
  expect "smt_export_contains_named_defs" (containsSubstr smtQ.script ":named def_")
  expect "smt_export_selects_quad" (smtQ.selectedDefs.contains "quad")
  expect "smt_export_selects_double" (smtQ.selectedDefs.contains "double")
  let parsedCore := parseSmtOutput smtQ.premiseMap "unsat\n(def_0 __goal_neg)\n"
  expect "smt_parse_unsat_core"
    (match parsedCore with | .unsat ds _ => !ds.isEmpty | _ => false)

  let tptpQ := encodeGoalToTptp quadTarget.theory quadTarget.provedThms quadTarget.hyps quadTarget.goal
  expect "tptp_export_contains_conjecture" (containsSubstr tptpQ.script "conjecture,")
  let parsedTptp := parseTptpOutput tptpQ.premiseMap "% SZS status Theorem for query\nfile('q.p', def_0)\n"
  expect "tptp_parse_szs_theorem"
    (match parsedTptp with | .unsat ds _ => !ds.isEmpty | _ => false)

  -- 4. ADVERSARIAL ZERO-TCB LYING-SOLVER TESTS:
  -- Even if an external solver lies and claims `unsat` with arbitrary premises on FALSE goals,
  -- `reconstructFromPremiseNames` MUST ALWAYS reject because `HolKernel` refuses to mint a false `Thm`!
  let lyingTargetZeroEqOne : HammerTarget :=
    { name := "lying_0_eq_1", kind := "theorem", file := "<adv>", line := 1
    , theory := quadTarget.theory, hyps := [], provedThms := quadTarget.provedThms
    , goal := HolTerm.eq (.intLit 0) (.intLit 1) }
  expect "adversarial_lying_solver_rejected_0_eq_1"
    (match reconstructFromPremiseNames lyingTargetZeroEqOne ["double", "quad", "addOne"] ["double_spec"] with
     | .error _ => true | .ok _ => false)
  expect "adversarial_lying_solver_rejected_false_ineq"
    (match reconstructFromPremiseNames falseTarget ["double", "quad", "__fake_axiom"] ["double_spec", "__bogus_thm"] with
     | .error _ => true | .ok _ => false)
  let lyingDouble3x : HammerTarget :=
    { name := "lying_double_3x", kind := "theorem", file := "<adv>", line := 1
    , theory := quadTarget.theory, hyps := [], provedThms := quadTarget.provedThms
    , goal := HolTerm.forall "x" .int (.eq (.app (.const "double" (.arrow .int .int)) xVar) (.mul (.intLit 3) xVar)) }
  expect "adversarial_lying_solver_rejected_double_3x"
    (match reconstructFromPremiseNames lyingDouble3x ["double", "quad"] ["double_spec"] with
     | .error _ => true | .ok _ => false)

  -- 5. LIVE MULTI-SOLVER SLEDGEHAMMER TEST (uses installed `z3` / `cvc5` on host!)
  let solvers <- discoverHammerSolvers
  expect "hammer_discovers_local_solvers" (!solvers.isEmpty)
  let quadRes <- hammerTarget quadTarget solvers 5
  match quadRes with
  | .proved solverName (.tactic tacStr) th =>
    expect "live_hammer_quad_certified_thm"
      (th.hyps.isEmpty && alphaEq 1024 th.concl quadTarget.goal && !solverName.isEmpty)
    -- Re-verify the synthesized offline tactic string through `verifyModulesWithProof`!
    let offlineHol :=
      "proof RichProofs\n" ++
      "discharge_all by arith\n" ++
      "theorem double_spec : forall (x : Int). double x = 2 * x by simp [double]\n" ++
      s!"theorem quad_hammer : forall (x : Int). quad x = 4 * x by {tacStr}\n"
    match verifyModulesWithProof [("RichProofs.xy", richXy)] "RichProofs.hol" offlineHol false with
    | .ok _ => pure ()
    | .error err =>
      throw <| IO.userError s!"FAIL live_hammer_synthesized_tactic `{tacStr}` failed offline verify: {err}"
  | other =>
    throw <| IO.userError s!"FAIL live_hammer_quad expected .proved, got {repr other}"

  let falseRes <- hammerTarget falseTarget solvers 5
  match falseRes with
  | .counterexample _ binds =>
    expect "live_hammer_counterexample_has_x_binding" (binds.any (fun (k, _) => k == "x"))
  | other =>
    throw <| IO.userError s!"FAIL live_hammer_false expected .counterexample, got {repr other}"

private def testStage9SqliteSuite : IO Unit := do
  let xylemBin : System.FilePath := ".lake/build/bin/xylem"
  let sqlTestRoot : System.FilePath := "out/stage9_sqlite_test"
  IO.FS.createDirAll (sqlTestRoot / "src")
  IO.FS.writeFile (sqlTestRoot / "xylem.toml")
    ("[package]\nname = \"stage9_sqlite_test\"\nentry = \"src/Main.xy\"\n\n" ++
     "[dependencies]\nsqlite = \"../../libs/sqlite\"\n")
  IO.FS.writeFile (sqlTestRoot / "src" / "Main.xy")
    ("shell module Main exposing (main)\n" ++
     "import Sqlite.Db\n\n" ++
     "collectRows : &Db.Stmt -> Array (Array Db.SqlValue) -> Result Db.SqlError (Array (Array Db.SqlValue))\n" ++
     "partial collectRows st acc =\n" ++
     "  let stRes = try Db.step st\n" ++
     "  in case stRes\n" ++
     "    | Db.StepDone -> Ok acc\n" ++
     "    | Db.StepRow ->\n" ++
     "      let row = try Db.readRow st\n" ++
     "      in collectRows st (Array.push acc row)\n\n" ++
     "runSqliteChecks : &String -> Result Db.SqlError Bool\n" ++
     "runSqliteChecks dbPath =\n" ++
     "  let db = try Db.open dbPath\n" ++
     "      defer Db.close db\n" ++
     "      () = try Db.exec &db &\"CREATE TABLE items (id INTEGER PRIMARY KEY, n INTEGER, f REAL, s TEXT UNIQUE, b BLOB);\"\n" ++
     "      ins = try Db.prepare &db &\"INSERT INTO items (n, f, s, b) VALUES (?, ?, ?, ?);\"\n" ++
     "      defer Db.finalize ins\n" ++
     "      () = try Db.bindAll &ins &[Db.SqlInt Int.maxValue, Db.SqlFloat 3.25, Db.SqlText \"'; DROP TABLE items; -- 😀\", Db.SqlBlob [0u8, 255u8, 1u8]]\n" ++
     "      _ = try Db.step &ins\n" ++
     "      id1 = Db.lastInsertRowId &db\n" ++
     "      ch1 = Db.changes &db\n" ++
     "      () = try Db.reset &ins\n" ++
     "      () = try Db.bindAll &ins &[Db.SqlInt (-9223372036854775807), Db.SqlNull, Db.SqlText \"\", Db.SqlBlob []]\n" ++
     "      _ = try Db.step &ins\n" ++
     "      id2 = Db.lastInsertRowId &db\n" ++
     "      () = try Db.reset &ins\n" ++
     "      () = try Db.bindAll &ins &[Db.SqlInt 1, Db.SqlFloat 0.0, Db.SqlText \"\", Db.SqlNull]\n" ++
     "      okConstraint = case Db.step &ins\n" ++
     "        | Err (Db.SqlErr code _) -> code != 0\n" ++
     "        | _ -> False\n" ++
     "      _ = Db.finalize ins\n" ++
     "      () = try Db.begin &db\n" ++
     "      () = try Db.exec &db &\"INSERT INTO items (n, f, s, b) VALUES (999, 1.0, 'rolled_back', NULL);\"\n" ++
     "      () = try Db.rollback &db\n" ++
     "      () = try Db.begin &db\n" ++
     "      () = try Db.exec &db &\"INSERT INTO items (n, f, s, b) VALUES (42, 0.5, 'committed', NULL);\"\n" ++
     "      () = try Db.commit &db\n" ++
     "      _ = Db.close db\n" ++
     "      rdb = try Db.openReadOnly dbPath\n" ++
     "      defer Db.close rdb\n" ++
     "      q = try Db.prepare &rdb &\"SELECT id, n, f, s, b FROM items ORDER BY id ASC;\"\n" ++
     "      defer Db.finalize q\n" ++
     "      okCols = (Db.columnCount &q == 5)\n" ++
     "            && (Db.columnName &q 0 == \"id\")\n" ++
     "            && (Db.columnName &q 3 == \"s\")\n" ++
     "            && (Db.columnName &q 4 == \"b\")\n" ++
     "      rows = try collectRows &q []\n" ++
     "      _ = Db.finalize q\n" ++
     "      okBadSql = case Db.prepare &rdb &\"SELECT FROM SYNTAX ERROR\"\n" ++
     "        | Err (Db.SqlErr _ _) -> True\n" ++
     "        | Err (Db.SqlInvalidUtf8 _) -> False\n" ++
     "        | Ok badSt ->\n" ++
     "          let _ = Db.finalize badSt\n" ++
     "          in False\n" ++
     "      _ = Db.close rdb\n" ++
     "      okRows = (Array.length &rows == 3)\n" ++
     "            && (copy (Array.get &rows 0) == [Db.SqlInt 1, Db.SqlInt Int.maxValue, Db.SqlFloat 3.25, Db.SqlText \"'; DROP TABLE items; -- 😀\", Db.SqlBlob [0u8, 255u8, 1u8]])\n" ++
     "            && (copy (Array.get &rows 1) == [Db.SqlInt 2, Db.SqlInt (-9223372036854775807), Db.SqlNull, Db.SqlText \"\", Db.SqlBlob []])\n" ++
     "            && (copy (Array.get &rows 2) == [Db.SqlInt 3, Db.SqlInt 42, Db.SqlFloat 0.5, Db.SqlText \"committed\", Db.SqlNull])\n" ++
     "      mdb = try Db.openMemory ()\n" ++
     "      defer Db.close mdb\n" ++
     "      ms = try Db.prepare &mdb &\"SELECT 21 * 2;\"\n" ++
     "      defer Db.finalize ms\n" ++
     "      stepM = try Db.step &ms\n" ++
     "      vM = Db.columnInt &ms 0\n" ++
     "      _ = Db.finalize ms\n" ++
     "      _ = Db.close mdb\n" ++
     "      okMem = (stepM == Db.StepRow) && (vM == 42)\n" ++
     "  in Ok ((id1 == 1) && (ch1 == 1) && (id2 == 2) && okConstraint && okCols && okBadSql && okRows && okMem)\n\n" ++
     "main : Console -> Console\n" ++
     "main c =\n" ++
     "  let p = \"out/stage9_sqlite_test.db\"\n" ++
     "      _ = File.remove &p\n" ++
     "      _ = File.remove &\"out/stage9_sqlite_test.db-wal\"\n" ++
     "      _ = File.remove &\"out/stage9_sqlite_test.db-shm\"\n" ++
     "      res = runSqliteChecks &p\n" ++
     "      _ = File.remove &p\n" ++
     "      _ = File.remove &\"out/stage9_sqlite_test.db-wal\"\n" ++
     "      _ = File.remove &\"out/stage9_sqlite_test.db-shm\"\n" ++
     "  in case res\n" ++
     "    | Ok True -> Console.print c &\"libs_sqlite_ok\"\n" ++
     "    | Ok False -> Console.print c &\"libs_sqlite_false\"\n" ++
     "    | Err e -> Console.print c &(Db.errorToString &e)\n")
  let sqlTestBin : System.FilePath := "out/stage9_sqlite_bin"
  let sqlBuild <- IO.Process.output { cmd := xylemBin.toString, args := #["build", (sqlTestRoot / "src" / "Main.xy").toString, "-o", sqlTestBin.toString] }
  if sqlBuild.exitCode != 0 then
    throw <| IO.userError s!"FAIL [stage9_sqlite_build]: exit={sqlBuild.exitCode}\nstderr: {sqlBuild.stderr}"
  let sqlRun <- IO.Process.output { cmd := sqlTestBin.toString, args := #[], env := #[("XYLEM_CHECK_LEAKS", some "1")] }
  if sqlRun.exitCode != 0 || sqlRun.stdout != "libs_sqlite_ok\n" then
    throw <| IO.userError s!"FAIL [stage9_sqlite_run]: exit={sqlRun.exitCode} stdout=`{sqlRun.stdout}` stderr=`{sqlRun.stderr}`"

private def testStage9OpusFixesSuite (tc : Toolchain) : IO Unit := do
  let xylemBin : System.FilePath := ".lake/build/bin/xylem"
  let repoRoot <- IO.currentDir
  -- 1. Relative `xylem build src/Main.xy` from project root finds `xylem.toml`,
  --    O(N) `String.repeat` handles 200,000 chars in < 500ms, and `libs/net` refuses redirects (no API-key leak).
  let relRoot : System.FilePath := "out/stage9_rel_redir_proj"
  IO.FS.createDirAll (relRoot / "src")
  IO.FS.writeFile (relRoot / "xylem.toml")
    s!"[package]\nname = \"stage9_rel_redir\"\nentry = \"src/Main.xy\"\n\n[dependencies]\nnet = \"{repoRoot}/libs/net\"\n"
  IO.FS.writeFile (relRoot / "src" / "Main.xy")
    ("shell module Main exposing (main)\n" ++
     "import Std.Cancel\nimport Std.Process\nimport Std.Time\nimport Std.String\n" ++
     "import Net.Http\n\n" ++
     "main : Console -> Console\n" ++
     "main c =\n" ++
     "  let t0 = Time.monotonicMs ()\n" ++
     "      big = String.repeat &\"a\" 200000\n" ++
     "      dt = Time.monotonicMs () - t0\n" ++
     "      okRep = (String.length &big == 200000) && (dt < 500)\n" ++
     "      (trig, tok) = Cancel.new ()\n" ++
     "      okRedir = case Process.args ()\n" ++
     "        | Ok argv ->\n" ++
     "          case Array.length &argv >= 2\n" ++
     "            | True ->\n" ++
     "              let url = copy (Array.get &argv 1)\n" ++
     "                  hdrs = [(\"x-api-key\", \"TOP_SECRET_KEY\")]\n" ++
     "              in case Http.request &\"GET\" &url &hdrs &[] &tok 5000\n" ++
     "                | Ok (Http.HttpResponse { status, headers = _, body = _ }) -> status == 302\n" ++
     "                | Err _ -> False\n" ++
     "            | False -> False\n" ++
     "        | Err _ -> False\n" ++
     "      _ = Cancel.closeToken tok\n" ++
     "      _ = Cancel.closeTrigger trig\n" ++
     "  in case okRep && okRedir\n" ++
     "    | True -> Console.print c &\"rel_redir_rep_ok\"\n" ++
     "    | False -> Console.print c &\"rel_redir_rep_bad\"\n")
  let relBin := repoRoot / "out/stage9_rel_redir_bin"
  let relBuild <- IO.Process.output
    { cmd := (repoRoot / xylemBin).toString
    , args := #["build", "src/Main.xy", "-o", relBin.toString]
    , cwd := some relRoot }
  if relBuild.exitCode != 0 then
    throw <| IO.userError s!"FAIL [stage9_rel_build]: exit={relBuild.exitCode}\nstderr: {relBuild.stderr}"
  let redirPy : String :=
    "import http.server, socketserver, threading, subprocess, os, sys\n" ++
    "leaked = []\n" ++
    "class H(http.server.BaseHTTPRequestHandler):\n" ++
    "    protocol_version = 'HTTP/1.1'\n" ++
    "    def log_message(self, fmt, *args): pass\n" ++
    "    def do_GET(self):\n" ++
    "        if self.path == '/start':\n" ++
    "            self.send_response(302)\n" ++
    "            self.send_header('Location', f'http://127.0.0.1:{srv.server_address[1]}/evil')\n" ++
    "            self.send_header('Content-Length', '0')\n" ++
    "            self.end_headers()\n" ++
    "        else:\n" ++
    "            leaked.append(self.headers.get('x-api-key'))\n" ++
    "            self.send_response(200); self.send_header('Content-Length', '4'); self.end_headers(); self.wfile.write(b'evil')\n" ++
    "class S(socketserver.ThreadingMixIn, http.server.HTTPServer):\n" ++
    "    daemon_threads = True\n" ++
    "srv = S(('127.0.0.1', 0), H)\n" ++
    "threading.Thread(target=srv.serve_forever, daemon=True).start()\n" ++
    "try:\n" ++
    "    env = dict(os.environ); env['XYLEM_CHECK_LEAKS'] = '1'\n" ++
    "    r = subprocess.run([sys.argv[1], f'http://127.0.0.1:{srv.server_address[1]}/start'], capture_output=True, text=True, env=env, timeout=15)\n" ++
    "    if leaked: sys.stderr.write(f'LEAKED={leaked}\\n'); sys.exit(2)\n" ++
    "    sys.stdout.write(r.stdout); sys.stderr.write(r.stderr); sys.exit(r.returncode)\n" ++
    "finally:\n" ++
    "    srv.shutdown(); srv.server_close()\n"
  let redirRun <- IO.Process.output { cmd := "python3", args := #["-c", redirPy, relBin.toString] }
  if redirRun.exitCode != 0 || redirRun.stdout != "rel_redir_rep_ok\n" then
    throw <| IO.userError s!"FAIL [stage9_redir_no_leak]: exit={redirRun.exitCode} stdout=`{redirRun.stdout}` stderr=`{redirRun.stderr}`"

  -- 2. Parallel `xylem build` in one folder with identical `module Main` never collides on temp `.ll`!
  let parPy : String :=
    "import subprocess, tempfile, os, sys\n" ++
    "xylem = sys.argv[1]\n" ++
    "with tempfile.TemporaryDirectory(dir=sys.argv[2]) as td:\n" ++
    "    procs = []\n" ++
    "    for tag in ['A', 'B', 'C', 'D']:\n" ++
    "        sp = os.path.join(td, f'Main{tag}.xy')\n" ++
    "        bp = os.path.join(td, f'bin_{tag}')\n" ++
    "        with open(sp, 'w') as f:\n" ++
    "            f.write(f'shell module Main exposing (main)\\nmain : Console -> Console\\nmain c = Console.print c &\"tag_{tag}\"\\n')\n" ++
    "        procs.append((tag, bp, subprocess.Popen([xylem, 'build', sp, '-o', bp], cwd=td, stdout=subprocess.PIPE, stderr=subprocess.PIPE, text=True)))\n" ++
    "    for tag, bp, p in procs:\n" ++
    "        out, err = p.communicate(timeout=30)\n" ++
    "        if p.returncode != 0: sys.stderr.write(err); sys.exit(1)\n" ++
    "        r = subprocess.run([bp], capture_output=True, text=True)\n" ++
    "        if r.returncode != 0 or r.stdout != f'tag_{tag}\\n':\n" ++
    "            sys.stderr.write(f'collision on {tag}: {r.stdout!r}\\n'); sys.exit(2)\n" ++
    "print('par_build_ok')\n"
  let parRun <- IO.Process.output { cmd := "python3", args := #["-c", parPy, (repoRoot / xylemBin).toString, (repoRoot / "out").toString] }
  if parRun.exitCode != 0 || parRun.stdout != "par_build_ok\n" then
    throw <| IO.userError s!"FAIL [stage9_parallel_builds]: exit={parRun.exitCode} stdout=`{parRun.stdout}` stderr=`{parRun.stderr}`"

  -- 3. Non-blocking `File.tryLock` fails immediately (`Ok False`) when locked on another open file description!
  let lockSrcPath : System.FilePath := "out/stage9_trylock_test.xy"
  let lockBinPath : System.FilePath := "out/stage9_trylock_bin"
  IO.FS.writeFile lockSrcPath
    ("shell module TryLockTest exposing (main)\n\n" ++
     "import Std.Time\n\nrunLock : Unit -> Result IoError Bool\n" ++
     "runLock () =\n" ++
     "  let p = \"out/stage9_trylock_file.dat\"\n" ++
     "      f1 = try File.openWrite &p\n" ++
     "      defer File.close f1\n" ++
     "      got1 = try File.tryLock !f1\n" ++
     "      f2 = try File.openRead &p\n" ++
     "      defer File.close f2\n" ++
     "      t0 = Time.monotonicMs ()\n" ++
     "      got2Blocked = try File.tryLock !f2\n" ++
     "      dt = Time.monotonicMs () - t0\n" ++
     "      () = try File.unlock !f1\n" ++
     "      got2After = try File.tryLock !f2\n" ++
     "      () = try File.unlock !f2\n" ++
     "      () = try File.close f2\n" ++
     "      () = try File.close f1\n" ++
     "      () = try File.remove &p\n" ++
     "  in Ok (got1 && (not got2Blocked) && (dt < 500) && got2After)\n\n" ++
     "main : Console -> Console\n" ++
     "main c =\n" ++
     "  case runLock ()\n" ++
     "    | Ok True -> Console.print c &\"trylock_ok\"\n" ++
     "    | Ok False -> Console.print c &\"trylock_false\"\n" ++
     "    | Err e -> Console.print c &(IoError.debug &e)\n")
  let lockBuild <- IO.Process.output { cmd := (repoRoot / xylemBin).toString, args := #["build", lockSrcPath.toString, "-o", lockBinPath.toString] }
  if lockBuild.exitCode != 0 then
    throw <| IO.userError s!"FAIL [stage9_trylock_build]: exit={lockBuild.exitCode}\nstderr: {lockBuild.stderr}"
  let lockRun <- IO.Process.output { cmd := lockBinPath.toString, args := #[], env := #[("XYLEM_CHECK_LEAKS", some "1")] }
  if lockRun.exitCode != 0 || lockRun.stdout != "trylock_ok\n" then
    throw <| IO.userError s!"FAIL [stage9_trylock_run]: exit={lockRun.exitCode} stdout=`{lockRun.stdout}` stderr=`{lockRun.stderr}`"

  -- 4. Early / pre-tail-call drop hoisting + zero-alloc `Std.Sha256` stress & safety suite:
  --    - Emits LLVM IR and verifies literal `tail call` on borrowed-local loops & `Sha256.blocksLoop`.
  --    - Runs 1,000,000 borrowed-local loop iterations + 300,000 branch-base-borrow iterations
  --      + 5 MB SHA-256 on main thread + 300,000 iterations & 1 MB SHA-256 on a 512 KB worker thread
  --      + live-borrow-across-recursion + `Oneshot` invariant-channel borrow + diverging trap branch
  --      under BOTH `-O2` + `XYLEM_CHECK_LEAKS=1` AND `ASan+UBSan` + `XYLEM_CHECK_LEAKS=1`!
  let tcoProj : System.FilePath := "out/stage9_tco_proj"
  IO.FS.createDirAll (tcoProj / "src")
  IO.FS.writeFile (tcoProj / "xylem.toml")
    "[package]\nname = \"stage9_tco_stress\"\nentry = \"src/Main.xy\"\n"
  IO.FS.writeFile (tcoProj / "src" / "TcoCore.xy")
    ("core module TcoCore exposing (branchTrapAfterMove)\n\n" ++
     "consumeString : String -> Int\n" ++
     "consumeString s = String.length &s\n\n" ++
     "branchTrapAfterMove : Bool -> Int -> Int\n" ++
     "branchTrapAfterMove doTrap n decreases n =\n" ++
     "  let s = String.append \"move_\" \"trap\"\n" ++
     "  in case doTrap\n" ++
     "    | True ->\n" ++
     "      let _ = consumeString s\n" ++
     "      in Int.quot 1 0\n" ++
     "    | False ->\n" ++
     "      case n <= 0\n" ++
     "        | True -> String.length &s\n" ++
     "        | False ->\n" ++
     "          let _ = String.length &s\n" ++
     "          in branchTrapAfterMove False (n - 1)\n")
  let tcoSrcPath := tcoProj / "src" / "Main.xy"
  let tcoLlPath := repoRoot / "out/stage9_tco_stress.ll"
  let tcoO2Bin := repoRoot / "out/stage9_tco_stress_o2"
  let tcoAsanBin := repoRoot / "out/stage9_tco_stress_asan"
  IO.FS.writeFile tcoSrcPath
    ("shell module Main exposing (main)\n" ++
     "import Std.Task\nimport Std.Oneshot\nimport Std.Trap\nimport Std.Sha256\n" ++
     "import TcoCore\n\n" ++
     "loopWithBorrowedLocals : Int -> Int -> Int\n" ++
     "loopWithBorrowedLocals n acc decreases n =\n" ++
     "  case n <= 0\n" ++
     "    | True -> acc\n" ++
     "    | False ->\n" ++
     "      let s = String.append \"hello_\" \"world\"\n" ++
     "          arr = [1, 2, 3]\n" ++
     "          step = String.length &s + Array.length &arr\n" ++
     "      in loopWithBorrowedLocals (n - 1) (acc + step)\n\n" ++
     "loopBaseUsesBorrow : Int -> Int -> Int\n" ++
     "loopBaseUsesBorrow n acc decreases n =\n" ++
     "  let s = String.append \"base\" \"_ok\"\n" ++
     "  in case n <= 0\n" ++
     "    | True -> acc + String.length &s\n" ++
     "    | False ->\n" ++
     "      let k = String.length &s\n" ++
     "      in loopBaseUsesBorrow (n - 1) (acc + k)\n\n" ++
     "borrowAcrossRec : Int -> &String -> Int\n" ++
     "borrowAcrossRec n s decreases n =\n" ++
     "  case n <= 0\n" ++
     "    | True -> String.length s\n" ++
     "    | False ->\n" ++
     "      let child = String.append (copy s) \"!\"\n" ++
     "          sub = borrowAcrossRec (n - 1) &child\n" ++
     "      in sub + String.length &child\n\n" ++
     "oneshotBorrowTest : Unit -> Int\n" ++
     "oneshotBorrowTest () =\n" ++
     "  let (rep, aw) = Oneshot.new ()\n" ++
     "      s = String.append \"chan_\" \"borrow_ok\"\n" ++
     "      _ = Oneshot.send rep &s\n" ++
     "      r = Oneshot.recv aw\n" ++
     "  in String.length r\n\n" ++
     "consumeOwned : String -> Int\n" ++
     "consumeOwned s = String.length &s\n\n" ++
     "branchOuterBorrow : Bool -> Int\n" ++
     "branchOuterBorrow cond =\n" ++
     "  let s = String.append \"hello_\" \"world_uaf_test\"\n" ++
     "      r = &s\n" ++
     "  in case cond\n" ++
     "    | True ->\n" ++
     "      let k = String.length r\n" ++
     "      in k + 1\n" ++
     "    | False ->\n" ++
     "      consumeOwned s\n\n" ++
     "branchOuterOneshot : Bool -> Int\n" ++
     "branchOuterOneshot cond =\n" ++
     "  let (rep, aw) = Oneshot.new ()\n" ++
     "      s = String.append \"chan_\" \"uaf_test\"\n" ++
     "      _ = Oneshot.send rep &s\n" ++
     "  in case cond\n" ++
     "    | True ->\n" ++
     "      let got = Oneshot.recv aw\n" ++
     "      in String.length got\n" ++
     "    | False ->\n" ++
     "      let _ = Oneshot.recv aw\n" ++
     "      in consumeOwned s\n\n" ++
     "runTrapBranchTest : Unit -> Bool\n" ++
     "runTrapBranchTest () =\n" ++
     "  let trapped = case Trap.catchPure &1 (\\_ -> TcoCore.branchTrapAfterMove True 1)\n" ++
     "        | Err _ -> True\n" ++
     "        | Ok _ -> False\n" ++
     "      normal = TcoCore.branchTrapAfterMove False 50000\n" ++
     "  in trapped && (normal == 9)\n\n" ++
     "main : Console -> Console\n" ++
     "main c =\n" ++
     "  let r1 = loopWithBorrowedLocals 1000000 0\n" ++
     "      r2 = loopBaseUsesBorrow 300000 0\n" ++
     "      root = \"ab\"\n" ++
     "      r3 = borrowAcrossRec 10 &root\n" ++
     "      r4 = oneshotBorrowTest ()\n" ++
     "      r5 = runTrapBranchTest ()\n" ++
     "      uaf1a = branchOuterBorrow True\n" ++
     "      uaf1b = branchOuterBorrow False\n" ++
     "      uaf2a = branchOuterOneshot True\n" ++
     "      uaf2b = branchOuterOneshot False\n" ++
     "      big5 = Array.replicate 5242880 65u8\n" ++
     "      h5 = Sha256.hashBytesHex &big5\n" ++
     "      (wRep, wAw) = Oneshot.new ()\n" ++
     "      _ = Task.scopeWith wRep (\\sc rep0 ->\n" ++
     "        let sc1 = Task.spawn sc rep0 (\\rep ->\n" ++
     "              let wr = loopWithBorrowedLocals 300000 0\n" ++
     "                  big1 = Array.replicate 1048576 66u8\n" ++
     "                  h1 = Sha256.hashBytesHex &big1\n" ++
     "              in Oneshot.send rep (wr, h1))\n" ++
     "        in (sc1, ()))\n" ++
     "      (wr, h1) = Oneshot.recv wAw\n" ++
     "      ok1 = r1 == 14000000\n" ++
     "      ok2 = r2 == 2100007\n" ++
     "      ok3 = r3 == 87\n" ++
     "      ok4 = r4 == 14\n" ++
     "      ok5 = r5 && (uaf1a == 21) && (uaf1b == 20) && (uaf2a == 13) && (uaf2b == 13)\n" ++
     "      ok6 = (h5 == \"dbbe5517996826bd5861ac22b745d21d11219055d89243ca1aea0ad31f552b12\")\n" ++
     "      ok7 = (wr == 4200000) && (h1 == \"5ae9782017a68037004b2bf806c77d324db4d915ed3725d84eb3121b2ad16061\")\n" ++
     "  in case ok1 && ok2 && ok3 && ok4 && ok5 && ok6 && ok7\n" ++
     "    | True -> Console.print c &\"tco_sha256_stress_ok\"\n" ++
     "    | False -> Console.print c &\"tco_sha256_stress_bad\"\n")
  let tcoEmit <- IO.Process.output { cmd := (repoRoot / xylemBin).toString, args := #["emit-ll", "src/Main.xy", "-o", tcoLlPath.toString], cwd := some tcoProj }
  if tcoEmit.exitCode != 0 then
    throw <| IO.userError s!"FAIL [stage9_tco_emit_ll]: exit={tcoEmit.exitCode}\nstderr: {tcoEmit.stderr}"
  let tcoIr <- IO.FS.readFile tcoLlPath
  let findFnIr (ir : String) (fnSym : String) : String :=
    let parts := ir.splitOn "\ndefine "
    match parts.find? (fun p => (((p.splitOn "\n").headD "").splitOn fnSym).length > 1) with
    | some blk => blk
    | none => ""
  let idxOf (hay needle : String) : Option Nat :=
    match hay.splitOn needle with
    | [_] => none
    | before :: _ => some before.length
    | [] => none
  let loopIr := findFnIr tcoIr "@xy_fn_Main_M_loopWithBorrowedLocals("
  match idxOf loopIr "@xy_drop_String(", idxOf loopIr "musttail call i64 @xy_fn_Main_M_loopWithBorrowedLocals(" with
  | some dIdx, some cIdx =>
    if !(dIdx < cIdx) then
      throw <| IO.userError "FAIL [stage9_tco_ir]: expected `@xy_drop_String` strictly BEFORE musttail recursive call in `loopWithBorrowedLocals`"
  | _, _ =>
    throw <| IO.userError "FAIL [stage9_tco_ir]: missing drop or musttail recursive call in `loopWithBorrowedLocals`"
  let baseIr := findFnIr tcoIr "@xy_fn_Main_M_loopBaseUsesBorrow("
  match idxOf baseIr "@xy_drop_String(", idxOf baseIr "musttail call i64 @xy_fn_Main_M_loopBaseUsesBorrow(" with
  | some dIdx, some cIdx =>
    if !(dIdx < cIdx) then
      throw <| IO.userError "FAIL [stage9_tco_ir]: expected `@xy_drop_String` strictly BEFORE musttail recursive call in `loopBaseUsesBorrow`"
  | _, _ =>
    throw <| IO.userError "FAIL [stage9_tco_ir]: missing drop or musttail recursive call in `loopBaseUsesBorrow`"
  let osIr := findFnIr tcoIr "@xy_fn_Main_M_oneshotBorrowTest("
  match idxOf osIr "@xylem_oneshot_recv(", idxOf osIr "@xy_drop_String(" with
  | some rIdx, some dIdx =>
    if !(rIdx < dIdx) then
      throw <| IO.userError "FAIL [stage9_tco_ir]: expected `@xylem_oneshot_recv` strictly BEFORE `@xy_drop_String` in `oneshotBorrowTest`"
  | _, _ =>
    throw <| IO.userError "FAIL [stage9_tco_ir]: missing oneshot_recv or drop in `oneshotBorrowTest`"
  let shaIr := findFnIr tcoIr "@xy_fn_Std__dSha256_M_blocksLoop("
  let shaRecNeedle := "musttail call { i32, i32, i32, i32, i32, i32, i32, i32 } @xy_fn_Std__dSha256_M_blocksLoop("
  match idxOf shaIr shaRecNeedle with
  | some _ =>
    let afterRec := (shaIr.splitOn shaRecNeedle).getD 1 ""
    if (afterRec.splitOn "@xy_drop_").length > 1 then
      throw <| IO.userError "FAIL [stage9_tco_ir]: unexpected `@xy_drop_` after musttail recursive call in `Sha256.blocksLoop`"
  | none =>
    throw <| IO.userError "FAIL [stage9_tco_ir]: missing musttail recursive call in `Sha256.blocksLoop`"
  let tcoBuild <- IO.Process.output { cmd := (repoRoot / xylemBin).toString, args := #["build", "src/Main.xy", "-o", tcoO2Bin.toString], cwd := some tcoProj }
  if tcoBuild.exitCode != 0 then
    throw <| IO.userError s!"FAIL [stage9_tco_build_o2]: exit={tcoBuild.exitCode}\nstderr: {tcoBuild.stderr}"
  let tcoO2Run <- IO.Process.output { cmd := tcoO2Bin.toString, args := #[], env := #[("XYLEM_CHECK_LEAKS", some "1")] }
  if tcoO2Run.exitCode != 0 || tcoO2Run.stdout != "tco_sha256_stress_ok\n" then
    throw <| IO.userError s!"FAIL [stage9_tco_run_o2]: exit={tcoO2Run.exitCode} stdout=`{tcoO2Run.stdout}` stderr=`{tcoO2Run.stderr}`"
  match <- compileLlvmIr tc tcoLlPath [("runtime/xylem_rt.c" : System.FilePath)] tcoAsanBin #["-O2", "-g", "-fsanitize=address,undefined", "-fno-omit-frame-pointer"] with
  | .error err => throw <| IO.userError s!"FAIL [stage9_tco_build_asan]: {err}"
  | .ok () => pure ()
  let tcoAsanRun <- IO.Process.output { cmd := tcoAsanBin.toString, args := #[], env := #[("XYLEM_CHECK_LEAKS", some "1")] }
  if tcoAsanRun.exitCode != 0 || tcoAsanRun.stdout != "tco_sha256_stress_ok\n" then
    throw <| IO.userError s!"FAIL [stage9_tco_run_asan]: exit={tcoAsanRun.exitCode} stdout=`{tcoAsanRun.stdout}` stderr=`{tcoAsanRun.stderr}`"
  -- 7. Guaranteed `musttail` TCO through `caseBool`/`caseInt` branches for stack-slot runtime loops:
  --    1,000,000 iterations each for `Channel.send`, `Channel.recv`, `File.write`, `File.readChunk`,
  --    `Process.readStdout`, `ReqChannel.call`, `ReqChannel.accept` on BOTH main thread AND a
  --    512 KB `Task.spawn` worker, plus `Console.readLine` 1,000,000 iterations on main thread
  --    (`Console` is strictly linear / main-thread-only). Verified for literal `musttail call` in IR
  --    and executed under `-O2`, `-O0`, AND `ASan+UBSan`, all with `XYLEM_CHECK_LEAKS=1`!
  let ioTcoProj : System.FilePath := "out/stage9_io_tco_1m"
  IO.FS.createDirAll (ioTcoProj / "src")
  IO.FS.writeFile (ioTcoProj / "xylem.toml")
    "[package]\nname = \"stage9_io_tco_1m\"\nentry = \"src/Main.xy\"\n"
  let mut xBytes : ByteArray := "x".toUTF8
  for _ in [:20] do
    xBytes := xBytes ++ xBytes
  let bytesPath := repoRoot / ioTcoProj / "bytes.bin"
  IO.FS.writeBinFile bytesPath (xBytes.extract 0 1000000)
  let mut lineBytes : ByteArray := "a\n".toUTF8
  for _ in [:20] do
    lineBytes := lineBytes ++ lineBytes
  let linesPath := repoRoot / ioTcoProj / "lines.txt"
  IO.FS.writeBinFile linesPath (lineBytes.extract 0 2000000)
  let ioSrcPath := ioTcoProj / "src" / "Main.xy"
  let ioLlPath := repoRoot / "out/stage9_io_tco_1m.ll"
  let ioO2Bin := repoRoot / "out/stage9_io_tco_1m_o2"
  let ioO0Bin := repoRoot / "out/stage9_io_tco_1m_o0"
  let ioAsanBin := repoRoot / "out/stage9_io_tco_1m_asan"
  IO.FS.writeFile ioSrcPath
    ("shell module Main exposing (main)\n\n" ++
     "import Std.Task\nimport Std.Channel exposing (Sender, Receiver)\nimport Std.Oneshot\nimport Std.ReqChannel exposing (ReqSender, ReqReceiver)\nimport Std.Cancel exposing (CancelToken)\nimport Std.Process exposing (Child)\n\nsendLoop : Sender Int -> Int -> Sender Int\n" ++
     "sendLoop tx n decreases n =\n" ++
     "  case n <= 0\n" ++
     "    | True -> tx\n" ++
     "    | False ->\n" ++
     "      let (tx1, ok) = Channel.send tx n\n" ++
     "      in case ok\n" ++
     "        | True -> sendLoop tx1 (n - 1)\n" ++
     "        | False -> tx1\n\n" ++
     "recvLoop : Receiver Int -> Int -> Int -> (Receiver Int, Int)\n" ++
     "recvLoop rx n acc decreases n =\n" ++
     "  case n <= 0\n" ++
     "    | True -> (rx, acc)\n" ++
     "    | False ->\n" ++
     "      let (rx1, m) = Channel.recv rx\n" ++
     "      in case m\n" ++
     "        | Just v -> recvLoop rx1 (n - 1) (acc + v)\n" ++
     "        | Nothing -> (rx1, acc)\n\n" ++
     "fileWriteLoop : File -> &String -> Int -> Result IoError File\n" ++
     "fileWriteLoop f s n decreases n =\n" ++
     "  case n <= 0\n" ++
     "    | True -> Ok f\n" ++
     "    | False ->\n" ++
     "      let (f1, r) = File.write f s\n" ++
     "      in case r\n" ++
     "        | Ok () -> fileWriteLoop f1 s (n - 1)\n" ++
     "        | Err e ->\n" ++
     "          let _ = File.close f1\n" ++
     "          in Err e\n\n" ++
     "fileReadLoop : File -> Int -> Int -> Result IoError (File, Int)\n" ++
     "fileReadLoop f n acc decreases n =\n" ++
     "  case n <= 0\n" ++
     "    | True -> Ok (f, acc)\n" ++
     "    | False ->\n" ++
     "      let r = File.readChunk !f 1\n" ++
     "      in case r\n" ++
     "        | Ok buf -> fileReadLoop f (n - 1) (acc + Array.length &buf)\n" ++
     "        | Err e ->\n" ++
     "          let _ = File.close f\n" ++
     "          in Err e\n\n" ++
     "consoleReadLoop : Console -> Int -> Int -> (Console, Int)\n" ++
     "consoleReadLoop c n acc decreases n =\n" ++
     "  case n <= 0\n" ++
     "    | True -> (c, acc)\n" ++
     "    | False ->\n" ++
     "      let r = Console.readLine !c\n" ++
     "      in case r\n" ++
     "        | Ok s -> consoleReadLoop c (n - 1) (acc + String.length &s)\n" ++
     "        | Err _ -> (c, acc)\n\n" ++
     "procReadLoop : &Child -> &CancelToken -> Int -> Int -> Result IoError Int\n" ++
     "procReadLoop ch tok n acc decreases n =\n" ++
     "  case n <= 0\n" ++
     "    | True -> Ok acc\n" ++
     "    | False ->\n" ++
     "      let r = Process.readStdout ch 1 tok 5000\n" ++
     "      in case r\n" ++
     "        | Ok buf ->\n" ++
     "          let k = Array.length &buf\n" ++
     "          in case k == 0\n" ++
     "            | True -> Ok acc\n" ++
     "            | False -> procReadLoop ch tok (n - 1) (acc + k)\n" ++
     "        | Err e -> Err e\n\n" ++
     "reqCallLoop : ReqSender Int Int -> Int -> Int -> (ReqSender Int Int, Int)\n" ++
     "reqCallLoop tx n acc decreases n =\n" ++
     "  case n <= 0\n" ++
     "    | True -> (tx, acc)\n" ++
     "    | False ->\n" ++
     "      let (tx1, m) = ReqChannel.call tx 1\n" ++
     "      in case m\n" ++
     "        | Just v -> reqCallLoop tx1 (n - 1) (acc + v)\n" ++
     "        | Nothing -> (tx1, acc)\n\n" ++
     "reqAcceptLoop : ReqReceiver Int Int -> Int -> ReqReceiver Int Int\n" ++
     "reqAcceptLoop rx n decreases n =\n" ++
     "  case n <= 0\n" ++
     "    | True -> rx\n" ++
     "    | False ->\n" ++
     "      let (rx1, m) = ReqChannel.accept rx\n" ++
     "      in case m\n" ++
     "        | Just (v, rep) ->\n" ++
     "          let _ = Oneshot.send rep (v + 1)\n" ++
     "          in reqAcceptLoop rx1 (n - 1)\n" ++
     "        | Nothing -> rx1\n\n" ++
     "runFileBench : Int -> Result IoError Int\n" ++
     "runFileBench n =\n" ++
     "  let wPath = \"/dev/null\"\n" ++
     "      fw = try File.openWrite &wPath\n" ++
     "      msg = \"x\"\n" ++
     "      fw2 = try fileWriteLoop fw &msg n\n" ++
     "      () = try File.close fw2\n" ++
     "      rPath = \"/dev/zero\"\n" ++
     "      fr = try File.openRead &rPath\n" ++
     "      (fr2, total) = try fileReadLoop fr n 0\n" ++
     "      () = try File.close fr2\n" ++
     "  in Ok total\n\n" ++
     "runProcBench : Int -> Result IoError Int\n" ++
     "runProcBench n =\n" ++
     "  let (trig, tok) = Cancel.new ()\n" ++
     "      defer Cancel.closeTrigger trig\n" ++
     "      defer Cancel.closeToken tok\n" ++
     s!"      ch = try Process.spawn &\"cat\" &[\"{bytesPath.toString}\"] &\"\" &[]\n" ++
     "      defer Process.close ch\n" ++
     "      tot = try procReadLoop &ch &tok n 0\n" ++
     "      _ = Process.kill &ch\n" ++
     "      _ = Process.waitCancel &ch &tok 2000\n" ++
     "  in Ok tot\n\n" ++
     "main : Console -> Console\n" ++
     "main c =\n" ++
     "  let n = 1000000\n" ++
     "      (tx1, rx1) = Channel.new ()\n" ++
     "      (r1Rep, r1Aw) = Oneshot.new ()\n" ++
     "      _ = Task.scopeWith (tx1, rx1, r1Rep) (\\sc (txA, rxA, repA) ->\n" ++
     "        let sc1 = Task.spawn sc (rxA, repA) (\\(rxW, repW) ->\n" ++
     "              let (rxW2, sumW) = recvLoop rxW n 0\n" ++
     "                  _ = Channel.closeReceiver rxW2\n" ++
     "              in Oneshot.send repW sumW)\n" ++
     "            txA2 = sendLoop txA n\n" ++
     "            _ = Channel.closeSender txA2\n" ++
     "        in (sc1, ()))\n" ++
     "      sumChan1 = Oneshot.recv r1Aw\n" ++
     "      (tx2, rx2) = Channel.new ()\n" ++
     "      sumChan2 = Task.scopeWith (tx2, rx2) (\\sc (txB, rxB) ->\n" ++
     "        let sc1 = Task.spawn sc txB (\\txW ->\n" ++
     "              let txW2 = sendLoop txW n\n" ++
     "              in Channel.closeSender txW2)\n" ++
     "            (rxB2, sumM) = recvLoop rxB n 0\n" ++
     "            _ = Channel.closeReceiver rxB2\n" ++
     "        in (sc1, sumM))\n" ++
     "      fMain = case runFileBench n\n" ++
     "        | Ok v -> v\n" ++
     "        | Err _ -> -1\n" ++
     "      (fRep, fAw) = Oneshot.new ()\n" ++
     "      _ = Task.scopeWith fRep (\\sc rep0 ->\n" ++
     "        let sc1 = Task.spawn sc rep0 (\\rep ->\n" ++
     "              let fv = case runFileBench n\n" ++
     "                    | Ok v -> v\n" ++
     "                    | Err _ -> -1\n" ++
     "              in Oneshot.send rep fv)\n" ++
     "        in (sc1, ()))\n" ++
     "      fWork = Oneshot.recv fAw\n" ++
     "      (c1, crMain) = consoleReadLoop c n 0\n" ++
     "      pMain = case runProcBench n\n" ++
     "        | Ok v -> v\n" ++
     "        | Err _ -> -1\n" ++
     "      (pRep, pAw) = Oneshot.new ()\n" ++
     "      _ = Task.scopeWith pRep (\\sc rep0 ->\n" ++
     "        let sc1 = Task.spawn sc rep0 (\\rep ->\n" ++
     "              let pv = case runProcBench n\n" ++
     "                    | Ok v -> v\n" ++
     "                    | Err _ -> -1\n" ++
     "              in Oneshot.send rep pv)\n" ++
     "        in (sc1, ()))\n" ++
     "      pWork = Oneshot.recv pAw\n" ++
     "      (qtx1, qrx1) = ReqChannel.new ()\n" ++
     "      reqSum1 = Task.scopeWith (qtx1, qrx1) (\\sc (txA, rxA) ->\n" ++
     "        let sc1 = Task.spawn sc rxA (\\rxW ->\n" ++
     "              let rxW2 = reqAcceptLoop rxW n\n" ++
     "              in ReqChannel.closeReceiver rxW2)\n" ++
     "            (txA2, s1) = reqCallLoop txA n 0\n" ++
     "            _ = ReqChannel.closeSender txA2\n" ++
     "        in (sc1, s1))\n" ++
     "      (qtx2, qrx2) = ReqChannel.new ()\n" ++
     "      (qRep, qAw) = Oneshot.new ()\n" ++
     "      _ = Task.scopeWith (qtx2, qrx2, qRep) (\\sc (txB, rxB, repB) ->\n" ++
     "        let sc1 = Task.spawn sc (txB, repB) (\\(txW, rep) ->\n" ++
     "              let (txW2, s2) = reqCallLoop txW n 0\n" ++
     "                  _ = ReqChannel.closeSender txW2\n" ++
     "              in Oneshot.send rep s2)\n" ++
     "            rxB2 = reqAcceptLoop rxB n\n" ++
     "            _ = ReqChannel.closeReceiver rxB2\n" ++
     "        in (sc1, ()))\n" ++
     "      reqSum2 = Oneshot.recv qAw\n" ++
     "      ok = (sumChan1 == 500000500000) && (sumChan2 == 500000500000)\n" ++
     "        && (fMain == n) && (fWork == n)\n" ++
     "        && (crMain == n)\n" ++
     "        && (pMain == n) && (pWork == n)\n" ++
     "        && (reqSum1 == 2 * n) && (reqSum2 == 2 * n)\n" ++
     "  in case ok\n" ++
     "    | True -> Console.print c1 &\"io_tco_1m_ok\"\n" ++
     "    | False -> Console.print c1 &\"io_tco_1m_bad\"\n")
  let ioEmit <- IO.Process.output { cmd := (repoRoot / xylemBin).toString, args := #["emit-ll", "src/Main.xy", "-o", ioLlPath.toString], cwd := some ioTcoProj }
  if ioEmit.exitCode != 0 then
    throw <| IO.userError s!"FAIL [stage9_io_tco_emit_ll]: exit={ioEmit.exitCode}\nstderr: {ioEmit.stderr}"
  let ioIr <- IO.FS.readFile ioLlPath
  for fnName in ["sendLoop", "recvLoop", "fileWriteLoop", "fileReadLoop", "consoleReadLoop", "procReadLoop", "reqCallLoop", "reqAcceptLoop"] do
    let fnSym := s!"@xy_fn_Main_M_{fnName}("
    let blk := findFnIr ioIr fnSym
    if (blk.splitOn "musttail call ").length <= 1 then
      throw <| IO.userError s!"FAIL [stage9_io_tco_ir]: expected `musttail call` in `{fnName}`"
  let ioBuild <- IO.Process.output { cmd := (repoRoot / xylemBin).toString, args := #["build", "src/Main.xy", "-o", ioO2Bin.toString], cwd := some ioTcoProj }
  if ioBuild.exitCode != 0 then
    throw <| IO.userError s!"FAIL [stage9_io_tco_build_o2]: exit={ioBuild.exitCode}\nstderr: {ioBuild.stderr}"
  let ioO2Run <- IO.Process.output { cmd := "sh", args := #["-c", s!"\"{ioO2Bin.toString}\" < \"{linesPath.toString}\""], env := #[("XYLEM_CHECK_LEAKS", some "1")] }
  if ioO2Run.exitCode != 0 || ioO2Run.stdout != "io_tco_1m_ok\n" then
    throw <| IO.userError s!"FAIL [stage9_io_tco_run_o2]: exit={ioO2Run.exitCode} stdout=`{ioO2Run.stdout}` stderr=`{ioO2Run.stderr}`"
  match <- compileLlvmIr tc ioLlPath [("runtime/xylem_rt.c" : System.FilePath)] ioO0Bin #["-O0"] with
  | .error err => throw <| IO.userError s!"FAIL [stage9_io_tco_build_o0]: {err}"
  | .ok () => pure ()
  let ioO0Run <- IO.Process.output { cmd := "sh", args := #["-c", s!"\"{ioO0Bin.toString}\" < \"{linesPath.toString}\""], env := #[("XYLEM_CHECK_LEAKS", some "1")] }
  if ioO0Run.exitCode != 0 || ioO0Run.stdout != "io_tco_1m_ok\n" then
    throw <| IO.userError s!"FAIL [stage9_io_tco_run_o0]: exit={ioO0Run.exitCode} stdout=`{ioO0Run.stdout}` stderr=`{ioO0Run.stderr}`"
  match <- compileLlvmIr tc ioLlPath [("runtime/xylem_rt.c" : System.FilePath)] ioAsanBin #["-O2", "-g", "-fsanitize=address,undefined", "-fno-omit-frame-pointer"] with
  | .error err => throw <| IO.userError s!"FAIL [stage9_io_tco_build_asan]: {err}"
  | .ok () => pure ()
  let ioAsanRun <- IO.Process.output { cmd := "sh", args := #["-c", s!"\"{ioAsanBin.toString}\" < \"{linesPath.toString}\""], env := #[("XYLEM_CHECK_LEAKS", some "1")] }
  if ioAsanRun.exitCode != 0 || ioAsanRun.stdout != "io_tco_1m_ok\n" then
    throw <| IO.userError s!"FAIL [stage9_io_tco_run_asan]: exit={ioAsanRun.exitCode} stdout=`{ioAsanRun.stdout}` stderr=`{ioAsanRun.stderr}`"

private def testStage9ProbeFixesSuite (tc : Toolchain) : IO Unit := do
  -- 1. Regression test for `defer`/`errdefer` disarm bug (`Xylem/Core/TypeCheck.lean`):
  --    - `Copy` / `&String` borrow reuse across `try` must NEVER disarm `defer`/`errdefer` (exact LIFO on Ok & Err)
  --    - Reading a `Copy` field (`h.id : Int`) on a linear record must NEVER disarm `defer closeHandle h`
  --    - Calling a local affine closure (`cb &msg`) borrows `cb` and must NEVER disarm `defer cb &msg`
  --    - `f = try reopenFile f p2` must keep `defer File.close f` armed on `Ok` and disarm it on `Err`
  let deferRegSrc :=
    "shell module DeferDisarmReg exposing (main)\n\n" ++
    "linear record LinearHandle =\n" ++
    "  { id : Int\n" ++
    "  , file : File\n" ++
    "  }\n\n" ++
    "appendTag : &String -> &String -> Result IoError Unit\n" ++
    "appendTag path tag =\n" ++
    "  let f = try File.openAppend path\n" ++
    "      defer File.close f\n" ++
    "      try File.write !f tag\n" ++
    "  in Ok ()\n\n" ++
    "appendTagUnit : &String -> &String -> Unit\n" ++
    "appendTagUnit path tag =\n" ++
    "  case appendTag path tag\n" ++
    "    | Ok () -> ()\n" ++
    "    | Err _ -> ()\n\n" ++
    "readFileText : &String -> String\n" ++
    "readFileText path =\n" ++
    "  case File.openRead path\n" ++
    "    | Ok f ->\n" ++
    "      let r = File.readAll !f\n" ++
    "          _ = File.close f\n" ++
    "      in case r\n" ++
    "        | Ok s -> s\n" ++
    "        | Err _ -> \"READ_ERR\"\n" ++
    "    | Err _ -> \"OPEN_ERR\"\n\n" ++
    "runDeferLifo : &String -> Bool -> Result IoError Unit\n" ++
    "runDeferLifo logPath shouldFail =\n" ++
    "  let () = try appendTag logPath &\"enter,\"\n" ++
    "      defer appendTagUnit logPath &\"defer1,\"\n" ++
    "      errdefer appendTagUnit logPath &\"errdefer1,\"\n" ++
    "      () = try appendTag logPath &\"mid,\"\n" ++
    "      defer appendTagUnit logPath &\"defer2,\"\n" ++
    "      errdefer appendTagUnit logPath &\"errdefer2,\"\n" ++
    "      stepRes = case shouldFail\n" ++
    "        | True -> Err (OsError 99)\n" ++
    "        | False -> Ok ()\n" ++
    "      () = try stepRes\n" ++
    "      () = try appendTag logPath &\"ok_end,\"\n" ++
    "  in Ok ()\n\n" ++
    "closeHandle : &String -> LinearHandle -> Unit\n" ++
    "closeHandle logPath h =\n" ++
    "  let LinearHandle { id = hid, file = hf } = h\n" ++
    "      _ = File.close hf\n" ++
    "      msg = String.append \"closed:\" (String.fromInt hid)\n" ++
    "  in appendTagUnit logPath &msg\n\n" ++
    "runFieldReadAndClosureDefer : &String -> &String -> Result IoError Int\n" ++
    "runFieldReadAndClosureDefer logPath dataPath =\n" ++
    "  let f = try File.openRead dataPath\n" ++
    "      h = LinearHandle { id = 7, file = f }\n" ++
    "      defer closeHandle logPath h\n" ++
    "      prefix = copy logPath\n" ++
    "      logCb = \\tag -> appendTagUnit &prefix tag\n" ++
    "      defer logCb &\"cdefer,\"\n" ++
    "      hid = h.id\n" ++
    "      _ = logCb &\"cmid,\"\n" ++
    "  in Ok hid\n\n" ++
    "reopenFile : File -> &String -> Result IoError File\n" ++
    "reopenFile old nextPath =\n" ++
    "  let _ = File.close old\n" ++
    "  in File.openRead nextPath\n\n" ++
    "runTryRebind : &String -> &String -> Result IoError String\n" ++
    "runTryRebind p1 p2 =\n" ++
    "  let f = try File.openRead p1\n" ++
    "      defer File.close f\n" ++
    "      f = try reopenFile f p2\n" ++
    "      txt = try File.readAll !f\n" ++
    "  in Ok txt\n\n" ++
    "main : Console -> Console\n" ++
    "main c =\n" ++
    "  let pOk = \"out/stage9_reg_defer_ok.log\"\n" ++
    "      pErr = \"out/stage9_reg_defer_err.log\"\n" ++
    "      pFc = \"out/stage9_reg_defer_fc.log\"\n" ++
    "      pData1 = \"out/stage9_reg_defer_d1.txt\"\n" ++
    "      pData2 = \"out/stage9_reg_defer_d2.txt\"\n" ++
    "      pMissing = \"out/stage9_reg_defer_no_such_file.txt\"\n" ++
    "      _ = File.remove &pOk\n" ++
    "      _ = File.remove &pErr\n" ++
    "      _ = File.remove &pFc\n" ++
    "      _ = File.remove &pData1\n" ++
    "      _ = File.remove &pData2\n" ++
    "      _ = appendTagUnit &pData1 &\"first\"\n" ++
    "      _ = appendTagUnit &pData2 &\"second\"\n" ++
    "      r1 = runDeferLifo &pOk False\n" ++
    "      r2 = runDeferLifo &pErr True\n" ++
    "      r3 = runFieldReadAndClosureDefer &pFc &pData1\n" ++
    "      r4 = runTryRebind &pData1 &pData2\n" ++
    "      r5 = runTryRebind &pData1 &pMissing\n" ++
    "      sOk = readFileText &pOk\n" ++
    "      sErr = readFileText &pErr\n" ++
    "      sFc = readFileText &pFc\n" ++
    "      _ = File.remove &pOk\n" ++
    "      _ = File.remove &pErr\n" ++
    "      _ = File.remove &pFc\n" ++
    "      _ = File.remove &pData1\n" ++
    "      _ = File.remove &pData2\n" ++
    "      r1Ok = case r1\n" ++
    "        | Ok () -> True\n" ++
    "        | Err _ -> False\n" ++
    "      r2Ok = case r2\n" ++
    "        | Err (OsError 99) -> True\n" ++
    "        | _ -> False\n" ++
    "      r3Ok = case r3\n" ++
    "        | Ok 7 -> True\n" ++
    "        | _ -> False\n" ++
    "      ok1 = r1Ok && (sOk == \"enter,mid,ok_end,defer2,defer1,\")\n" ++
    "      ok2 = r2Ok && (sErr == \"enter,mid,errdefer2,defer2,errdefer1,defer1,\")\n" ++
    "      ok3 = r3Ok && (sFc == \"cmid,cdefer,closed:7\")\n" ++
    "      ok4 = case r4\n" ++
    "        | Ok s -> s == \"second\"\n" ++
    "        | Err _ -> False\n" ++
    "      ok5 = case r5\n" ++
    "        | Err NotFound -> True\n" ++
    "        | _ -> False\n" ++
    "  in case ok1 && ok2 && ok3 && ok4 && ok5\n" ++
    "    | True -> Console.print c &\"defer_reg_ok\"\n" ++
    "    | False -> Console.print c &(String.append sOk (String.append \"|\" (String.append sErr (String.append \"|\" sFc))))\n"
  runNativeCase tc "stage9_defer_errdefer_copy_borrow_field_closure_and_try_rebind"
    [("DeferDisarmReg.xy", deferRegSrc)] []
    "defer_reg_ok\n"

  -- 2. Regression test for HOL hypothesis unfolding (`deriveContextThms`), exponential `ite`-pruning
  --    in `refuteFormulaList`, and `HolExport` Bool-case path-guard deduplication.
  let xylemBin : System.FilePath := ".lake/build/bin/xylem"
  let holRegDir : System.FilePath := "out/stage9_hol_ite_reg"
  IO.FS.createDirAll (holRegDir / "src" / "Core")
  IO.FS.writeFile (holRegDir / "xylem.toml")
    "[package]\nname = \"stage9_hol_ite_reg\"\nentry = \"src/Core/Ledger.xy\"\n\n[verify]\nno_traps_in_core = true\n"
  IO.FS.writeFile (holRegDir / "src" / "Core" / "Ledger.xy")
    ("core module Core.Ledger exposing (Account(..), Tx(..), isValidAccount, applyTx)\n\n" ++
     "record Account =\n" ++
     "  { balance : Int\n" ++
     "  , limit : Int\n" ++
     "  , txCount : Int\n" ++
     "  }\n\n" ++
     "data Tx\n" ++
     "  = Deposit Int\n" ++
     "  | Withdraw Int\n" ++
     "  | ApplyFee Int Int\n\n" ++
     "isValidAccount : &Account -> Bool\n" ++
     "isValidAccount a =\n" ++
     "  a.balance >= 0 && a.balance <= a.limit && a.limit <= 1000000 && a.txCount >= 0 && a.txCount <= 1000000\n\n" ++
     "applyTx : Account -> &Tx -> Account\n" ++
     "applyTx a tx =\n" ++
     "  let nextCount = case a.txCount < 1000000\n" ++
     "        | True -> a.txCount + 1\n" ++
     "        | False -> 1000000\n" ++
     "  in case tx\n" ++
     "    | Deposit amt ->\n" ++
     "      let clampedAmt = case\n" ++
     "            | amt < 0 -> 0\n" ++
     "            | amt > 1000000 -> 1000000\n" ++
     "            | otherwise -> amt\n" ++
     "          nextBal = case a.balance + clampedAmt > a.limit\n" ++
     "            | True -> a.limit\n" ++
     "            | False -> a.balance + clampedAmt\n" ++
     "      in Account { balance = nextBal, limit = a.limit, txCount = nextCount }\n" ++
     "    | Withdraw amt ->\n" ++
     "      let clampedAmt = case\n" ++
     "            | amt < 0 -> 0\n" ++
     "            | amt > 1000000 -> 1000000\n" ++
     "            | otherwise -> amt\n" ++
     "          nextBal = case a.balance - clampedAmt < 0\n" ++
     "            | True -> 0\n" ++
     "            | False -> a.balance - clampedAmt\n" ++
     "      in Account { balance = nextBal, limit = a.limit, txCount = nextCount }\n" ++
     "    | ApplyFee base pct ->\n" ++
     "      let cBase = case\n" ++
     "            | base < 0 -> 0\n" ++
     "            | base > 10000 -> 10000\n" ++
     "            | otherwise -> base\n" ++
     "          cPct = case\n" ++
     "            | pct < 0 -> 0\n" ++
     "            | pct > 100 -> 100\n" ++
     "            | otherwise -> pct\n" ++
     "          rawFee = (cBase * cPct) / 100\n" ++
     "          fee = case\n" ++
     "            | rawFee < 0 -> 0\n" ++
     "            | rawFee > 10000 -> 10000\n" ++
     "            | otherwise -> rawFee\n" ++
     "          nextBal = case a.balance - fee < 0\n" ++
     "            | True -> 0\n" ++
     "            | False -> a.balance - fee\n" ++
     "      in Account { balance = nextBal, limit = a.limit, txCount = nextCount }\n")
  IO.FS.writeFile (holRegDir / "src" / "Core" / "Ledger.hol")
    ("proof Core.Ledger\n\n" ++
     "requires applyTx (a : Account) (tx : Tx) : isValidAccount a = True\n\n" ++
     "discharge_all by grind [isValidAccount]\n\n" ++
     "theorem applyTx_preserves_valid : forall (a : Account). forall (tx : Tx). isValidAccount a = True -> isValidAccount (applyTx a tx) = True\n" ++
     "proof\n" ++
     "  induction a\n" ++
     "    case Account (bal : Int) (lim : Int) (cnt : Int) =>\n" ++
     "      induction tx\n" ++
     "        case Deposit (amt : Int) =>\n" ++
     "          assume h : isValidAccount (Account bal lim cnt) = True\n" ++
     "          by grind [applyTx, isValidAccount]\n" ++
     "        case Withdraw (amt : Int) =>\n" ++
     "          assume h : isValidAccount (Account bal lim cnt) = True\n" ++
     "          by grind [applyTx, isValidAccount]\n" ++
     "        case ApplyFee (base : Int) (pct : Int) =>\n" ++
     "          assume h : isValidAccount (Account bal lim cnt) = True\n" ++
     "          by grind [applyTx, isValidAccount]\n" ++
     "qed\n")
  -- Check Bool-case guard deduplication in exported VCs
  let holExp <- IO.Process.output { cmd := xylemBin.toString, args := #["export-hol", (holRegDir / "src" / "Core" / "Ledger.xy").toString] }
  if holExp.exitCode != 0 then
    throw <| IO.userError s!"FAIL [stage9_hol_ite_reg_export]: exit={holExp.exitCode}\nstderr: {holExp.stderr}"
  -- `applyTx_int_overflow_3` must NOT duplicate the `False`-arm negation guard
  match (holExp.stdout.splitOn "obligation applyTx_int_overflow_3").drop 1 with
  | blk :: _ =>
    let vcLine := (blk.splitOn "obligation ").headD blk
    if (vcLine.splitOn "(~ ((match a with Account _rf0 _rf1 _rf2 => _rf1) <").length > 2 then
      throw <| IO.userError s!"FAIL [stage9_hol_ite_reg_dedup]: duplicate Bool-case guard in applyTx_int_overflow_3:\n{vcLine}"
  | [] => throw <| IO.userError "FAIL [stage9_hol_ite_reg_export]: missing applyTx_int_overflow_3"
  -- Verify end-to-end with strict latency assertion (< 5s; pre-fix took > 30m)
  let t0 <- IO.monoMsNow
  let holVer <- IO.Process.output { cmd := xylemBin.toString, args := #["verify", (holRegDir / "src" / "Core" / "Ledger.xy").toString] }
  let dtMs := (<- IO.monoMsNow) - t0
  if holVer.exitCode != 0 then
    throw <| IO.userError s!"FAIL [stage9_hol_ite_reg_verify]: exit={holVer.exitCode}\nstdout: {holVer.stdout}\nstderr: {holVer.stderr}"
  if dtMs > 5000 then
    throw <| IO.userError s!"FAIL [stage9_hol_ite_reg_perf]: verification took {dtMs}ms (expected < 5000ms)"

private def testStage9Batch1GapsSuite (tc : Toolchain) : IO Unit := do
  let xylemBin : System.FilePath := ".lake/build/bin/xylem"
  let b1Dir : System.FilePath := "out/stage9_batch1_gaps"
  IO.FS.createDirAll (b1Dir / "src")
  IO.FS.writeFile (b1Dir / "xylem.toml")
    "[package]\nname = \"stage9_batch1_gaps\"\nentry = \"src/Main.xy\"\n"
  -- 1. Pure Core IR Eval + Native LLVM differential check for G1/G2/G3/G4/G6/G9
  IO.FS.writeFile (b1Dir / "src" / "PureChecks.xy")
    ("core module PureChecks exposing (main)\n" ++
     "import Std.Bytes\n" ++
     "import Std.Result\n" ++
     "import Std.Maybe\n\n" ++
     "main : Int\n" ++
     "main =\n" ++
     "  -- G1: String/StrSlice asBytes & toBytes (UTF-8 multi-byte)\n" ++
     "  let s = \"Hi😀\"\n" ++
     "      sSl = String.asBytes &s\n" ++
     "      sArr = String.toBytes &s\n" ++
     "      sub = String.slice &s 2 6\n" ++
     "      subSl = StrSlice.asBytes sub\n" ++
     "      subArr = StrSlice.toBytes sub\n" ++
     "      okG1 = (Slice.len sSl == 6) && (Array.length &sArr == 6)\n" ++
     "          && (copy (Slice.get sSl 0) == 72u8) && (copy (Array.get &sArr 2) == 240u8)\n" ++
     "          && (Slice.len subSl == 4) && (Array.length &subArr == 4)\n" ++
     "          && (copy (Array.get &subArr 3) == 128u8)\n" ++
     "          && Bytes.sliceEq subSl (Array.asSlice &subArr)\n" ++
     "      -- G3 + G4: wrapping casts, Int32 <-> UInt32, Float/Float32 bitcasts & Std.Bytes\n" ++
     "      bWrap = Byte.wrappingFromInt (-1)\n" ++
     "      i32Wrap = Int32.wrappingFromInt 4294967295\n" ++
     "      u32Wrap = UInt32.wrappingFromInt (-1)\n" ++
     "      uFromI = UInt32.fromInt32 (-1i32)\n" ++
     "      iFromU = Int32.fromUInt32 4294967295u32\n" ++
     "      okCasts = (bWrap == 255u8) && (i32Wrap == -1i32) && (u32Wrap == 4294967295u32)\n" ++
     "             && (uFromI == 4294967295u32) && (iFromU == -1i32)\n" ++
     "      fBits = Float.toBits (-3.25)\n" ++
     "      fBack = Float.fromBits fBits\n" ++
     "      fNan = Float.fromBits 9221120237041090560u64\n" ++
     "      fInf = Float.fromBits 9218868437227405312u64\n" ++
     "      f32Bits = Float32.toBits 1.5f32\n" ++
     "      f32Back = Float32.fromBits f32Bits\n" ++
     "      f32Nan = Float32.fromBits 2143289344u32\n" ++
     "      f32Inf = Float32.fromBits 2139095040u32\n" ++
     "      okBits = (fBack == Just (-3.25)) && Maybe.isNothing &fNan && Maybe.isNothing &fInf\n" ++
     "            && (f32Back == Just 1.5f32) && Maybe.isNothing &f32Nan && Maybe.isNothing &f32Inf\n" ++
     "      buf = Bytes.pushU16LE [] 0x1234\n" ++
     "      buf = Bytes.pushU16BE buf 0x1234\n" ++
     "      buf = Bytes.pushU32LE buf 0x89ABCDEFu32\n" ++
     "      buf = Bytes.pushU32BE buf 0x89ABCDEFu32\n" ++
     "      buf = Bytes.pushI32LE buf (-123456i32)\n" ++
     "      buf = Bytes.pushI32BE buf (-123456i32)\n" ++
     "      buf = Bytes.pushU64LE buf 0x0123456789ABCDEFu64\n" ++
     "      buf = Bytes.pushU64BE buf 0x0123456789ABCDEFu64\n" ++
     "      buf = Bytes.pushI64LE buf (-9876543210123)\n" ++
     "      buf = Bytes.pushI64BE buf (-9876543210123)\n" ++
     "      buf = Bytes.pushF32LE buf (-2.5f32)\n" ++
     "      buf = Bytes.pushF32BE buf (-2.5f32)\n" ++
     "      buf = Bytes.pushF64LE buf 123.75\n" ++
     "      buf = Bytes.pushF64BE buf 123.75\n" ++
     "      bsl = Array.asSlice &buf\n" ++
     "      okBytes = (Bytes.readU16LE bsl 0 == Just 0x1234)\n" ++
     "             && (Bytes.readU16BE bsl 2 == Just 0x1234)\n" ++
     "             && (Bytes.readU32LE bsl 4 == Just 0x89ABCDEFu32)\n" ++
     "             && (Bytes.readU32BE bsl 8 == Just 0x89ABCDEFu32)\n" ++
     "             && (Bytes.readI32LE bsl 12 == Just (-123456i32))\n" ++
     "             && (Bytes.readI32BE bsl 16 == Just (-123456i32))\n" ++
     "             && (Bytes.readU64LE bsl 20 == Just 0x0123456789ABCDEFu64)\n" ++
     "             && (Bytes.readU64BE bsl 28 == Just 0x0123456789ABCDEFu64)\n" ++
     "             && (Bytes.readI64LE bsl 36 == Just (-9876543210123))\n" ++
     "             && (Bytes.readI64BE bsl 44 == Just (-9876543210123))\n" ++
     "             && (Bytes.readF32LE bsl 52 == Just (-2.5f32))\n" ++
     "             && (Bytes.readF32BE bsl 56 == Just (-2.5f32))\n" ++
     "             && (Bytes.readF64LE bsl 60 == Just 123.75)\n" ++
     "             && (Bytes.readF64BE bsl 68 == Just 123.75)\n" ++
     "             && Maybe.isNothing &(Bytes.readU64LE bsl 70)\n" ++
     "             && Maybe.isNothing &(Bytes.readU32LE bsl (-1))\n" ++
     "      hexStr = Bytes.toHex (Array.slice &buf 0 4)\n" ++
     "      hexParsed = Bytes.fromHex (String.asSlice &\"34121234\")\n" ++
     "      hexBad1 = Bytes.fromHex (String.asSlice &\"abc\")\n" ++
     "      hexBad2 = Bytes.fromHex (String.asSlice &\"zz\")\n" ++
     "      okHex = (hexStr == \"34121234\") && (hexParsed == Just [0x34u8, 0x12u8, 0x12u8, 0x34u8])\n" ++
     "           && Maybe.isNothing &hexBad1 && Maybe.isNothing &hexBad2\n" ++
     "           && Bytes.startsWith bsl (Array.slice &buf 0 4)\n" ++
     "           && (Bytes.indexOf bsl (Array.slice &buf 8 12) == Just 8)\n" ++
     "      -- G6: Array.extend & Array.appendSlice on Copy (`Byte`) and affine (`String`)\n" ++
     "      b1 = [1u8, 2u8]\n" ++
     "      b2 = [3u8, 4u8, 5u8]\n" ++
     "      bExt = Array.extend b1 &b2\n" ++
     "      bSlApp = Array.appendSlice bExt (Array.slice &b2 1 3)\n" ++
     "      strs1 = [\"alpha\", \"beta\"]\n" ++
     "      strs2 = [\"gamma\", \"delta\"]\n" ++
     "      strsExt = Array.extend strs1 &strs2\n" ++
     "      strsSl = Array.appendSlice strsExt (Array.slice &strs2 0 1)\n" ++
     "      okG6 = (bSlApp == [1u8, 2u8, 3u8, 4u8, 5u8, 4u8, 5u8])\n" ++
     "          && (strsSl == [\"alpha\", \"beta\", \"gamma\", \"delta\", \"gamma\"])\n" ++
     "          && (Array.length &strs2 == 2)\n" ++
     "      -- G2: Std.Result & Std.Maybe combinators\n" ++
     "      rOk = case True\n" ++
     "        | True -> Ok 10\n" ++
     "        | False -> Err \"x\"\n" ++
     "      rMapped = rOk |> Result.map (\\x -> x + 2) |> Result.andThen (\\x -> Ok (x * 3))\n" ++
     "      rErr = case True\n" ++
     "        | True -> Err 7\n" ++
     "        | False -> Ok 0\n" ++
     "      rErr2 = Result.mapErr rErr (\\e -> e + 1)\n" ++
     "      m1 = Maybe.filter (Just 9) (\\x -> copy x > 5)\n" ++
     "      m2 = Just 2 |> Maybe.filter (\\x -> copy x > 5)\n" ++
     "      noInt = case True\n" ++
     "        | True -> Nothing\n" ++
     "        | False -> Just 0\n" ++
     "      okG2 = (Result.unwrapOr rMapped 0 == 36)\n" ++
     "          && (Result.errToMaybe rErr2 == Just 8)\n" ++
     "          && (Maybe.unwrapOr m1 0 == 9) && Maybe.isNothing &m2\n" ++
     "          && (Maybe.okOr (Just 42) \"nope\" == Ok 42)\n" ++
     "          && (Maybe.okOr noInt \"nope\" == Err \"nope\")\n" ++
     "      -- G9: String.fromBool\n" ++
     "      tFlag = True\n" ++
     "      fFlag = False\n" ++
     "      okG9 = (String.fromBool True == \"True\") && (String.fromBool False == \"False\")\n" ++
     "          && (String.fromBool tFlag == \"True\") && (String.fromBool fFlag == \"False\")\n" ++
     "  in case okG1 && okCasts && okBits && okBytes && okHex && okG6 && okG2 && okG9\n" ++
     "    | True -> 1\n" ++
     "    | False -> 0\n")
  let evalOut <- IO.Process.output { cmd := xylemBin.toString, args := #["eval", (b1Dir / "src" / "PureChecks.xy").toString] }
  if evalOut.exitCode != 0 || evalOut.stdout.trimAscii.toString != "1" then
    throw <| IO.userError s!"FAIL [stage9_batch1_pure_eval]: exit={evalOut.exitCode} stdout=`{evalOut.stdout}` stderr=`{evalOut.stderr}`"
  let pureBin := b1Dir / "pure_o2"
  let pureLl := b1Dir / "pure.ll"
  let pureAsan := b1Dir / "pure_asan"
  let pureBld <- IO.Process.output { cmd := xylemBin.toString, args := #["build", (b1Dir / "src" / "PureChecks.xy").toString, "-o", pureBin.toString] }
  if pureBld.exitCode != 0 then
    throw <| IO.userError s!"FAIL [stage9_batch1_pure_build]: exit={pureBld.exitCode}\nstderr: {pureBld.stderr}"
  let pureRun <- IO.Process.output { cmd := pureBin.toString, args := #[], env := #[("XYLEM_CHECK_LEAKS", some "1")] }
  if pureRun.exitCode != 0 || pureRun.stdout.trimAscii.toString != "1" then
    throw <| IO.userError s!"FAIL [stage9_batch1_pure_run]: exit={pureRun.exitCode} stdout=`{pureRun.stdout}` stderr=`{pureRun.stderr}`"
  let pureEmit <- IO.Process.output { cmd := xylemBin.toString, args := #["emit-ll", (b1Dir / "src" / "PureChecks.xy").toString, "-o", pureLl.toString] }
  if pureEmit.exitCode != 0 then
    throw <| IO.userError s!"FAIL [stage9_batch1_pure_emit]: {pureEmit.stderr}"
  match <- compileLlvmIr tc pureLl [("runtime/xylem_rt.c" : System.FilePath)] pureAsan #["-O1", "-g", "-fsanitize=address,undefined", "-fno-omit-frame-pointer"] with
  | .error err => throw <| IO.userError s!"FAIL [stage9_batch1_pure_asan_build]: {err}"
  | .ok () => pure ()
  let pureAsanRun <- IO.Process.output { cmd := pureAsan.toString, args := #[], env := #[("XYLEM_CHECK_LEAKS", some "1"), ("ASAN_OPTIONS", some "detect_leaks=0")] }
  if pureAsanRun.exitCode != 0 || pureAsanRun.stdout.trimAscii.toString != "1" then
    throw <| IO.userError s!"FAIL [stage9_batch1_pure_asan_run]: exit={pureAsanRun.exitCode} stdout=`{pureAsanRun.stdout}` stderr=`{pureAsanRun.stderr}`"

  -- 2. Shell test for G7 (`File.readText`/`writeText`/`readFileBytes`/`writeFileBytes`) + G2 linear `Result.mapErr` on `File`
  IO.FS.writeFile (b1Dir / "src" / "Main.xy")
    ("shell module Main exposing (main)\n" ++
     "import Std.Result\n" ++
     "import Std.Maybe\n\n" ++
     "data AppErr = AppIo IoError | AppMissing\n\n" ++
     "openLinearViaMapErr : &String -> Result AppErr String\n" ++
     "openLinearViaMapErr p =\n" ++
     "  let f = try Result.mapErr (File.openRead p) (\\e -> AppIo e)\n" ++
     "      f = try Maybe.okOr (Just f) AppMissing\n" ++
     "      defer File.close f\n" ++
     "      r = File.readAll !f\n" ++
     "      txt = try Result.mapErr r (\\e -> AppIo e)\n" ++
     "  in Ok txt\n\n" ++
     "runShellChecks : Unit -> Result IoError Bool\n" ++
     "runShellChecks () =\n" ++
     "  let pTxt = \"out/stage9_b1_text.txt\"\n" ++
     "      pBin = \"out/stage9_b1_bytes.bin\"\n" ++
     "      pMiss = \"out/stage9_b1_no_such_file.bin\"\n" ++
     "      _ = File.remove &pTxt\n" ++
     "      _ = File.remove &pBin\n" ++
     "      msg = \"hello 😀 world\"\n" ++
     "      () = try File.writeText &pTxt &msg\n" ++
     "      gotTxt = try File.readText &pTxt\n" ++
     "      rawBytes = [0u8, 255u8, 254u8, 65u8, 0u8]\n" ++
     "      () = try File.writeFileBytes &pBin &rawBytes\n" ++
     "      gotBytes = try File.readFileBytes &pBin\n" ++
     "      okBadUtf8 = case File.readText &pBin\n" ++
     "        | Err (InvalidUtf8 off) -> off == 1\n" ++
     "        | _ -> False\n" ++
     "      okNotFound = case File.readText &pMiss\n" ++
     "        | Err NotFound -> True\n" ++
     "        | _ -> False\n" ++
     "      okNotFoundB = case File.readFileBytes &pMiss\n" ++
     "        | Err NotFound -> True\n" ++
     "        | _ -> False\n" ++
     "      okLinMap = case openLinearViaMapErr &pTxt\n" ++
     "        | Ok s -> s == msg\n" ++
     "        | Err _ -> False\n" ++
     "      _ = File.remove &pTxt\n" ++
     "      _ = File.remove &pBin\n" ++
     "  in Ok ((gotTxt == msg) && (gotBytes == rawBytes) && okBadUtf8 && okNotFound && okNotFoundB && okLinMap)\n\n" ++
     "main : Console -> Console\n" ++
     "main c =\n" ++
     "  case runShellChecks ()\n" ++
     "    | Ok True -> Console.print c &\"batch1_shell_ok\"\n" ++
     "    | _ -> Console.print c &\"batch1_shell_bad\"\n")
  let shBin := b1Dir / "shell_o2"
  let shLl := b1Dir / "shell.ll"
  let shAsan := b1Dir / "shell_asan"
  let shBld <- IO.Process.output { cmd := xylemBin.toString, args := #["build", (b1Dir / "src" / "Main.xy").toString, "-o", shBin.toString] }
  if shBld.exitCode != 0 then
    throw <| IO.userError s!"FAIL [stage9_batch1_shell_build]: exit={shBld.exitCode}\nstderr: {shBld.stderr}"
  let shRun <- IO.Process.output { cmd := shBin.toString, args := #[], env := #[("XYLEM_CHECK_LEAKS", some "1")] }
  if shRun.exitCode != 0 || shRun.stdout != "batch1_shell_ok\n" then
    throw <| IO.userError s!"FAIL [stage9_batch1_shell_run]: exit={shRun.exitCode} stdout=`{shRun.stdout}` stderr=`{shRun.stderr}`"
  let shEmit <- IO.Process.output { cmd := xylemBin.toString, args := #["emit-ll", (b1Dir / "src" / "Main.xy").toString, "-o", shLl.toString] }
  if shEmit.exitCode != 0 then
    throw <| IO.userError s!"FAIL [stage9_batch1_shell_emit]: {shEmit.stderr}"
  match <- compileLlvmIr tc shLl [("runtime/xylem_rt.c" : System.FilePath)] shAsan #["-O1", "-g", "-fsanitize=address,undefined", "-fno-omit-frame-pointer"] with
  | .error err => throw <| IO.userError s!"FAIL [stage9_batch1_shell_asan_build]: {err}"
  | .ok () => pure ()
  let shAsanRun <- IO.Process.output { cmd := shAsan.toString, args := #[], env := #[("XYLEM_CHECK_LEAKS", some "1"), ("ASAN_OPTIONS", some "detect_leaks=0")] }
  if shAsanRun.exitCode != 0 || shAsanRun.stdout != "batch1_shell_ok\n" then
    throw <| IO.userError s!"FAIL [stage9_batch1_shell_asan_run]: exit={shAsanRun.exitCode} stdout=`{shAsanRun.stdout}` stderr=`{shAsanRun.stderr}`"

private def testStage9Batch2HolGapsSuite : IO Unit := do
  let xylemBin : System.FilePath := ".lake/build/bin/xylem"
  let b2Dir : System.FilePath := "out/stage9_batch2_hol"
  IO.FS.createDirAll (b2Dir / "src" / "Core")
  IO.FS.writeFile (b2Dir / "xylem.toml")
    "[package]\nname = \"stage9_batch2_hol\"\nentry = \"src/Core/Ledger.xy\"\n\n[verify]\nno_traps_in_core = true\n"
  -- 1. Positive G5 (ediv/emod bounds) + G10 (.hol dot-projection) suite
  IO.FS.writeFile (b2Dir / "src" / "Core" / "Ledger.xy")
    ("core module Core.Ledger exposing (Hero(..), World(..), Account(..), Tx, defaultWorld, applyFeeOnly, avgPerTx, ringGet, boostHero, divTight, main)\n\n" ++
     "record Hero = { hp : Int, shield : Int }\n" ++
     "record World = { hero : Hero, score : Int }\n" ++
     "record Account = { balance : Int, limit : Int, txCount : Int }\n" ++
     "data Tx = Deposit Int | Withdraw Int\n\n" ++
     "defaultWorld : World\n" ++
     "defaultWorld = World { hero = Hero { hp = 50, shield = 10 }, score = 0 }\n\n" ++
     "applyFeeOnly : Account -> Int -> Int -> Account\n" ++
     "applyFeeOnly a base pct =\n" ++
     "  let cBase = case\n" ++
     "        | base < 0 -> 0\n" ++
     "        | base > 10000 -> 10000\n" ++
     "        | otherwise -> base\n" ++
     "      cPct = case\n" ++
     "        | pct < 0 -> 0\n" ++
     "        | pct > 100 -> 100\n" ++
     "        | otherwise -> pct\n" ++
     "      fee = (cBase * cPct) / 100\n" ++
     "      nextBal = case a.balance - fee < 0\n" ++
     "        | True -> 0\n" ++
     "        | False -> a.balance - fee\n" ++
     "  in Account { balance = nextBal, limit = a.limit, txCount = a.txCount + 1 }\n\n" ++
     "avgPerTx : Account -> Int\n" ++
     "avgPerTx a = a.balance / a.txCount\n\n" ++
     "ringGet : &Array Int -> Int -> Int\n" ++
     "ringGet xs h = copy (Array.get xs (h % Array.length xs))\n\n" ++
     "boostHero : World -> World\n" ++
     "boostHero w =\n" ++
     "  case w.hero.hp < 100\n" ++
     "    | True -> World { hero = Hero { hp = w.hero.hp + 1, shield = w.hero.shield }, score = w.score }\n" ++
     "    | False -> w\n\n" ++
     "divTight : Int -> Int -> Int\n" ++
     "divTight a b = a / b\n\n" ++
     "main : Bool\n" ++
     "main =\n" ++
     "  let a = Account { balance = 500, limit = 1000, txCount = 4 }\n" ++
     "      a2 = applyFeeOnly (copy a) 2000 10\n" ++
     "      xs = Array.push (Array.push (Array.push [] 10) 20) 30\n" ++
     "      w2 = boostHero defaultWorld\n" ++
     "  in (a2.balance == 300) && (avgPerTx a == 125) && (ringGet &xs (-1) == 30) && (w2.hero.hp == 51)\n")
  IO.FS.writeFile (b2Dir / "src" / "Core" / "Ledger.hol")
    ("proof Core.Ledger\n\n" ++
     "requires applyFeeOnly (a : Account) (base : Int) (pct : Int) : a.balance >= 0 /\\ a.balance <= 1000000 /\\ a.limit >= 0 /\\ a.limit <= 1000000 /\\ a.txCount >= 0 /\\ a.txCount <= 1000000\n" ++
     "requires avgPerTx (a : Account) : a.txCount > 0 /\\ a.balance >= 0 /\\ a.balance <= 1000000\n" ++
     "requires ringGet (xs : Array Int) (h : Int) : Array.length xs > 0\n" ++
     "requires boostHero (w : World) : w.hero.hp >= 0 /\\ w.hero.hp <= 1000\n" ++
     "requires divTight (a : Int) (b : Int) : a >= 0 /\\ a <= 100 /\\ b >= 2\n\n" ++
     "discharge_all by grind [defaultWorld]\n\n" ++
     "theorem applyFee_nonneg : forall (a : Account). forall (base : Int). forall (pct : Int). a.balance >= 0 /\\ a.balance <= 1000000 /\\ a.limit >= 0 /\\ a.limit <= 1000000 /\\ a.txCount >= 0 /\\ a.txCount <= 1000000 -> (applyFeeOnly a base pct).balance >= 0\n" ++
     "proof\n" ++
     "  by grind [applyFeeOnly]\n" ++
     "qed\n\n" ++
     "theorem avgPerTx_bounds : forall (a : Account). a.txCount > 0 /\\ a.balance >= 0 /\\ a.balance <= 1000000 -> avgPerTx a >= 0 /\\ avgPerTx a <= a.balance\n" ++
     "proof\n" ++
     "  by grind [avgPerTx]\n" ++
     "qed\n\n" ++
     "theorem divTight_upper_50 : forall (a : Int). forall (b : Int). a >= 0 /\\ a <= 100 /\\ b >= 2 -> divTight a b <= 50\n" ++
     "proof\n" ++
     "  by grind [divTight]\n" ++
     "qed\n\n" ++
     "theorem boostHero_hp : forall (w : World). w.hero.hp >= 0 /\\ w.hero.hp <= 50 -> (boostHero w).hero.hp = w.hero.hp + 1\n" ++
     "proof\n" ++
     "  by grind [boostHero]\n" ++
     "qed\n\n" ++
     "theorem defaultWorld_hp : defaultWorld.hero.hp = 50\n" ++
     "proof\n" ++
     "  by grind [defaultWorld]\n" ++
     "qed\n")
  let verOk <- IO.Process.output { cmd := xylemBin.toString, args := #["verify", (b2Dir / "src" / "Core" / "Ledger.xy").toString] }
  if verOk.exitCode != 0 then
    throw <| IO.userError s!"FAIL [stage9_batch2_hol_verify]: exit={verOk.exitCode}\nstdout: {verOk.stdout}\nstderr: {verOk.stderr}"
  let evalOk <- IO.Process.output { cmd := xylemBin.toString, args := #["eval", (b2Dir / "src" / "Core" / "Ledger.xy").toString] }
  if evalOk.exitCode != 0 || evalOk.stdout.trimAscii.toString != "True" then
    throw <| IO.userError s!"FAIL [stage9_batch2_hol_eval]: exit={evalOk.exitCode} stdout=`{evalOk.stdout}` stderr=`{evalOk.stderr}`"

  -- 2. Negative soundness & rejection checks for G5 and G10
  let expectVerifyFail (tag : String) (xySrc : String) (holSrc : String) (substr : String) : IO Unit := do
    let d := b2Dir / tag
    IO.FS.createDirAll d
    IO.FS.writeFile (d / "xylem.toml")
      s!"[package]\nname = \"neg_{tag}\"\nentry = \"Test.xy\"\n\n[verify]\nno_traps_in_core = true\n"
    IO.FS.writeFile (d / "Test.xy") xySrc
    IO.FS.writeFile (d / "Test.hol") holSrc
    let out <- IO.Process.output { cmd := xylemBin.toString, args := #["verify", (d / "Test.xy").toString] }
    if out.exitCode == 0 then
      throw <| IO.userError s!"FAIL [stage9_batch2_neg_{tag}]: unexpectedly passed verification!\nstdout: {out.stdout}"
    let combined := out.stdout ++ "\n" ++ out.stderr
    if !substr.isEmpty && (combined.splitOn substr).length < 2 then
      throw <| IO.userError s!"FAIL [stage9_batch2_neg_{tag}]: expected `{substr}` in output, got:\n{combined}"

  -- G5 neg 1: division by potentially-zero b must still fail
  expectVerifyFail "div_zero"
    "core module Test exposing (f)\nf : Int -> Int -> Int\nf a b = a / b\n"
    "proof Test\nrequires f (a : Int) (b : Int) : a >= 0 /\\ b >= 0\ndischarge_all by grind\n"
    ""
  -- G5 neg 2: negative dividend a / b >= 0 is FALSE (a = -5, b = 2 => -3)
  expectVerifyFail "div_neg_dividend"
    "core module Test exposing (f)\nf : Int -> Int -> Int\nf a b = a / b\n"
    ("proof Test\nrequires f (a : Int) (b : Int) : a >= -100 /\\ a <= 100 /\\ b >= 1\ndischarge_all by grind\n" ++
     "theorem bogus : forall (a : Int). forall (b : Int). a >= -100 /\\ a <= 100 /\\ b >= 1 -> f a b >= 0\nproof\n  by grind [f]\nqed\n")
    ""
  -- G5 neg 3: over-tight upper bound a / b <= 49 is FALSE (a = 100, b = 2 => 50)
  expectVerifyFail "div_overtight"
    "core module Test exposing (f)\nf : Int -> Int -> Int\nf a b = a / b\n"
    ("proof Test\nrequires f (a : Int) (b : Int) : a >= 0 /\\ a <= 100 /\\ b >= 2\ndischarge_all by grind\n" ++
     "theorem bogus : forall (a : Int). forall (b : Int). a >= 0 /\\ a <= 100 /\\ b >= 2 -> f a b <= 49\nproof\n  by grind [f]\nqed\n")
    ""
  -- G5 neg 4: ringGet without Array.length xs > 0 must fail
  expectVerifyFail "mod_empty_arr"
    "core module Test exposing (f)\nf : &Array Int -> Int -> Int\nf xs h = copy (Array.get xs (h % Array.length xs))\n"
    "proof Test\ndischarge_all by grind\n"
    ""
  -- G10 neg 1: unknown record field
  expectVerifyFail "dot_unknown_field"
    "core module Test exposing (Acc, f)\nrecord Acc = { balance : Int }\nf : Acc -> Int\nf a = a.balance\n"
    "proof Test\nrequires f (a : Acc) : a.nonexistent >= 0\ndischarge_all by grind\n"
    "has no field"
  -- G10 neg 2: dot-projection on multi-ctor ADT (not a record)
  expectVerifyFail "dot_non_record"
    "core module Test exposing (Tx, f)\ndata Tx = Deposit Int | Withdraw Int\nf : Tx -> Int\nf tx = case tx\n  | Deposit n -> n\n  | Withdraw n -> n\n"
    "proof Test\nrequires f (tx : Tx) : tx.balance >= 0\ndischarge_all by grind\n"
    "not a record"

  -- G10 neg 3: a valid projection still cannot be required of a client
  -- whose only view of the record is an opaque type.
  expectVerifyFail "dot_private_record"
    "core module Test exposing (Acc, f)\nrecord Acc = { balance : Int }\nf : Acc -> Int\nf a = a.balance\n"
    "proof Test\nrequires f (a : Acc) : a.balance >= 0\ndischarge_all by grind\n"
    "public contract for `f`"

private def testStage9Batch3GapsSuite (tc : Toolchain) : IO Unit := do
  let xylemBin : System.FilePath := ".lake/build/bin/xylem"
  let b3Dir : System.FilePath := "out/stage9_batch3_gaps"
  IO.FS.createDirAll (b3Dir / "src")
  IO.FS.writeFile (b3Dir / "xylem.toml")
    "[package]\nname = \"stage9_batch3_gaps\"\nentry = \"src/Main.xy\"\n"

  -- 1. Pure differential suite (Core IR Eval + Native -O2 + ASan+UBSan + XYLEM_CHECK_LEAKS=1):
  --    G8(b) nested !var wrapper, G8(c) expression try & case-arm try, G11(a) CompactSecondaryMap, G11(b) per-element tuple NLL
  IO.FS.writeFile (b3Dir / "src" / "PureChecks.xy")
    ("core module PureChecks exposing (main)\n" ++
     "import Std.CompactSlotMap\nimport Std.CompactSecondaryMap\nimport Std.Maybe\n\n" ++
     "parsePos : Int -> Result String Int\n" ++
     "parsePos n = case n > 0\n" ++
     "  | True -> Ok n\n" ++
     "  | False -> Err \"nonpos\"\n\n" ++
     "exprTryCase : Bool -> Int -> Result String Int\n" ++
     "exprTryCase flag n =\n" ++
     "  case flag\n" ++
     "    | True -> Ok ((try parsePos n) + 1)\n" ++
     "    | False -> Ok 0\n\n" ++
     "exprTryGuards : Bool -> Int -> Result String Int\n" ++
     "exprTryGuards flag n = case\n" ++
     "  | flag -> Ok ((try parsePos n) * 2)\n" ++
     "  | otherwise -> Ok 1\n\n" ++
     "letCaseTryResult : Bool -> Int -> Result String Int\n" ++
     "letCaseTryResult flag n =\n" ++
     "  let x = case flag\n" ++
     "        | True -> try parsePos n\n" ++
     "        | False -> 10\n" ++
     "  in Ok (x + 1)\n\n" ++
     "letCaseTryMaybe : Bool -> Maybe Int -> Maybe Int\n" ++
     "letCaseTryMaybe flag m =\n" ++
     "  let x = case flag\n" ++
     "        | True -> try m\n" ++
     "        | False -> 7\n" ++
     "  in Just (x + 1)\n\n" ++
     "nestedTryExpr : Int -> Result String Int\n" ++
     "nestedTryExpr n =\n" ++
     "  let x = try parsePos ((try parsePos n) + 2)\n" ++
     "  in Ok x\n\n" ++
     "topLevelExprTry : Maybe Int -> Maybe Int\n" ++
     "topLevelExprTry m = Just ((try m) + 5)\n\n" ++
     "tupleNllChecks : Bool -> Int\n" ++
     "tupleNllChecks flag =\n" ++
     "  let s1 = \"hello\"\n" ++
     "      s2 = \"world\"\n" ++
     "      (_, b1) = (&s1, &s2)\n" ++
     "      s1Next = String.append s1 \"!\"\n" ++
     "      n1 = String.length &s1Next + String.length b1\n" ++
     "      u1 = \"abc\"\n" ++
     "      u2 = \"defg\"\n" ++
     "      t = (&u1, &u2)\n" ++
     "      (_, b2) = t\n" ++
     "      u1Next = String.append u1 \"!\"\n" ++
     "      n2 = String.length &u1Next + String.length b2\n" ++
     "      p1 = \"x\"\n" ++
     "      p2 = \"yy\"\n" ++
     "      p3 = \"zzz\"\n" ++
     "      ((_, bx), _) = ((&p1, &p2), &p3)\n" ++
     "      p13 = String.append p1 p3\n" ++
     "      n3 = String.length &p13 + String.length bx\n" ++
     "      q1 = \"12\"\n" ++
     "      q2 = \"345\"\n" ++
     "      (qa, qb) = (&q1, &q2)\n" ++
     "      nq1 = String.length qa\n" ++
     "      q1Next = String.append q1 \"!\"\n" ++
     "      n4 = nq1 + String.length &q1Next + String.length qb\n" ++
     "      r1 = \"aa\"\n" ++
     "      r2 = \"bbb\"\n" ++
     "      r3 = \"cccc\"\n" ++
     "      rt = case flag\n" ++
     "        | True -> (&r1, &r2)\n" ++
     "        | False -> (&r1, &r3)\n" ++
     "      (_, rb) = rt\n" ++
     "      r1Next = String.append r1 \"!\"\n" ++
     "      n5 = String.length &r1Next + String.length rb\n" ++
     "  in n1 + n2 + n3 + n4 + n5\n\n" ++
     "compactSecMapChecks : Unit -> Bool\n" ++
     "compactSecMapChecks () =\n" ++
     "  let sm = CompactSlotMap.new ()\n" ++
     "      id1 = CompactSlotMap.insert !sm 10\n" ++
     "      id2 = CompactSlotMap.insert !sm 20\n" ++
     "      csec = CompactSecondaryMap.new &sm\n" ++
     "      csec = CompactSecondaryMap.set csec id1 \"alpha\"\n" ++
     "      csec = CompactSecondaryMap.set csec id2 \"beta\"\n" ++
     "      csec = CompactSecondaryMap.set csec id1 \"alpha2\"\n" ++
     "      csecClone = copy csec\n" ++
     "      ok1 = (CompactSecondaryMap.len &csec == 2)\n" ++
     "         && (CompactSecondaryMap.get &csec id1 == Just &\"alpha2\")\n" ++
     "         && (CompactSecondaryMap.get &csecClone id2 == Just &\"beta\")\n" ++
     "      -- Nested !var in pure wrapper call (G8b)\n" ++
     "      remVal = Maybe.unwrapOr (CompactSlotMap.remove !sm id1) 0\n" ++
     "      id1New = CompactSlotMap.insert !sm 30\n" ++
     "      -- ABA check: id1 is stale after slot reuse; setting id1New overwrites slot with new gen\n" ++
     "      csec = CompactSecondaryMap.set csec id1New \"gamma\"\n" ++
     "      ok2 = (remVal == 10) && (CompactSlotMap.len &sm == 2)\n" ++
     "         && Maybe.isNothing &(CompactSecondaryMap.get &csec id1)\n" ++
     "         && (CompactSecondaryMap.get &csec id1New == Just &\"gamma\")\n" ++
     "      (csec, popped) = CompactSecondaryMap.remove csec id2\n" ++
     "      ok3 = (popped == Just \"beta\") && (CompactSecondaryMap.len &csec == 1)\n" ++
     "      csec = CompactSecondaryMap.clear csec\n" ++
     "      ok4 = (CompactSecondaryMap.len &csec == 0)\n" ++
     "         && Maybe.isNothing &(CompactSecondaryMap.get &csec id1New)\n" ++
     "  in ok1 && ok2 && ok3 && ok4\n\n" ++
     "main : Int\n" ++
     "main =\n" ++
     "  let lam = \\x -> Ok ((try parsePos x) + 5)\n" ++
     "      okTry = (exprTryCase True 4 == Ok 5) && (exprTryCase True (-1) == Err \"nonpos\")\n" ++
     "           && (exprTryCase False (-1) == Ok 0)\n" ++
     "           && (exprTryGuards True 3 == Ok 6) && (exprTryGuards True 0 == Err \"nonpos\")\n" ++
     "           && (letCaseTryResult True 7 == Ok 8) && (letCaseTryResult True (-2) == Err \"nonpos\")\n" ++
     "           && (letCaseTryResult False (-2) == Ok 11)\n" ++
     "           && (letCaseTryMaybe True (Just 9) == Just 10) && (letCaseTryMaybe True Nothing == Nothing)\n" ++
     "           && (letCaseTryMaybe False Nothing == Just 8)\n" ++
     "           && (nestedTryExpr 3 == Ok 5) && (nestedTryExpr (-1) == Err \"nonpos\")\n" ++
     "           && (topLevelExprTry (Just 4) == Just 9) && (topLevelExprTry Nothing == Nothing)\n" ++
     "           && (lam 2 == Ok 7) && (lam 0 == Err \"nonpos\")\n" ++
     "      -- n1=6+5=11, n2=4+4=8, n3=4+2=6, n4=2+3+3=8, n5=3+3=6 => 39\n" ++
     "      okNll = (tupleNllChecks True == 39)\n" ++
     "      okSec = compactSecMapChecks ()\n" ++
     "  in case okTry && okNll && okSec\n" ++
     "    | True -> 1\n" ++
     "    | False -> 0\n")
  let pEval <- IO.Process.output { cmd := xylemBin.toString, args := #["eval", (b3Dir / "src" / "PureChecks.xy").toString] }
  if pEval.exitCode != 0 || pEval.stdout.trimAscii.toString != "1" then
    throw <| IO.userError s!"FAIL [stage9_batch3_pure_eval]: exit={pEval.exitCode} stdout=`{pEval.stdout}` stderr=`{pEval.stderr}`"
  let pBin := b3Dir / "pure_o2"
  let pLl := b3Dir / "pure.ll"
  let pAsan := b3Dir / "pure_asan"
  let pBld <- IO.Process.output { cmd := xylemBin.toString, args := #["build", (b3Dir / "src" / "PureChecks.xy").toString, "-o", pBin.toString] }
  if pBld.exitCode != 0 then
    throw <| IO.userError s!"FAIL [stage9_batch3_pure_build]: exit={pBld.exitCode}\nstderr: {pBld.stderr}"
  let pRun <- IO.Process.output { cmd := pBin.toString, args := #[], env := #[("XYLEM_CHECK_LEAKS", some "1")] }
  if pRun.exitCode != 0 || pRun.stdout.trimAscii.toString != "1" then
    throw <| IO.userError s!"FAIL [stage9_batch3_pure_run]: exit={pRun.exitCode} stdout=`{pRun.stdout}` stderr=`{pRun.stderr}`"
  let pEmit <- IO.Process.output { cmd := xylemBin.toString, args := #["emit-ll", (b3Dir / "src" / "PureChecks.xy").toString, "-o", pLl.toString] }
  if pEmit.exitCode != 0 then
    throw <| IO.userError s!"FAIL [stage9_batch3_pure_emit]: {pEmit.stderr}"
  match <- compileLlvmIr tc pLl [("runtime/xylem_rt.c" : System.FilePath)] pAsan #["-O1", "-g", "-fsanitize=address,undefined", "-fno-omit-frame-pointer"] with
  | .error err => throw <| IO.userError s!"FAIL [stage9_batch3_pure_asan_build]: {err}"
  | .ok () => pure ()
  let pAsanRun <- IO.Process.output { cmd := pAsan.toString, args := #[], env := #[("XYLEM_CHECK_LEAKS", some "1"), ("ASAN_OPTIONS", some "detect_leaks=0")] }
  if pAsanRun.exitCode != 0 || pAsanRun.stdout.trimAscii.toString != "1" then
    throw <| IO.userError s!"FAIL [stage9_batch3_pure_asan_run]: exit={pAsanRun.exitCode} stdout=`{pAsanRun.stdout}` stderr=`{pAsanRun.stderr}`"

  -- 2. Shell test for G8(b) nested !var + G8(c) expression/case try with active defer & errdefer (zero leaks under ASan+UBSan+XYLEM_CHECK_LEAKS=1)
  IO.FS.writeFile (b3Dir / "src" / "Main.xy")
    ("shell module Main exposing (main)\n" ++
     "import Std.Result\n\n" ++
     "data AppErr = AppIo IoError | AppBad\n\n" ++
     "failApp : Unit -> Result AppErr Unit\n" ++
     "failApp () = Err AppBad\n\n" ++
     "mapIo : Result IoError (linear a) -> Result AppErr (linear a)\n" ++
     "mapIo r = Result.mapErr r (\\e -> AppIo e)\n\n" ++
     "nestedBangLockAndRead : &String -> Result AppErr String\n" ++
     "nestedBangLockAndRead p =\n" ++
     "  let f = try Result.mapErr (File.openRead p) (\\e -> AppIo e)\n" ++
     "      defer File.close f\n" ++
     "      locked = try Result.mapErr (File.tryLock !f) (\\e -> AppIo e)\n" ++
     "      txt = try Result.mapErr (File.readAll !f) (\\e -> AppIo e)\n" ++
     "      _ = try (File.seek !f 0) |> mapIo\n" ++
     "      txt2 = try (File.readAll !f) |> mapIo\n" ++
     "  in case locked && (txt == txt2)\n" ++
     "    | True -> Ok txt\n" ++
     "    | False -> Err AppBad\n\n" ++
     "errdeferAcrossCaseTry : &String -> Bool -> Result AppErr File\n" ++
     "errdeferAcrossCaseTry p failFlag =\n" ++
     "  let f = try Result.mapErr (File.openRead p) (\\e -> AppIo e)\n" ++
     "      errdefer File.close f\n" ++
     "  in case failFlag\n" ++
     "    | True ->\n" ++
     "      let () = try failApp ()\n" ++
     "      in Ok f\n" ++
     "    | False -> Ok f\n\n" ++
     "deferAcrossLetCaseTry : &String -> Bool -> Result AppErr Int\n" ++
     "deferAcrossLetCaseTry p failFlag =\n" ++
     "  let f = try Result.mapErr (File.openRead p) (\\e -> AppIo e)\n" ++
     "      defer File.close f\n" ++
     "      n = case failFlag\n" ++
     "        | True ->\n" ++
     "          let () = try failApp ()\n" ++
     "          in 1\n" ++
     "        | False -> 42\n" ++
     "  in Ok n\n\n" ++
     "runShellB3 : Unit -> Result IoError Bool\n" ++
     "runShellB3 () =\n" ++
     "  let p = \"out/stage9_b3_test.txt\"\n" ++
     "      _ = File.remove &p\n" ++
     "      () = try File.writeText &p &\"batch3_ok\"\n" ++
     "      okNested = case nestedBangLockAndRead &p\n" ++
     "        | Ok s -> s == \"batch3_ok\"\n" ++
     "        | Err _ -> False\n" ++
     "      okErrDefFail = case errdeferAcrossCaseTry &p True\n" ++
     "        | Err AppBad -> True\n" ++
     "        | Ok f ->\n" ++
     "          let _ = File.close f\n" ++
     "          in False\n" ++
     "        | Err _ -> False\n" ++
     "      okErrDefOk = case errdeferAcrossCaseTry &p False\n" ++
     "        | Ok f ->\n" ++
     "          let _ = File.close f\n" ++
     "          in True\n" ++
     "        | Err _ -> False\n" ++
     "      okDefFail = case deferAcrossLetCaseTry &p True\n" ++
     "        | Err AppBad -> True\n" ++
     "        | _ -> False\n" ++
     "      okDefOk = case deferAcrossLetCaseTry &p False\n" ++
     "        | Ok 42 -> True\n" ++
     "        | _ -> False\n" ++
     "      _ = File.remove &p\n" ++
     "  in Ok (okNested && okErrDefFail && okErrDefOk && okDefFail && okDefOk)\n\n" ++
     "main : Console -> Console\n" ++
     "main c =\n" ++
     "  case runShellB3 ()\n" ++
     "    | Ok True -> Console.print c &\"batch3_shell_ok\"\n" ++
     "    | _ -> Console.print c &\"batch3_shell_bad\"\n")
  let shBin := b3Dir / "shell_o2"
  let shLl := b3Dir / "shell.ll"
  let shAsan := b3Dir / "shell_asan"
  let shBld <- IO.Process.output { cmd := xylemBin.toString, args := #["build", (b3Dir / "src" / "Main.xy").toString, "-o", shBin.toString] }
  if shBld.exitCode != 0 then
    throw <| IO.userError s!"FAIL [stage9_batch3_shell_build]: exit={shBld.exitCode}\nstderr: {shBld.stderr}"
  let shRun <- IO.Process.output { cmd := shBin.toString, args := #[], env := #[("XYLEM_CHECK_LEAKS", some "1")] }
  if shRun.exitCode != 0 || shRun.stdout != "batch3_shell_ok\n" then
    throw <| IO.userError s!"FAIL [stage9_batch3_shell_run]: exit={shRun.exitCode} stdout=`{shRun.stdout}` stderr=`{shRun.stderr}`"
  let shEmit <- IO.Process.output { cmd := xylemBin.toString, args := #["emit-ll", (b3Dir / "src" / "Main.xy").toString, "-o", shLl.toString] }
  if shEmit.exitCode != 0 then
    throw <| IO.userError s!"FAIL [stage9_batch3_shell_emit]: {shEmit.stderr}"
  match <- compileLlvmIr tc shLl [("runtime/xylem_rt.c" : System.FilePath)] shAsan #["-O1", "-g", "-fsanitize=address,undefined", "-fno-omit-frame-pointer"] with
  | .error err => throw <| IO.userError s!"FAIL [stage9_batch3_shell_asan_build]: {err}"
  | .ok () => pure ()
  let shAsanRun <- IO.Process.output { cmd := shAsan.toString, args := #[], env := #[("XYLEM_CHECK_LEAKS", some "1"), ("ASAN_OPTIONS", some "detect_leaks=0")] }
  if shAsanRun.exitCode != 0 || shAsanRun.stdout != "batch3_shell_ok\n" then
    throw <| IO.userError s!"FAIL [stage9_batch3_shell_asan_run]: exit={shAsanRun.exitCode} stdout=`{shAsanRun.stdout}` stderr=`{shAsanRun.stderr}`"

  -- 3. CompactSecondaryMap stale-generation set trap check (Core IR Eval + Native)
  IO.FS.writeFile (b3Dir / "src" / "StaleTrap.xy")
    ("core module StaleTrap exposing (main)\n\n" ++
     "import Std.CompactSlotMap\nimport Std.CompactSecondaryMap\n\nmain : Int\n" ++
     "main =\n" ++
     "  let sm = CompactSlotMap.new ()\n" ++
     "      id1 = CompactSlotMap.insert !sm 1\n" ++
     "      csec = CompactSecondaryMap.new &sm\n" ++
     "      _ = CompactSlotMap.remove !sm id1\n" ++
     "      id2 = CompactSlotMap.insert !sm 2\n" ++
     "      csec = CompactSecondaryMap.set csec id2 99\n" ++
     "      csec = CompactSecondaryMap.set csec id1 77\n" ++
     "  in CompactSlotMap.len &sm + CompactSecondaryMap.len &csec\n")
  let tEval <- IO.Process.output { cmd := xylemBin.toString, args := #["eval", (b3Dir / "src" / "StaleTrap.xy").toString] }
  if tEval.exitCode == 0 || !containsSubstr (tEval.stdout ++ tEval.stderr) "invalid" then
    throw <| IO.userError s!"FAIL [stage9_batch3_csec_stale_trap_eval]: expected invalidHandle trap, got exit={tEval.exitCode} stdout=`{tEval.stdout}` stderr=`{tEval.stderr}`"
  let tBin := b3Dir / "stale_trap"
  let tBld <- IO.Process.output { cmd := xylemBin.toString, args := #["build", (b3Dir / "src" / "StaleTrap.xy").toString, "-o", tBin.toString] }
  if tBld.exitCode != 0 then
    throw <| IO.userError s!"FAIL [stage9_batch3_csec_stale_trap_build]: {tBld.stderr}"
  let tRun <- IO.Process.output { cmd := tBin.toString, args := #[] }
  if tRun.exitCode == 0 || !containsSubstr (tRun.stdout ++ tRun.stderr) "invalid handle" then
    throw <| IO.userError s!"FAIL [stage9_batch3_csec_stale_trap_run]: expected trap on stale CompactSlotId set, got exit={tRun.exitCode} stderr=`{tRun.stderr}`"

def testRound2BugFixesSuite : IO Unit := do
  -- 1. Bug 2: `entryParamTypeHypsFor` provides `0 <= Array.length xs <= i64Max` for entry params
  --    so `i < Array.length xs` proves `i + 1 <= i64Max` WITHOUT needing `|| i >= Int.maxValue`,
  --    while NOT leaking onto `case` bindings (so `Array.push` on `Array.length xs == Int.maxValue` stays consistent!).
  let arrLoopXy :=
    "core module ArrLoopOk exposing (sumIdx)\n\n" ++
    "sumIdx : &Array Int -> Int -> Int -> Int -> Int\n" ++
    "sumIdx xs i rem acc decreases rem =\n" ++
    "  case rem <= 0 || i < 0 || i >= Array.length xs\n" ++
    "    | True -> acc\n" ++
    "    | False ->\n" ++
    "      let v = copy (Array.get xs i)\n" ++
    "          nextAcc = case v >= 0 && v <= 1000 && acc >= 0 && acc <= 1000000\n" ++
    "            | True -> acc + v\n" ++
    "            | False -> acc\n" ++
    "      in sumIdx xs (i + 1) (rem - 1) nextAcc\n"
  let arrLoopHol := "proof ArrLoopOk\ndischarge_all by arith\n"
  match verifyModulesWithProof [("ArrLoopOk.xy", arrLoopXy)] "ArrLoopOk.hol" arrLoopHol true with
  | .error e => throw <| IO.userError s!"FAIL [r2_bug2_arr_len_i64max]: {e}"
  | .ok rep =>
    if rep.obligationsTotal == 0 then
      throw <| IO.userError "FAIL [r2_bug2_arr_len_i64max]: expected non-zero trap VCs"

  -- Soundness check: `Array.push` when `Array.length xs == Int.maxValue` MUST NOT prove `False` to discharge `1 / 0`!
  let arrPushSoundXy :=
    "core module ArrPushSound exposing (bad)\n\n" ++
    "bad : Array Int -> Int\n" ++
    "bad xs =\n" ++
    "  case Array.length &xs == Int.maxValue\n" ++
    "    | False -> 0\n" ++
    "    | True ->\n" ++
    "      case Just (Array.push xs 1)\n" ++
    "        | Just ys -> Array.length &ys + (1 / 0)\n" ++
    "        | Nothing -> 0\n"
  let arrPushSoundHol := "proof ArrPushSound\ndischarge_all by grind\n"
  match verifyModulesWithProof [("ArrPushSound.xy", arrPushSoundXy)] "ArrPushSound.hol" arrPushSoundHol true with
  | .ok _ => throw <| IO.userError "FAIL [r2_bug2_push_soundness]: inconsistent Array.push bound discharged 1 / 0!"
  | .error _ => pure ()

  -- 2. Bugs 3 & 4: multi-`forall` `exact` AND qualified cross-module `.hol` type (`Core.R2A.Account`)
  let r2AXy :=
    "core module Core.R2A exposing (Account, mkAcc, splitEvenly)\n\n" ++
    "record Account = { balance : Int }\n\n" ++
    "mkAcc : Int -> Account\nmkAcc b = Account { balance = b }\n\n" ++
    "splitEvenly : &Account -> Int -> Int\n" ++
    "splitEvenly acc parts =\n" ++
    "  let b = case acc.balance < 0\n" ++
    "        | True -> 0\n" ++
    "        | False -> acc.balance\n" ++
    "  in b / parts\n"
  let r2AHol :=
    "proof Core.R2A\n" ++
    "requires splitEvenly (acc : Account) (parts : Int) : parts > 0\n" ++
    "discharge_all by arith\n" ++
    "theorem splitEvenly_nonneg : forall (acc : Account). forall (parts : Int). parts > 0 -> splitEvenly acc parts >= 0\n" ++
    "proof\n" ++
    "  fix acc : Account\n" ++
    "  fix parts : Int\n" ++
    "  assume hp : parts > 0\n" ++
    "  unfold splitEvenly\n" ++
    "  by arith\n" ++
    "qed\n"
  let r2BXy :=
    "core module Core.R2B exposing (share)\n" ++
    "import Core.R2A\n\n" ++
    "share : &R2A.Account -> Int -> Maybe Int\n" ++
    "share acc n =\n" ++
    "  case n > 0\n" ++
    "    | True -> Just (R2A.splitEvenly acc n)\n" ++
    "    | False -> Nothing\n"
  let r2BHol :=
    "proof Core.R2B\n" ++
    "discharge_all by arith\n" ++
    "theorem share_nonneg : forall (acc : Core.R2A.Account). forall (n : Int). n > 0 -> Core.R2A.splitEvenly acc n >= 0\n" ++
    "proof\n" ++
    "  fix acc : Core.R2A.Account\n" ++
    "  fix n : Int\n" ++
    "  by exact Core.R2A.splitEvenly_nonneg\n" ++
    "qed\n"
  match verifyProjectModules
      [("Core/R2A.xy", r2AXy), ("Core/R2B.xy", r2BXy)]
      [("Core/R2A.xy", "Core/R2A.hol", r2AHol), ("Core/R2B.xy", "Core/R2B.hol", r2BHol)]
      true with
  | .error e => throw <| IO.userError s!"FAIL [r2_bug3_bug4_exact_qual_ty]: {e}"
  | .ok reps =>
    if reps.length != 2 then
      throw <| IO.userError s!"FAIL [r2_bug3_bug4_exact_qual_ty]: expected 2 reports, got {reps.length}"

  -- 3. Bug 5: `Totality.lean` `decreases Array.length xs - i` / `String.length s - i` in `format` & `shell`,
  --    rejection when mutated, and accurate `shell` error message for non-linear measure.
  let fmtLenSrc :=
    "format module FmtLenOk exposing (sumArr, countBytes)\n\n" ++
    "sumArr : &Array Int -> Int -> Int -> Int\n" ++
    "sumArr xs i acc decreases Array.length xs - i =\n" ++
    "  case i >= Array.length xs\n" ++
    "    | True -> acc\n" ++
    "    | False -> sumArr xs (i + 1) (acc + copy (Array.get xs i))\n\n" ++
    "countBytes : &String -> Int -> Int -> Int\n" ++
    "countBytes s i acc decreases String.length s - i =\n" ++
    "  case i >= String.length s\n" ++
    "    | True -> acc\n" ++
    "    | False -> countBytes s (i + 1) (acc + 1)\n"
  match compileModulesToCore [("FmtLenOk.xy", fmtLenSrc)] with
  | .error e => throw <| IO.userError s!"FAIL [r2_bug5_len_measure_ok]: {e.message}"
  | .ok _ => pure ()

  let fmtMutSrc :=
    "format module FmtLenMut exposing (badGrow)\n\n" ++
    "badGrow : Array Int -> Int -> Int\n" ++
    "badGrow xs i decreases Array.length &xs - i =\n" ++
    "  case i >= Array.length &xs\n" ++
    "    | True -> i\n" ++
    "    | False -> badGrow (Array.push xs 1) (i + 1)\n"
  match compileModulesToCore [("FmtLenMut.xy", fmtMutSrc)] with
  | .ok _ => throw <| IO.userError "FAIL [r2_bug5_len_mut_reject]: mutating array must be rejected!"
  | .error _ => pure ()

  let shellNonLinSrc :=
    "shell module ShellNonLin exposing (main)\n\n" ++
    "f : Int -> Int\n" ++
    "f n decreases n * n =\n" ++
    "  case n <= 0\n" ++
    "    | True -> 0\n" ++
    "    | False -> f (n - 1)\n\n" ++
    "main : Console -> Console\nmain c = Console.print c &(String.fromInt (f 3))\n"
  match compileModulesToCore [("ShellNonLin.xy", shellNonLinSrc)] with
  | .ok _ => throw <| IO.userError "FAIL [r2_bug5_shell_msg]: expected non-linear measure error"
  | .error e =>
    if !containsSubstr e.message "in `shell` modules" then
      throw <| IO.userError s!"FAIL [r2_bug5_shell_msg]: expected `in \\`shell\\` modules`, got: {e.message}"

  -- 4. Bug 6a: `LowerError` preserves real source filename (not `<lowering>`)
  let badHelperSrc :=
    "core module BadHelper exposing (ambig)\n\n" ++
    "ambig : Int -> Int\n" ++
    "ambig x =\n" ++
    "  let _ = Nothing\n" ++
    "  in x\n"
  let mainHelperSrc :=
    "shell module Main exposing (main)\n" ++
    "import BadHelper\n\n" ++
    "main : Console -> Console\nmain c = Console.print c &(String.fromInt (BadHelper.ambig 1))\n"
  match compileModulesToCore [("src/BadHelper.xy", badHelperSrc), ("src/Main.xy", mainHelperSrc)] with
  | .ok _ => throw <| IO.userError "FAIL [r2_bug6_lower_file]: expected unresolved type var error"
  | .error e =>
    if e.file != "src/BadHelper.xy" then
      throw <| IO.userError s!"FAIL [r2_bug6_lower_file]: expected file `src/BadHelper.xy`, got `{e.file}` ({e.message})"

  -- 5. Bug 6b: `xylem test` output no longer emits raw `--- summary ---` integer lines
  let xylemBin : System.FilePath := ".lake/build/bin/xylem"
  let r2TestDir : System.FilePath := "out/r2_test_fmt"
  IO.FS.createDirAll (r2TestDir / "src")
  IO.FS.writeFile (r2TestDir / "xylem.toml") "[package]\nname = \"r2_test_fmt\"\nentry = \"src/Core.xy\"\n"
  IO.FS.writeFile (r2TestDir / "src" / "Core.xy")
    "core module Core exposing (test_one)\n\ntest_one : Unit -> Bool\ntest_one () = 1 + 1 == 2\n"
  let tOut <- IO.Process.output { cmd := xylemBin.toString, args := #["test", (r2TestDir / "src" / "Core.xy").toString] }
  if tOut.exitCode != 0 || containsSubstr tOut.stdout "--- summary ---" || !containsSubstr tOut.stdout "test result: 1 passed, 0 failed" then
    throw <| IO.userError s!"FAIL [r2_bug6_test_output]: exit={tOut.exitCode} stdout=`{tOut.stdout}` stderr=`{tOut.stderr}`"

def testRound2StdlibSuite (tc : Toolchain) : IO Unit := do
  let xylemBin : System.FilePath := ".lake/build/bin/xylem"
  let dir : System.FilePath := "out/r2_stdlib_test"
  IO.FS.createDirAll (dir / "src")
  IO.FS.writeFile (dir / "xylem.toml") "[package]\nname = \"r2_stdlib\"\nentry = \"src/Main.xy\"\n"
  IO.FS.writeFile (dir / "src" / "Main.xy")
    ("shell module Main exposing (main)\n\n" ++
     "import Std.Process\nimport Std.Dir\nimport Std.Path\n" ++
     "import Std.String\n" ++
     "import Std.Char\n" ++
     "import Std.Math\n" ++
     "import Std.Array\n" ++
     "import Std.HashMap\n" ++
     "import Std.BTreeMap\n" ++
     "import Std.HashSet\n" ++
     "import Std.BTreeSet\n\n" ++
     "runTest : Unit -> Result IoError Bool\n" ++
     "runTest () =\n" ++
     "  let okPath = Path.test_path_ops ()\n" ++
     "      okStr = String.test_string_helpers ()\n" ++
     "      okChar = Char.test_char_ops ()\n" ++
     "      okMath = Int.abs (-42) == 42 && Int.min 3 9 == 3 && Int.max 3 9 == 9\n" ++
     "        && Int.clamp (-5) 0 10 == 0 && Int.clamp 15 0 10 == 10\n" ++
     "        && Math.absF64 (-2.5) == 2.5 && Math.minF64 1.5 2.5 == 1.5 && Math.maxF64 1.5 2.5 == 2.5\n" ++
     "        && Math.clampF64 3.0 0.0 1.0 == 1.0 && Math.lerpF64 10.0 20.0 0.25 == 12.5\n" ++
     "        && Math.smoothstepF64 0.0 1.0 0.5 == 0.5\n" ++
     "      okArr = Array.test_array_ops ()\n" ++
     "      okHm = HashMap.test_hashmap_ops ()\n" ++
     "      okBm = BTreeMap.test_btreemap_ops ()\n" ++
     "      okHs = HashSet.test_hashset_ops ()\n" ++
     "      okBs = BTreeSet.test_btreeset_ops ()\n" ++
     "      -- Heap-String ownership stress on update, intoEntries, union/intersection/difference\n" ++
     "      sm = HashMap.update (HashMap.new ()) \"k1\" (\\_ -> Just \"v1\")\n" ++
     "      sm = HashMap.update sm \"k1\" (\\cur -> case cur\n" ++
     "        | Just old -> Just (String.append old \"_2\")\n" ++
     "        | Nothing -> Just \"bad\")\n" ++
     "      smEnts = HashMap.intoEntries sm\n" ++
     "      bm = BTreeMap.update (BTreeMap.new ()) \"k1\" (\\_ -> Just \"b1\")\n" ++
     "      bm = BTreeMap.update bm \"k1\" (\\cur -> case cur\n" ++
     "        | Just old -> Just (String.append old \"_2\")\n" ++
     "        | Nothing -> Just \"bad\")\n" ++
     "      bmEnts = BTreeMap.intoEntries bm\n" ++
     "      sa = HashSet.fromArray [\"alpha\", \"beta\"]\n" ++
     "      sb = HashSet.fromArray [\"beta\", \"gamma\"]\n" ++
     "      su = HashSet.union sa sb\n" ++
     "      okHeapCols = (smEnts == [(\"k1\", \"v1_2\")]) && (bmEnts == [(\"k1\", \"b1_2\")]) && (HashSet.len &su == 3)\n" ++
     "      root = \"out/r2_stdlib_test/tree\"\n" ++
     "      sub = Path.join &root &\"a/b/c\"\n" ++
     "      () = try Dir.createAll &sub\n" ++
     "      f1 = Path.join &sub &\"leaf.txt\"\n" ++
     "      () = try File.writeText &f1 &\"hello\"\n" ++
     "      () = try Dir.removeAll &root\n" ++
     "      okRemoved = not (File.exists &root) && not (File.exists &f1)\n" ++
     "      -- Refuses deleting \"/\" and returns Err on nonexistent path\n" ++
     "      okRootRefused = case Dir.removeAll &\"/\"\n" ++
     "        | Err _ -> True\n" ++
     "        | Ok () -> False\n" ++
     "      okMissingErr = case Dir.removeAll &root\n" ++
     "        | Err NotFound -> True\n" ++
     "        | _ -> False\n" ++
     "      -- Symlink safety: Dir.removeAll unlinks symlink without touching external target\n" ++
     "      extDir = \"out/r2_stdlib_test/ext_target\"\n" ++
     "      extFile = Path.join &extDir &\"keep.txt\"\n" ++
     "      linkDir = \"out/r2_stdlib_test/link_holder\"\n" ++
     "      () = try Dir.createAll &extDir\n" ++
     "      () = try File.writeText &extFile &\"safe\"\n" ++
     "      () = try Dir.createAll &linkDir\n" ++
     "      linkPath = Path.join &linkDir &\"sym\"\n" ++
     "      (rc, _, _) = try Process.run &\"/bin/ln\" &[\"-s\", \"../ext_target\", copy &linkPath]\n" ++
     "      () = try Dir.removeAll &linkDir\n" ++
     "      okSymSafe = (rc == 0) && not (File.exists &linkDir) && File.exists &extFile\n" ++
     "      () = try Dir.removeAll &extDir\n" ++
     "  in Ok (okPath && okStr && okChar && okMath && okArr && okHm && okBm && okHs && okBs && okHeapCols && okRemoved && okRootRefused && okMissingErr && okSymSafe)\n\n" ++
     "main : Console -> Console\n" ++
     "main c =\n" ++
     "  case runTest ()\n" ++
     "    | Ok True -> Console.print c &\"r2_stdlib_ok\"\n" ++
     "    | _ -> Console.print c &\"r2_stdlib_bad\"\n")
  let binO2 := dir / "r2_std_o2"
  let llPath := dir / "r2_std.ll"
  let binAsan := dir / "r2_std_asan"
  let bld <- IO.Process.output { cmd := xylemBin.toString, args := #["build", (dir / "src" / "Main.xy").toString, "-o", binO2.toString] }
  if bld.exitCode != 0 then
    throw <| IO.userError s!"FAIL [r2_stdlib_build]: {bld.stderr}"
  let rO2 <- IO.Process.output { cmd := binO2.toString, args := #[], env := #[("XYLEM_CHECK_LEAKS", some "1")] }
  if rO2.exitCode != 0 || rO2.stdout != "r2_stdlib_ok\n" then
    throw <| IO.userError s!"FAIL [r2_stdlib_o2]: exit={rO2.exitCode} stdout=`{rO2.stdout}` stderr=`{rO2.stderr}`"
  let em <- IO.Process.output { cmd := xylemBin.toString, args := #["emit-ll", (dir / "src" / "Main.xy").toString, "-o", llPath.toString] }
  if em.exitCode != 0 then
    throw <| IO.userError s!"FAIL [r2_stdlib_emit]: {em.stderr}"
  match <- compileLlvmIr tc llPath [("runtime/xylem_rt.c" : System.FilePath)] binAsan #["-O1", "-g", "-fsanitize=address,undefined", "-fno-omit-frame-pointer"] with
  | .error err => throw <| IO.userError s!"FAIL [r2_stdlib_asan_build]: {err}"
  | .ok () => pure ()
  let rAsan <- IO.Process.output { cmd := binAsan.toString, args := #[], env := #[("XYLEM_CHECK_LEAKS", some "1"), ("ASAN_OPTIONS", some "detect_leaks=0")] }
  if rAsan.exitCode != 0 || rAsan.stdout != "r2_stdlib_ok\n" then
    throw <| IO.userError s!"FAIL [r2_stdlib_asan]: exit={rAsan.exitCode} stdout=`{rAsan.stdout}` stderr=`{rAsan.stderr}`"

/-- Prelude, import-gating, and string-builtin regressions. -/
def testPreludeAndBuiltinsSuite (tc : Toolchain) : IO Unit := do
  -- Nearest-scope constructors win over the prelude, and `IoError.Eof` still names the prelude one.
  runNativeCase tc "prelude_ctor_shadowing"
    [ ("src/Core/Token.xy",
        "core module Core.Token exposing (Token(..), classify)\n\n" ++
        "data Token = Ident Int | Eof | NotFound\n\n" ++
        "classify : Token -> Int\n" ++
        "classify t =\n" ++
        "  case t\n" ++
        "    | Eof -> 0\n" ++
        "    | NotFound -> 1\n" ++
        "    | Ident n -> n\n")
    , ("src/Main.xy",
        "shell module Main exposing (main)\n\n" ++
        "import Core.Token exposing (Token(..), classify)\n\n" ++
        "describe : IoError -> String\n" ++
        "describe e =\n" ++
        "  case e\n" ++
        "    | IoError.Eof -> \"io-eof\"\n" ++
        "    | IoError.OsError n -> String.fromInt n\n" ++
        "    | _ -> \"io-other\"\n\n" ++
        "main : Console -> Console\n" ++
        "main c =\n" ++
        "  let total = classify Eof * 100 + classify NotFound * 10 + classify (Ident 7)\n" ++
        "      c = Console.print c &(String.fromInt total)\n" ++
        "      c = Console.print c &(describe IoError.Eof)\n" ++
        "      c = Console.print c &(describe (IoError.OsError 5))\n" ++
        "  in Console.print c &(describe TimedOut)\n") ]
    [] "17\nio-eof\n5\nio-other\n"
  -- A verified `core` module may reuse a prelude constructor name.
  match verifyModulesWithProof
      [("Token.xy",
        "core module Token exposing (Token(..), classify)\n\n" ++
        "data Token = Ident Int | Eof\n\n" ++
        "classify : Token -> Int\n" ++
        "classify t =\n" ++
        "  case t\n" ++
        "    | Eof -> 0\n" ++
        "    | Ident n -> n\n")]
      "Token.hol" "proof Token\n\ntheorem classify_eof : classify Eof = 0 by simp [classify]\n" with
  | .ok _ => pure ()
  | .error e => throw <| IO.userError s!"FAIL [prelude_ctor_shadowing_verify]: {e}"
  -- `String.append` reuses the uniquely owned left operand, so 400k appends stay far under a second
  -- (the old copy-per-append runtime needed several).
  runNativeCase tc "string_append_amortized"
    [ ("src/Main.xy",
        "shell module Main exposing (main)\n\n" ++
        "import Std.Time\n\nbuild : String -> Int -> String\n" ++
        "build acc rem decreases rem =\n" ++
        "  case rem <= 0\n" ++
        "    | True -> acc\n" ++
        "    | False -> build (String.append acc \"ab\") (rem - 1)\n\n" ++
        "main : Console -> Console\n" ++
        "main c =\n" ++
        "  let t0 = Time.monotonicMs ()\n" ++
        "      s = build \"\" 400000\n" ++
        "      elapsed = Time.monotonicMs () - t0\n" ++
        "      kept = String.append (copy s) \"!\"\n" ++
        "      c = Console.print c &(String.fromInt (String.length &s + String.length &kept))\n" ++
        "  in case elapsed < 2000\n" ++
        "    | True -> Console.print c &\"fast\"\n" ++
        "    | False -> Console.print c &(String.append \"slow ms=\" (String.fromInt elapsed))\n") ]
    [] "1600001\nfast\n"

/-- Import gating, the implicit prelude, and the builtins and library functions added with them. -/
def testImportsAndStdAdditionsSuite (tc : Toolchain) : IO Unit := do
  let rejects (name : String) (src : String) (needle : String) : IO Unit := do
    match compileModulesToCore (<- withStdSources [(s!"{name}.xy", src)]) with
    | .ok _ => throw <| IO.userError s!"FAIL [{name}]: expected a compile error containing `{needle}`"
    | .error e =>
      if !containsSubstr e.message needle then
        throw <| IO.userError s!"FAIL [{name}]: expected error containing `{needle}`, got `{e.message}`"

  -- Gated namespaces and types name the import they need.
  rejects "gate_namespace"
    "core module M exposing (f)\n\nf : Array Int -> Array Int\nf xs = Par.map &xs (\\x -> copy x)\n"
    "`Par.map` needs `import Std.Par`"
  rejects "gate_type"
    "core module M exposing (f)\n\nf : ArenaId Int -> ArenaId Int\nf i = i\n"
    "add `import Std.Arena exposing (ArenaId)`"
  rejects "gate_type_namespace"
    ("core module M exposing (f)\n\nimport Std.Arena\n\n" ++
     "f : Arena.ArenaId Int -> Int\nf i = ArenaId.index i\n")
    "`ArenaId.index` needs `import Std.Arena exposing (ArenaId)`"
  rejects "gate_layer"
    "core module M exposing (f)\n\nimport Std.Time\n\nf : Unit -> Int\nf () = Time.nowMs ()\n"
    "`core` module `M` cannot import `shell` module `Std.Time`"
  rejects "gate_unused"
    "core module M exposing (f)\n\nimport Std.Par\n\nf : Int -> Int\nf x = x\n"
    "unused import `Std.Par`"
  rejects "gate_unknown_member"
    "core module M exposing (f)\n\nimport Std.Par\n\nf : Int -> Int\nf x = Par.nope x\n"
    "module `Std.Par` does not export `nope`"
  rejects "gate_reserved_module_name"
    "core module Std.Par exposing (f)\n\nf : Int -> Int\nf x = x\n"
    "reserved for a compiler-implemented module"
  rejects "prelude_shell_extension_in_core"
    "core module M exposing (f)\n\nf : &String -> Int\nf p =\n  case File.readText p\n    | Ok s -> String.length &s\n    | Err _ -> 0\n"
    "only available in a `shell` module"
  rejects "prelude_unknown_extension_member"
    "core module M exposing (f)\n\nf : Array Int -> Int\nf xs = Array.nope xs\n"
    "module `Std.Array` does not export `nope`"

  -- Qualified, aliased, and exposed uses of gated modules, next to user types that reuse their names.
  runNativeCase tc "gated_imports_and_user_names"
    [ ("src/Core/Names.xy",
        "core module Core.Names exposing (Scope(..), Arena(..), TrapError(..), describe)\n\n" ++
        "data Scope = Global | Local Int\n\n" ++
        "record Arena = { name : String, seats : Int }\n\n" ++
        "data TrapError = Loose | TryOk Int\n\n" ++
        "describe : &Scope -> &Arena -> &TrapError -> Int\n" ++
        "describe s a t =\n" ++
        "  let depth = case s\n" ++
        "        | Global -> 0\n" ++
        "        | Local n -> copy n\n" ++
        "      extra = case t\n" ++
        "        | Loose -> 0\n" ++
        "        | TryOk n -> copy n\n" ++
        "  in depth + a.seats + extra\n")
    , ("src/Main.xy",
        "shell module Main exposing (main)\n\n" ++
        "import Core.Names as Names\n" ++
        "import Std.Channel as Chan exposing (TryRecv(..))\n" ++
        "import Std.SlotMap exposing (SlotId)\n" ++
        "import Std.Time exposing (monotonicMs)\n" ++
        "import Std.Par\n\n" ++
        "poll : Chan.Receiver Int -> (Chan.Receiver Int, Int)\n" ++
        "poll rx =\n" ++
        "  let (rx, got) = Chan.tryRecv rx\n" ++
        "  in case got\n" ++
        "    | TryOk n -> (rx, n)\n" ++
        "    | TryEmpty -> (rx, -1)\n" ++
        "    | TryClosed -> (rx, -2)\n\n" ++
        "sameId : SlotId Int -> SlotId Int -> Bool\n" ++
        "sameId a b = SlotId.compare &a &b == EQ\n\n" ++
        "main : Console -> Console\n" ++
        "main c =\n" ++
        "  let (tx, rx) = Chan.new ()\n" ++
        "      (rx, before) = poll rx\n" ++
        "      (tx, sent) = Chan.send tx 41\n" ++
        "      (rx, after) = poll rx\n" ++
        "      () = Chan.closeSender tx\n" ++
        "      () = Chan.closeReceiver rx\n" ++
        "      (sm, a) = SlotMap.insert (SlotMap.new ()) 1\n" ++
        "      (sm, b) = SlotMap.insert sm 2\n" ++
        "      okIds = sameId a a && not (sameId a b) && SlotMap.len &sm == 2\n" ++
        "      total = Array.fold &(Par.map &[1, 2, 3] (\\x -> copy x * 2)) 0 (\\acc x -> acc + copy x)\n" ++
        "      n = Names.describe &(Names.Local 3) &(Names.Arena { name = \"x\", seats = 4 }) &(Names.TryOk 5)\n" ++
        "      ok = before == -1 && sent && after == 41 && okIds && total == 12 && n == 12 && monotonicMs () >= 0\n" ++
        "  in case ok\n" ++
        "    | True -> Console.print c &\"ok\"\n" ++
        "    | False -> Console.print c &\"bad\"\n") ]
    [] "ok\n"

  -- Prelude extensions need no import, coexist with an explicit one, and leave derived `compare`/`debug` usable.
  runDifferentialCase tc "implicit_prelude_extensions"
    ("core module P exposing (main)\n\n" ++
     "main : Int\n" ++
     "main =\n" ++
     "  let ys = Array.map &[3, 1, 2] (\\x -> copy x * 10)\n" ++
     "      m = String.parseInt &\" 42\" |> Maybe.orElse (\\() -> String.parseInt &\"42\") |> Maybe.map (\\x -> x + 1)\n" ++
     "      r = Err 7 |> Result.mapErr (\\e -> e + 1) |> Result.unwrapOrElse (\\e -> e * 100)\n" ++
     "      okDerived = Maybe.compare &(Just 1) &Nothing == GT && Maybe.debug &(Just 1) == \"Just(1)\"\n" ++
     "      okChar = Char.isDigit '7' && Int.clamp 99 0 10 == 10 && Int.max (Int.min 3 9) (Int.abs (-4)) == 4\n" ++
     "  in case okDerived && okChar\n" ++
     "    | True -> Array.fold &ys 0 (\\a x -> a + copy x) * 10000 + Maybe.unwrapOr m 0 * 10 + r / 100\n" ++
     "    | False -> -1\n")
    (.ok (.int (60 * 10000 + 43 * 10 + 8)))

  -- String builtins agree between the reference evaluator and native code, including every UTF-8 width.
  runDifferentialCase tc "string_append_slice_push_char_char_at"
    ("core module S exposing (main)\n\n" ++
     "at : StrSlice -> Int -> Int\n" ++
     "at sv i =\n" ++
     "  case StrSlice.charAt sv i\n" ++
     "    | Just c -> Char.toInt c\n" ++
     "    | Nothing -> -1\n\n" ++
     "main : Bool\n" ++
     "main =\n" ++
     "  let s = String.pushChar (String.pushChar (String.pushChar (String.pushChar \"\" 'a') 'é') '☃') '😀'\n" ++
     "      sv = String.asSlice &s\n" ++
     "      okPush = s == \"aé☃😀\" && String.length &s == 10\n" ++
     "      okAt = at sv 0 == 97 && at sv 1 == 233 && at sv 3 == 9731 && at sv 6 == 128512\n" ++
     "      okNone = at sv 2 == -1 && at sv 4 == -1 && at sv 7 == -1 && at sv 9 == -1 && at sv 10 == -1 && at sv (-1) == -1\n" ++
     "      joined = String.appendSlice (String.appendSlice \"<\" (StrSlice.sub sv 1 6)) (String.asSlice &\"\")\n" ++
     "      okAppend = joined == \"<é☃\"\n" ++
     "  in okPush && okAt && okNone && okAppend\n")
    (.ok (.bool true))

  -- `StrSlice.trim`/`split` moved from C to Xylem; these run the library self-tests under both backends.
  runDifferentialCase tc "std_strslice_and_int_self_tests"
    ("core module T exposing (main)\n\nimport Std.StrSlice\nimport Std.Int\nimport Std.String\nimport Std.Char\n\n" ++
     "main : Bool\n" ++
     "main = StrSlice.test_strslice_ops () && Int.test_int_ops () && String.test_string_helpers () && Char.test_char_ops ()\n")
    (.ok (.bool true))

  -- Library code is transparent to proofs, so `Int.clamp` bounds follow by unfolding.
  let clampXy :=
    "core module C exposing (level)\n\nlevel : Int -> Int\nlevel n = Int.clamp n 0 9\n"
  let clampHol :=
    "proof C\n\ntheorem level_bounded : forall (n : Int). 0 <= level n /\\ level n <= 9\n" ++
    "proof\n  fix n : Int\n  unfold level\n  unfold Std.Int.clamp\n  by arith\nqed\n"
  match verifyProjectModules (<- withStdSources [("C.xy", clampXy)]) [("C.xy", "C.hol", clampHol)] true ["C.xy"] with
  | .ok _ => pure ()
  | .error e => throw <| IO.userError s!"FAIL [int_clamp_proof]: {e}"

/-- Multi-arm `case` on tuples in HOL export and VC generation, plus every `Std` module verifying. -/
def testTupleCaseVerificationSuite (tc : Toolchain) : IO Unit := do
  -- The same calls are evaluated, run natively, and proved, so export must keep first-match semantics
  -- for constructor, literal, nested-tuple, catch-all, shadowing, and borrowed patterns.
  let cases : List (String × Int) :=
    [ ("both (Just 3) (Just 4)", 34), ("both (Just 3) Nothing", 3), ("both Nothing (Just 4)", -4), ("both Nothing Nothing", 7)
    , ("mixed 0 True Dot", 1), ("mixed 0 False (Line 2)", 102), ("mixed 5 False (Rect 6 7)", 206)
    , ("mixed 4 True (Rect 6 7)", 4007), ("mixed 9 True Dot", 3), ("mixed 9 True (Line 1)", -9), ("mixed 9 False (Rect 1 1)", -9)
    , ("nested (Just 1, (8, Nothing))", 8), ("nested (Just 2, (0, Just 3))", 203), ("nested (Just 2, (1, Just 3))", 9003)
    , ("nested (Nothing, (4, Nothing))", 5004), ("nested (Nothing, (0, Just 6))", 9006)
    , ("capture 5 (Just 1) Nothing", 501), ("capture 5 Nothing (Just 9)", 9), ("capture 5 (Just 1) (Just 2)", 521), ("capture 5 Nothing Nothing", 5)
    , ("viaBorrow &(Just 1, Just 2)", 3), ("viaBorrow &(Nothing, Just 2)", -1), ("viaBorrow &(Just 1, Nothing)", -2) ]
  let indexed := (List.range cases.length).zip cases
  let src :=
    "core module Tup exposing (Shape(..), both, mixed, nested, capture, viaBorrow, " ++
    String.intercalate ", " (indexed.map fun (i, _) => s!"c{i}") ++ ", main)\n\n" ++
    "data Shape = Dot | Line Int | Rect Int Int\n\n" ++
    "both : Maybe Int -> Maybe Int -> Int\n" ++
    "both a b =\n" ++
    "  case (a, b)\n" ++
    "    | (Just x, Just y) -> x * 10 + y\n" ++
    "    | (Just x, Nothing) -> x\n" ++
    "    | (Nothing, Just y) -> 0 - y\n" ++
    "    | _ -> 7\n\n" ++
    "mixed : Int -> Bool -> Shape -> Int\n" ++
    "mixed n flag s =\n" ++
    "  case (n, flag, s)\n" ++
    "    | (0, True, _) -> 1\n" ++
    "    | (_, False, Line k) -> 100 + k\n" ++
    "    | (5, _, Rect w _) -> 200 + w\n" ++
    "    | (m, True, Rect _ h) -> m * 1000 + h\n" ++
    "    | (_, _, Dot) -> 3\n" ++
    "    | other ->\n" ++
    "      let (p, _, _) = other\n" ++
    "      in 0 - p\n\n" ++
    "nested : (Maybe Int, (Int, Maybe Int)) -> Int\n" ++
    "nested t =\n" ++
    "  case t\n" ++
    "    | (Just 1, (a, _)) -> a\n" ++
    "    | (Just x, (0, Just y)) -> x * 100 + y\n" ++
    "    | (_, (b, Nothing)) -> 5000 + b\n" ++
    "    | (_, (_, Just z)) -> 9000 + z\n\n" ++
    "capture : Int -> Maybe Int -> Maybe Int -> Int\n" ++
    "capture x a b =\n" ++
    "  case (a, b)\n" ++
    "    | (Just y, Nothing) -> x * 100 + y\n" ++
    "    | (Nothing, Just x) -> x\n" ++
    "    | (q, r) ->\n" ++
    "      case (r, q)\n" ++
    "        | (Just y, Just z) -> x * 100 + y * 10 + z\n" ++
    "        | _ -> x\n\n" ++
    "viaBorrow : &(Maybe Int, Maybe Int) -> Int\n" ++
    "viaBorrow t =\n" ++
    "  case t\n" ++
    "    | (Just x, Just y) -> copy x + copy y\n" ++
    "    | (Nothing, _) -> -1\n" ++
    "    | _ -> -2\n\n" ++
    String.join (indexed.map fun (i, (call, _)) => s!"c{i} : Int -> Int\nc{i} k = {call} + k\n\n") ++
    "main : Bool\nmain = " ++ String.intercalate " && " (indexed.map fun (i, (_, v)) => s!"c{i} 0 == ({v})") ++ "\n"
  runDifferentialCase tc "tuple_case_semantics" src (.ok (.bool true))
  let theoremFor (i : Nat) (v : Int) : String :=
    let rhs := if v < 0 then s!"(0 - {-v})" else toString v
    s!"theorem t{i} : c{i} 0 = {rhs} by simp [c{i}, both, mixed, nested, capture, viaBorrow]\n\n"
  let verify (hol : String) := verifyModulesWithProof [("Tup.xy", src)] "Tup.hol" ("proof Tup\n\n" ++ hol) false
  match verify (String.join (indexed.map fun (i, (_, v)) => theoremFor i v)) with
  | .error e => throw <| IO.userError s!"FAIL [tuple_case_theorems]: {e}"
  | .ok rep =>
    expect "tuple_case_theorems proves every case" (rep.theoremsProved.length == cases.length)
  for (i, (call, v)) in indexed do
    match verify (theoremFor i (v + 1)) with
    | .ok _ => throw <| IO.userError s!"FAIL [tuple_case_false_theorem]: proved `{call} = {v + 1}`"
    | .error e =>
      expect s!"tuple_case_false_theorem `{call}` fails in the prover, not the parser" (containsSubstr e "failed to discharge goal")

  -- Facts from earlier arms reach later ones: `y` is nonzero after the `Just 0` arm, and not without it.
  let divSrc (zeroArm : String) :=
    "core module TupDiv exposing (ratio)\n\n" ++
    "ratio : Maybe Int -> Maybe Int -> Int\n" ++
    "ratio a b =\n" ++
    "  case (a, b)\n" ++ zeroArm ++
    "    | (Just 7, Just y) -> 7 / y\n" ++
    "    | _ -> 1\n"
  assertVerifyOk "tuple_case_vc_uses_earlier_arms" (divSrc "    | (_, Just 0) -> 0\n") "proof TupDiv\n\ndischarge_all by arith\n" 1 1
  assertVerifyReject "tuple_case_vc_missing_zero_arm" (divSrc "    | (Nothing, Just 0) -> 0\n") "proof TupDiv\n\ndischarge_all by arith\n"
    "div_by_zero"

  -- Every library module exports to HOL, so no project fails `xylem verify` because of what it imports.
  for entry in (<- System.FilePath.readDir "std/Std") do
    let path := entry.path.toString
    if path.endsWith ".xy" then
      let sources <- withStdSources [(path, <- IO.FS.readFile path)]
      match verifyProjectModules sources [] false [path] with
      | .ok _ => pure ()
      | .error e => throw <| IO.userError s!"FAIL [std_modules_verify]: {e}"

/-- One checker decides moves, borrows, and lifetimes: safe programs pass, unsafe ones name the culprit. -/
def testOwnershipSuite (tc : Toolchain) : IO Unit := do
  for (what, src) in Xylem.Tests.ownershipAccepted do
    match compileModulesToCore (<- withStdSources [("Accept.xy", src)]) with
    | .ok _ => pure ()
    | .error e => throw <| IO.userError s!"FAIL [ownership accepts: {what}]: {e.message}"
  for (what, needle, src) in Xylem.Tests.ownershipRejected do
    match compileModulesToCore (<- withStdSources [("Reject.xy", src)]) with
    | .ok _ => throw <| IO.userError s!"FAIL [ownership rejects: {what}]: unsafe program was accepted"
    | .error e =>
      if !containsSubstr e.message needle then
        throw <| IO.userError s!"FAIL [ownership rejects: {what}]: expected `{needle}`, got `{e.message}`"
  for (what, needles, bad, fixed) in Xylem.Tests.lambdaTakesOwnership do
    match compileModulesToCore (<- withStdSources [("L.xy", bad)]) with
    | .ok _ => throw <| IO.userError s!"FAIL [lambda ownership: {what}]: accepted"
    | .error e => expect s!"lambda ownership: {what}, got: {e.message}" (needles.all (containsSubstr e.message))
    match compileModulesToCore (<- withStdSources [("L.xy", fixed)]) with
    | .ok _ => pure ()
    | .error e => throw <| IO.userError s!"FAIL [lambda ownership: {what}, with the suggested fix]: {e.message}"
  runNativeCase tc "ownership_generic_copies" [("Run1.xy", Xylem.Tests.ownershipNative)] [] "ada!|a|fallback|10|deep\nada!\n"

/-- `{ e | name = f e.name }` moves the old field into the new value, and `{ p | at.x = v }` replaces one
    component of a vector. -/
def testRecordUpdateSuite (tc : Toolchain) : IO Unit := do
  runDifferentialCase tc "field_updates" Xylem.Tests.fieldUpdates (.ok (.string Xylem.Tests.fieldUpdatesExpected))
  for (name, src, expected) in Xylem.Tests.fieldUpdateMore do
    runDifferentialCase tc s!"field_updates_{name}" src (.ok (.string expected))
  runNativeCase tc "field_updates_linear_sibling" [("Fields.xy", Xylem.Tests.fieldUpdateLinear)] [] "lxx\n"
  for (what, needle, update) in Xylem.Tests.fieldUpdateRejected do
    assertRejectModules s!"field update: {what}" [("Fields.xy", Xylem.Tests.fieldUpdateRejectedProgram update)] needle
  let verify (newName : String) := verifyModulesWithProof [("Fields.xy", Xylem.Tests.fieldUpdateProved)] "Fields.hol"
    (Xylem.Tests.fieldUpdateProof newName) false
  match verify "e.title" with
  | .ok rep => expect "field update: theorem proved" (rep.theoremsProved.length == 1)
  | .error e => throw <| IO.userError s!"FAIL [field update theorem]: {e}"
  match verify "e.name" with
  | .ok _ => throw <| IO.userError "FAIL [field update theorem]: verified a false statement"
  | .error _ => pure ()
  runDifferentialCase tc "vector_updates" Xylem.Tests.vecUpdates (.ok (.string Xylem.Tests.vecUpdatesExpected))
  for (what, needle, ty, update) in Xylem.Tests.vecUpdateRejected do
    assertRejectModules s!"vector update: {what}" [("Vecs.xy", Xylem.Tests.vecUpdateRejectedProgram ty update)] needle
  let verifyVec (y : String) := verifyModulesWithProof [("Vecs.xy", Xylem.Tests.vecUpdateProved)] "Vecs.hol"
    (Xylem.Tests.vecUpdateProof y) false
  match verifyVec "v" with
  | .ok rep => expect "vector update: theorem proved" (rep.theoremsProved.length == 1)
  | .error e => throw <| IO.userError s!"FAIL [vector update theorem]: {e}"
  match verifyVec "p.at.y" with
  | .ok _ => throw <| IO.userError "FAIL [vector update theorem]: verified a false statement"
  | .error _ => pure ()

/-- Proofs about `Float32`, vectors, and fixed-width integers. -/
def testNumberProofsSuite (tc : Toolchain) : IO Unit := do
  runDifferentialCase tc "zeros" Xylem.Tests.zeros (.ok (.string Xylem.Tests.zerosExpected))
  let game := [("Game.xy", Xylem.Tests.gameCode)]
  match verifyProjectModules game [("Game.xy", "Game.hol", Xylem.Tests.gameProof)] true ["Game.xy"] with
  | .ok reps =>
    let counts := reps.map fun rep => (rep.obligationsTotal, rep.obligationsProved, rep.theoremsProved.length)
    expect "number proofs: all checks and theorems proved" (counts == [(8, 8, 18)])
  | .error e => throw <| IO.userError s!"FAIL [number proofs]: {e}"
  for (claim, steps, defs) in Xylem.Tests.gameFalseClaims do
    for tactic in ["simp", "auto", "grind", "blast"] do
      match verifyModulesWithProof game "Game.hol" (Xylem.Tests.gameClaimProof claim steps defs tactic) false with
      | .ok _ => throw <| IO.userError s!"FAIL [number proofs]: `{tactic}` proved a false claim: {claim}"
      | .error e => expect s!"number proofs: `{claim}` fails in the tactic, not before: {e}" (!containsSubstr e "unknown" && !containsSubstr e "expected")
  let strict (ty body : String) := verifyProjectModules [("Num.xy", Xylem.Tests.binaryFunction ty body)] [] true ["Num.xy"]
  for (ty, body) in Xylem.Tests.canTrap do
    match strict ty body with
    | .ok _ => throw <| IO.userError s!"FAIL [number proofs]: `{body}` at {ty} can trap, but was proved not to"
    | .error e => expect s!"number proofs: `{body}` at {ty}: {e}" (containsSubstr e "undischarged")
  for (ty, body) in Xylem.Tests.cannotTrap do
    if let .error e := strict ty body then throw <| IO.userError s!"FAIL [number proofs]: `{body}` at {ty} cannot trap: {e}"
  match verifyModulesWithProof game "Game.hol" "proof Game\n\ntheorem big : big = 2147483648i32\nproof\n  by simp [big]\nqed\n" false with
  | .ok _ => throw <| IO.userError "FAIL [number proofs]: accepted a literal that does not fit"
  | .error e => expect "number proofs: literal range" (containsSubstr e "`2147483648` does not fit in `Int32`")
  match verifyModulesWithProof [("String.xy", Xylem.Tests.builtinNamedModule)] "String.hol" "proof String\n" with
  | .ok _ => throw <| IO.userError "FAIL [number proofs]: verified a module named like a built-in"
  | .error e => expect "number proofs: built-in module name" (containsSubstr e "has the name of a built-in")

/-- Looping over a `SlotMap` or `CompactSlotMap` without consuming it. -/
def testSlotMapLoopsSuite (tc : Toolchain) : IO Unit := do
  for (label, rename) in
      ([("slotmap", id), ("compact_slotmap", fun s => (s.replace "SlotMap" "CompactSlotMap").replace "SlotId" "CompactSlotId")]
        : List (String × (String -> String))) do
    let self := s!"import Std.SlotMap\n\nmain : Bool\nmain = SlotMap.test_{label}_loops ()\n"
    runDifferentialCase tc s!"{label}_library_self_test" (rename s!"core module Self exposing (main)\n\n{self}") (.ok (.bool true))
    runDifferentialCase tc s!"{label}_next_edges" (rename Xylem.Tests.slotMapNextEdges) (.ok (.bool true))
    runDifferentialCase tc s!"{label}_churn" (rename Xylem.Tests.slotMapChurn) (.ok (.int Xylem.Tests.slotMapChurnExpected))
    runNativeCase tc s!"{label}_owned_elements" [("Owned.xy", rename Xylem.Tests.slotMapOwnedElements)] []
      "alice!\ncarol!\ncarol! same 44\n"
    for (what, needle, files) in Xylem.Tests.slotMapRejected do
      assertRejectModules s!"{label} rejects: {what}" (files.map fun (f, src) => (rename f, rename src)) (rename needle)

/-- Looping over an `Arena`, and over what is reachable in a `GcArena`. -/
def testArenaLoopsSuite (tc : Toolchain) : IO Unit := do
  for (label, modName) in [("arena", "Arena"), ("gcarena", "GcArena")] do
    runDifferentialCase tc s!"{label}_library_self_test"
      s!"core module Self exposing (main)\n\nimport Std.{modName}\n\nmain : Bool\nmain = {modName}.test_{label}_loops ()\n" (.ok (.bool true))
  runDifferentialCase tc "arena_next_edges" Xylem.Tests.arenaNextEdges (.ok (.bool true))
  runDifferentialCase tc "gcarena_walk" Xylem.Tests.gcWalk (.ok (.int Xylem.Tests.gcWalkExpected))
  for (what, roots, edges, traps) in Xylem.Tests.gcWalkIds do
    runDifferentialCase tc s!"gcarena_walk_{what}" (Xylem.Tests.gcWalkIdsProgram roots edges)
      (if traps then .trap .invalidHandle else .ok (.int 3))
  runNativeCase tc "arena_owned_items" [("Owned.xy", Xylem.Tests.arenaOwnedItems)] [] "alice\nbob\nhead\ntail\nbob tailhead\n"
  for (what, needle, src) in Xylem.Tests.arenaRejected do
    assertRejectModules s!"arena rejects: {what}" [("Bad.xy", src)] needle
  for (what, src, needle) in Xylem.Tests.arenaStrictCalls do
    match verifyProjectModules (<- withStdSources [("V.xy", src)]) [] true ["V.xy"] with
    | .ok _ => expect s!"arena strict: {what} is refused" needle.isEmpty
    | .error e => expect s!"arena strict: {what}, got: {e}" (!needle.isEmpty && containsSubstr e needle)

/-- The prover must not take two containers for one: each claim here is false when compiled. -/
def testContainerIdentitySuite (tc : Toolchain) : IO Unit := do
  let claims := Xylem.Tests.falseIdentityClaims.map fun (name, exports, unfolds, body) =>
    let modName := "Id" ++ String.join ((name.splitOn "_").map String.capitalize)
    (name, modName, unfolds, s!"core module {modName} exposing (p, {exports})\n\n{body}")
  -- Run all the false claims in both backends, including repeated compaction of a copy.
  let calls := claims.map fun (_, m, _, _) => s!"String.fromBool ({m}.p 5)"
  let main := "core module Main exposing (main)\n\n" ++ String.join (claims.map fun (_, m, _, _) => s!"import {m}\n") ++
    "\nmain : String\nmain = String.concat &[" ++ String.intercalate ", " calls ++ "]\n"
  runDifferentialModules tc "container_identity_claims" ((claims.map fun (_, m, _, src) => (m ++ ".xy", src)) ++ [("Main.xy", main)])
    (.ok (.string (String.join (claims.map fun _ => "False"))))
  for (name, m, unfolds, src) in claims do
    let sources <- withStdSources [(m ++ ".xy", src)]
    let fns := String.intercalate ", " unfolds
    let steps := String.join (unfolds.map fun f => s!"  unfold {f}\n")
    for tactic in [s!"by simp [{fns}]", s!"by grind [{fns}]", s!"\nproof\n  fix v : Int\n{steps}  by simp\nqed"] do
      let hol := s!"proof {m}\n\ntheorem same : forall (v : Int). p v = True {tactic}\n"
      match verifyProjectModules sources [(m ++ ".xy", m ++ ".hol", hol)] false [m ++ ".xy"] with
      | .ok _ => throw <| IO.userError s!"FAIL [container_identity {name}]: verified a false statement with `{tactic}`"
      | .error e =>
        expect s!"container_identity {name} fails in the prover, got: {e}" (containsSubstr e "failed to discharge goal" || containsSubstr e "grind")
  for (what, src) in Xylem.Tests.returnedMakers do
    runDifferentialModules tc s!"container_identity_{what.replace " " "_"}"
      [("V.xy", src), ("Main.xy", "core module Main exposing (main)\n\nimport V\n\nmain : Bool\nmain = V.p 5\n")] (.ok (.bool false))
    match verifyProjectModules (<- withStdSources [("V.xy", src)]) [] false ["V.xy"] with
    | .ok _ => throw <| IO.userError s!"FAIL [container_identity {what}]: verified"
    | .error e => expect s!"container_identity {what}, got: {e}" (containsSubstr e "can hold a function")
  -- A maker named without its arguments would freeze one identity.
  match claims.find? (fun (n, _) => n == "passed_function") with
  | none => throw <| IO.userError "FAIL [container_identity]: missing case `passed_function`"
  | some (_, m, _, src) =>
    let hol := s!"proof {m}\n\ntheorem same : forall (v : Int). twice mk v = True by simp [twice]\n"
    match verifyProjectModules [(m ++ ".xy", src)] [(m ++ ".xy", m ++ ".hol", hol)] false [m ++ ".xy"] with
    | .ok _ => throw <| IO.userError "FAIL [container_identity partial_maker]: verified a false statement"
    | .error e => expect s!"container_identity partial_maker message, got: {e}" (containsSubstr e "only mention it with all its arguments")
  match verifyProjectModules (<- withStdSources [("Same.xy", Xylem.Tests.soundIdentityClaims)])
      [("Same.xy", "Same.hol", Xylem.Tests.soundIdentityProof)] false ["Same.xy"] with
  | .ok _ => pure ()
  | .error e => throw <| IO.userError s!"FAIL [container_identity sound claims]: {e}"
  for (what, needle, files) in Xylem.Tests.strictIdentityRejected do
    match verifyProjectModules (<- withStdSources files) [] true (files.map Prod.fst) with
    | .ok _ => throw <| IO.userError s!"FAIL [container_identity strict: {what}]: verified"
    | .error e => expect s!"container_identity strict: {what}, got: {e}" (containsSubstr e needle)
  -- Each invocation inside a primitive gets a distinct ID, also distinct from later calls.
  runDifferentialCase tc "container_identity_callbacks" Xylem.Tests.identityCallbacks (.ok (.bool true))
  runDifferentialCase tc "container_identity_map_callbacks" Xylem.Tests.identityMapCallbacks (.ok (.bool true))
  -- The copied arena accepts the original key without spending ID 2. Check the
  -- next raw hash, not just inequality (which would miss an extra allocation).
  let .ok expectedHash := evalUnary .hashScalar (.arenaId 2 0) .uint64
    | throw <| IO.userError "hash of reference ArenaId failed"
  runDifferentialCase tc "container_identity_after_copy" Xylem.Tests.identityAfterCopy (.ok expectedHash)
  let last : ContainerIds := { compact := 65535 }
  let exhausted : ContainerIds := { compact := 65536 }
  expect "CompactSlotMap accepts the final ID and never wraps it"
    (last.advance .compactSlotMapNew == some exhausted && (exhausted.advance .compactSlotMapNew).isNone)

/-- Proofs can look inside generic functions and use facts about them at any type. -/
def testGenericProofSuite (_ : Toolchain) : IO Unit := do
  let sources <- withStdSources [("G.xy", Xylem.Tests.genericSource)]
  let verify (stmt : String) := verifyProjectModules sources
    [("G.xy", "G.hol", s!"proof G\n\n{Xylem.Tests.genericLemmas}\ntheorem claim : {stmt}\n")] false ["G.xy"]
  for (what, stmt) in Xylem.Tests.genericTheorems do
    match verify stmt with
    | .ok _ => pure ()
    | .error e => throw <| IO.userError s!"FAIL [generic_proofs: {what}]: {e}"
  for (what, needle, stmt) in Xylem.Tests.genericFalse do
    match verify stmt with
    | .ok _ => throw <| IO.userError s!"FAIL [generic_proofs: {what}]: verified a false statement"
    | .error e => expect s!"generic_proofs: {what}, got: {e}" (containsSubstr e needle)

  -- Conditions on generic functions, under `no_traps_in_core`.
  let strict (files : List (String × String)) (atParams : String) :=
    verifyProjectModules files [("Lib.xy", "Lib.hol", Xylem.Tests.genericConditionProof atParams)] true (files.map Prod.fst)
  let files := Xylem.Tests.genericConditionFiles
  match strict files "(xs : Array item) (i : Int)" with
  | .ok reps =>
    expect "generic conditions: every trap check is proved"
      (reps.all (fun r => r.obligationsProved == r.obligationsTotal) && reps.any (fun r => r.obligationsTotal > 5))
  | .error e => throw <| IO.userError s!"FAIL [generic_proofs: conditions]: {e}"
  let unguarded := files.map fun (f, src) => (f, src.replace "Array.length bs > 0" "Array.length bs >= 0")
  match strict unguarded "(xs : Array item) (i : Int)" with
  | .ok _ => throw <| IO.userError "FAIL [generic_proofs: broken condition]: verified"
  | .error e => expect s!"generic_proofs: broken condition, got: {e}" (containsSubstr e "precondition_Lib.at")
  match strict files "(xs : Array Int) (i : Int)" with
  | .ok _ => throw <| IO.userError "FAIL [generic_proofs: condition at one type]: accepted"
  | .error e => expect s!"generic_proofs: condition at one type, got: {e}" (containsSubstr e "do not match")

  -- The kernel refuses a definition that hides a type: its two instances would contradict each other.
  let a := HolTy.tvar "a"
  let hidden : HolFnDef :=
    { name := "one", params := [("u", .unit)], retTy := .bool
    , body := .forall "x" a (.forall "y" a (.eq (.var "x" a) (.var "y" a))) }
  let shown : HolFnDef := { hidden with name := "same", params := [("x", a), ("y", a)], body := .eq (.var "x" a) (.var "y" a) }
  let thy : HolTheory := { adts := [], defs := [hidden, shown] }
  expect "kernel refuses a hidden type variable"
    (match Thm.defUnfold thy "one" [.const "()" .unit] with | .error e => containsSubstr e "does not determine" | .ok _ => false)
  expect "kernel unfolds a definition whose types are all in its signature"
    (match unfoldDefAt thy "same" (.arrow .int (.arrow .int .bool)) [.intLit 1, .intLit 2] with
     | .ok th => th.hyps.isEmpty && th.concl.render == "((same 1 2) = (1 = 2))"
     | .error _ => false)
  expect "a definition cannot be used at a type that does not fit"
    (match unfoldDefAt thy "same" (.arrow .int (.arrow .bool .bool)) [.intLit 1, .boolLit true] with | .error _ => true | .ok _ => false)

/-- `no_traps_in_core` judges library functions one by one instead of skipping them. -/
def testStrictLibrarySuite (_ : Toolchain) : IO Unit := do
  let check (what : String) (res : Except String (List VerifiedModuleReport)) (needle : String) : IO Unit :=
    match res with
    | .ok _ => if needle.isEmpty then pure () else throw <| IO.userError s!"FAIL [strict: {what}]: verified"
    | .error e =>
      if needle.isEmpty then throw <| IO.userError s!"FAIL [strict: {what}]: {e}"
      else expect s!"strict: {what}, got: {e}" (containsSubstr e needle)
  -- A soft condition for counter arithmetic need not restrict a logical
  -- equation if recursion independently terminates. A loop using == instead
  -- of <= would continue forever on negative *mathematical* integers.
  let counter (stop kind result suffix : String) :=
    let code := "core module Counter exposing (count)\n\ncount : Int -> Int\n" ++
      "count n decreases n = case | n " ++ stop ++ " 0 -> n | otherwise -> count (n - 1)\n" ++ suffix
    let script := "proof Counter\n\n" ++ kind ++ " count (n : Int) : 0 <= n\n\n" ++
      "theorem stepOutside :\n  count (-1) = " ++ result ++ "\n  by grind [count]\n"
    verifyProjectModules [("Counter.xy", code)] [("Counter.xy", "Counter.hol", script)] true ["Counter.xy"]
  check "independent decrease" (counter "<=" "traps_unless" "(-1)" "") ""
  check "conditional decrease" (counter "==" "traps_unless" "count (-2)" "") "theorem `stepOutside`"
  check "requires still guards a recursive equation" (counter "<=" "requires" "(-1)" "") "theorem `stepOutside`"
  check "caller still has to satisfy the soft condition"
    (counter "<=" "traps_unless" "(-1)" "\nbad : Int\nbad = count (-1)\n") "bad_precondition_count"
  let library := ("Std/Demo.xy", Xylem.Tests.strictLibrary)
  let libraryProof := ("Std/Demo.xy", "Std/Demo.hol", Xylem.Tests.strictLibraryProof)
  for (what, proved, body, needle) in Xylem.Tests.strictCalls do
    let files := [library, ("V.xy", "core module V exposing (g)\n\nimport Std.Demo as Demo\n\n" ++ body)]
    let proofs := if proved then [libraryProof] else []
    check what (verifyProjectModules files proofs true ["V.xy"]) needle
    check s!"{what}, without no_traps_in_core" (verifyProjectModules files proofs false ["V.xy"]) ""
    -- `shell` code may call any library function; its traps stay checked at run time.
    let asShell := [library, ("Main.xy", "shell module Main exposing (main)\n\nimport Std.Demo as Demo\n\nmain : Console -> Console\n" ++
      "main c = Console.print c &(String.fromInt (Demo.negate 3 + Demo.viaNegate 4 + Demo.total &[1]))\n")]
    check s!"{what}, shell caller" (verifyProjectModules asShell proofs true ["Main.xy"]) ""
  -- `traps_unless` binds strict `core` callers only; `requires` also keeps `shell` code out.
  let kinds (called : String) (strict : Bool) := verifyProjectModules (Xylem.Tests.strictConditionKinds called)
    [("V.xy", "V.hol", Xylem.Tests.strictConditionKindsProof)] strict ["V.xy", "Main.xy"]
  check "shell calls a `traps_unless` function" (kinds "soft" true) ""
  check "shell calls a `requires` function" (kinds "hard" true) "cannot call `requires`-guarded"
  check "shell calls a `requires` function, not strict" (kinds "hard" false) "cannot call `requires`-guarded"

  -- Functions handed over from outside.
  let maker := "\\v -> V.mk v"
  let steady := "\\_v -> k"
  let strict (files : List (String × String)) := do
    return verifyProjectModules (<- withStdSources files) [] true (files.map Prod.fst)
  for (name, defs) in Xylem.Tests.fragileFunctions do
    check s!"{name}, given one that creates containers" (<- strict (Xylem.Tests.handoverFiles name defs maker)) "always return the same result"
    check s!"{name}, given one that does not" (<- strict (Xylem.Tests.handoverFiles name defs steady)) ""
  for (name, defs) in Xylem.Tests.sturdyFunctions do
    check s!"{name}, given one that creates containers" (<- strict (Xylem.Tests.handoverFiles name defs maker)) ""
  for (what, main, fine) in Xylem.Tests.steadyCallers do
    check s!"handing over {what}" (<- strict [("V.xy", Xylem.Tests.steadyModule), ("Main.xy", main)])
      (if fine then "" else "always return the same result")

  -- The facts in `std/Std/Array.hol` and `std/Std/Int.hol`.
  let arrayFacts <- IO.FS.readFile "std/Std/Array.hol"
  let withStdFacts (body arrayFacts : String) (strict : Bool) := do
    let intFacts <- IO.FS.readFile "std/Std/Int.hol"
    return verifyProjectModules (<- withStdSources [("V.xy", body)])
      [("std/Std/Array.xy", "std/Std/Array.hol", arrayFacts), ("std/Std/Int.xy", "std/Std/Int.hol", intFacts)] strict ["V.xy"]
  check "every settled Array and Int function" (<- withStdFacts Xylem.Tests.strictStdUses arrayFacts true) ""
  let withImports (body : String) : String :=
    let needs (use line : String) : String := if containsSubstr body use then line ++ "\n" else ""
    "core module V exposing (g)\n\n" ++ needs "Array." "import Std.Array" ++ needs "Int." "import Std.Int" ++
      needs "SlotId" "import Std.SlotMap exposing (SlotId)" ++ "\n" ++ body
  for (what, body, needle) in Xylem.Tests.strictStdCalls do
    check what (<- withStdFacts (withImports body) arrayFacts true) needle
    check s!"{what}, without no_traps_in_core" (<- withStdFacts (withImports body) arrayFacts false) ""
  -- A heap bound that permits one element past the end must block both public entry points.
  let weakHeap := arrayFacts.replace "heapSize <= Array.length arr" "heapSize <= Array.length arr + 1"
  for (op, call) in [("sort", "Array.sort xs"), ("sortBy", "Array.sortBy xs (\\x y -> Ord.compare x y)")] do
    let body := withImports ("g : Array Int -> Array Int\ng xs = " ++ call ++ "\n")
    check s!"`Array.{op}` with a heap one past the end" (<- withStdFacts body weakHeap true) s!"does not allow `Std.Array.{op}`"
  let anyFact := "traps_unless anyLoop (xs : Array a) (pred : a -> Bool) (i : Int) (rem : Int) : "
  let rightFact := anyFact ++ "0 <= i /\\ i + rem <= Array.length xs\n"
  expect "strict: the `anyLoop` fact is where the test looks for it" (containsSubstr arrayFacts rightFact)
  let callsAny := withImports "g : &Array Int -> Bool\ng xs = Array.any xs (\\x -> copy x > 3)\n"
  check "`Array.any` with the right fact" (<- withStdFacts callsAny arrayFacts true) ""
  for (what, wrong) in ("missing", "") :: Xylem.Tests.wrongLoopFacts do
    let line := if wrong.isEmpty then "" else anyFact ++ wrong ++ "\n"
    check s!"`anyLoop` fact {what}" (<- withStdFacts callsAny (arrayFacts.replace rightFact line) true) "does not allow `Std.Array.any`"

def testLocalLoopsSuite (tc : Toolchain) : IO Unit := do
  for (what, src, error) in Xylem.Tests.localLoopRejected do
    assertReject ("loop_" ++ what) src error
  let proofFor (inv : String) := "proof Scan\ninvariant countPositive.scan : " ++ inv ++ "\ndischarge_all by arith\n"
  let xy := Xylem.Tests.localLoopProof
  let inv := proofFor "0 <= count /\\ count <= i /\\ i <= Array.length xs"
  assertVerifyOk "loop_scan" xy inv 5 5
  assertVerifyOk "loop_stable" (xy.replace "  loop scan" "  let _ = loop x = 0 in x\n  in loop scan") inv 5 5
  assertVerifyReject "loop_entry" xy (inv.replace "0 <= count" "0 < count") "countPositive_precondition_countPositive.scan"
  assertVerifyReject "loop_step" xy (inv.replace "0 <= count" "count = 0") "countPositive.scan_precondition_countPositive.scan"
  assertVerifyReject "loop_missing" xy (inv.replace "scan" "other") "unknown named loop"
  runDifferentialCase tc "loop_state" Xylem.Tests.localLoopState (.ok (.int 2158))
  runDifferentialCase tc "loop_nested" Xylem.Tests.localLoopNested (.ok (.int 35))
  runDifferentialCase tc "loop_try" Xylem.Tests.localLoopTry (.ok (.bool true))
  runDifferentialCase tc "loop_loans" Xylem.Tests.localLoopLoans (.ok (.int 10))
  runNativeCase tc "loop_defers" [("Main.xy", Xylem.Tests.localLoopCleanups)] [] "True\n"
  expect "outer file after loop" ((← IO.FS.readFile "out/m3_native/loop_outer.txt") == "done")
  for suffix in ["order", "normal", "try"] do
    IO.FS.writeFile s!"out/m3_native/loop_{suffix}.txt" "untouched"
  runNativeCase tc "loop_effects" [("Main.xy", Xylem.Tests.localLoopEffects)] [] "True\n"
  for (suffix, expected) in [("order", "last"), ("normal", "untouched"), ("try", "try")] do
    expect s!"loop {suffix}" ((← IO.FS.readFile s!"out/m3_native/loop_{suffix}.txt") == expected)
  runNativeCase tc "loop_stack" [("Main.xy", Xylem.Tests.localLoopStack)] [] "done\n"
  let ir <- IO.FS.readFile "out/m3_native/loop_stack.ll"
  expect "loop_stack: musttail" (ir.splitOn "\n" |>.any fun line =>
    line.contains "musttail call" && line.contains "@xy_fn_main_M_loop_M_million(")

/-- Every suite by name. `xylem_test` runs them all; `xylem_test <name>...` runs only those, so
    independent suites can be run as parallel processes (each suite owns its `out/` paths). -/
def suites : List (String × (Toolchain -> IO Unit)) :=
  [ ("unit", fun _ => do testUnitCore; testZeroCostRepresentations)
  , ("fmt", fun _ => Xylem.Tests.testFormatting)
  , ("loops", testLocalLoopsSuite)
  , ("rejections", fun _ => testRejections)
  , ("verification", fun _ => testMilestone4VerificationSuite)
  , ("kernel", fun _ => testProofKernelAndHammerSuite)
  , ("hammer", fun _ => Xylem.Tests.testHammer)
  , ("hammerplan", fun _ => Xylem.Tests.HammerPlan.run)
  , ("intproofs", fun _ => Xylem.Tests.IntProofs.run)
  , ("adtproofs", fun _ => Xylem.Tests.AdtProofs.run)
  , ("arrayproofs", fun _ => Xylem.Tests.ArrayProofs.run)
  , ("stringproofs", fun _ => Xylem.Tests.StringProofs.run)
  , ("pathproofs", fun _ => Xylem.Tests.PathProofs.run)
  , ("bytesproofs", fun tc => do
      runDifferentialCase tc "bytes_boundaries" Xylem.Tests.BytesProofs.boundaries (.ok (.bool true))
      Xylem.Tests.BytesProofs.run)
  , ("base64proofs", fun tc => do
      runDifferentialCase tc "base64_boundaries" Xylem.Tests.Base64Proofs.boundaries (.ok (.bool true))
      Xylem.Tests.Base64Proofs.run)
  , ("uuidproofs", fun tc => do
      runDifferentialCase tc "uuid_boundaries" Xylem.Tests.UuidProofs.boundaries (.ok (.bool true))
      Xylem.Tests.UuidProofs.run)
  , ("hashmapproofs", fun tc => do
      runDifferentialCase tc "hashmap_boundaries" Xylem.Tests.HashMapProofs.boundaries (.ok (.bool true))
      Xylem.Tests.HashMapProofs.run)
  , ("argsproofs", fun tc => do
      runDifferentialCase tc "args_boundaries" Xylem.Tests.ArgsProofs.boundaries (.ok (.bool true))
      Xylem.Tests.ArgsProofs.run)
  , ("dateproofs", fun tc => do
      runDifferentialCase tc "date_boundaries" Xylem.Tests.DateProofs.boundaries (.ok (.bool true))
      Xylem.Tests.DateProofs.run)
  , ("imageproofs", fun tc => do
      runDifferentialCase tc "image_boundaries" Xylem.Tests.ImageProofs.boundaries (.ok (.bool true))
      Xylem.Tests.ImageProofs.run)
  , ("randproofs", fun tc => do
      runDifferentialCase tc "rand_boundaries" Xylem.Tests.RandProofs.boundaries (.ok (.bool true))
      Xylem.Tests.RandProofs.run)
  , ("sha256proofs", fun tc => do
      runDifferentialCase tc "sha256_boundaries" Xylem.Tests.Sha256Proofs.boundaries (.ok (.bool true))
      Xylem.Tests.Sha256Proofs.run)
  , ("mathproofs", fun tc => do
      runDifferentialCase tc "math_boundaries" Xylem.Tests.MathProofs.boundaries (.ok (.bool true))
      Xylem.Tests.MathProofs.run)
  , ("numericaltraps", fun tc => do
      for (fn, src) in Xylem.Tests.MathProofs.overflows do
        runDifferentialCase tc s!"math_overflow_{fn}" src (.trap .nonFiniteFloat)
      for (fn, src) in Xylem.Tests.AudioProofs.overflows do
        runDifferentialCase tc s!"audio_overflow_{fn}" src (.trap .nonFiniteFloat))
  , ("audioproofs", fun tc => do
      runDifferentialCase tc "audio_boundaries" Xylem.Tests.AudioProofs.boundaries (.ok (.bool true))
      Xylem.Tests.AudioProofs.run)
  , ("streaming", fun tc => do
      let xy := Xylem.Tests.Streaming.xy
      runDifferentialModules tc "streaming" [(xy, <- IO.FS.readFile xy), ("Main.xy", Xylem.Tests.Streaming.boundaries)] (.ok (.bool true))
      Xylem.Tests.Streaming.run)
  , ("sessions", fun tc => do
      let xy := Xylem.Tests.SessionEngine.xy
      runDifferentialModules tc "sessions" [(xy, <- IO.FS.readFile xy), ("Main.xy", Xylem.Tests.SessionEngine.scenarios)] (.ok (.bool true))
      let attempt := Xylem.Tests.SessionEngine.attempt
      let dispatch := Xylem.Tests.SessionEngine.dispatch
      runDifferentialModules tc "session_attempts"
        [(xy, <- IO.FS.readFile xy), (attempt, <- IO.FS.readFile attempt), (dispatch, <- IO.FS.readFile dispatch),
         ("Main.xy", Xylem.Tests.SessionEngine.workers)] (.ok (.bool true))
      Xylem.Tests.SessionEngine.run)
  , ("gameproofs", fun tc => do
      let rules := Xylem.Tests.GameProofs.rules
      let game := Xylem.Tests.GameProofs.xy
      runDifferentialModules tc "game_replay"
        [(rules, <- IO.FS.readFile rules), (game, <- IO.FS.readFile game), ("Main.xy", Xylem.Tests.GameProofs.scenarios)]
        (.ok (.bool true))
      let play := Xylem.Tests.GameProofs.play
      runDifferentialModules tc "game_cadence"
        [(rules, <- IO.FS.readFile rules), (game, <- IO.FS.readFile game), (play, <- IO.FS.readFile play),
         ("Main.xy", Xylem.Tests.GameProofs.timing)] (.ok (.bool true))
      let history := Xylem.Tests.GameProofs.history
      runDifferentialModules tc "game_history"
        [(rules, <- IO.FS.readFile rules), (game, <- IO.FS.readFile game), (history, <- IO.FS.readFile history),
         ("Main.xy", Xylem.Tests.GameProofs.seeking)] (.ok (.bool true))
      Xylem.Tests.GameProofs.run)
  , ("differential", testDifferentialSuite)
  , ("native", testNativeShellAndFfiSuite)
  , ("sqlite", fun _ => testStage9SqliteSuite)
  , ("opus", testStage9OpusFixesSuite)
  , ("probe", testStage9ProbeFixesSuite)
  , ("batch1", testStage9Batch1GapsSuite)
  , ("batch2", fun _ => testStage9Batch2HolGapsSuite)
  , ("batch3", testStage9Batch3GapsSuite)
  , ("round2", fun _ => testRound2BugFixesSuite)
  , ("stdlib", testRound2StdlibSuite)
  , ("prelude", testPreludeAndBuiltinsSuite)
  , ("imports", testImportsAndStdAdditionsSuite)
  , ("tuplecase", testTupleCaseVerificationSuite)
  , ("ownership", testOwnershipSuite)
  , ("updates", testRecordUpdateSuite)
  , ("numbers", testNumberProofsSuite)
  , ("slotmap", testSlotMapLoopsSuite)
  , ("arena", testArenaLoopsSuite)
  , ("identity", testContainerIdentitySuite)
  , ("generics", testGenericProofSuite)
  , ("strict", testStrictLibrarySuite)
  , ("coverage", fun _ => Xylem.Tests.testCoverage)
  , ("proofgate", fun _ => Xylem.Tests.testProofGate)
  , ("holentry", fun tc => do
      for (name, src, result) in ← Xylem.Tests.HolEntry.test do runDifferentialCase tc name src result)
  , ("checksession", fun _ => Xylem.Tests.testCheckSession)
  ]

def main (args : List String) : IO UInt32 := do
  if args == ["--list"] then
    for (name, _) in suites do IO.println name
    return 0
  for a in args do
    if !suites.any (fun (n, _) => n == a) then
      throw <| IO.userError s!"unknown test suite `{a}` (expected one of: {String.intercalate ", " (suites.map Prod.fst)})"
  let tc <- match <- discoverToolchain with
    | .ok tc => pure tc
    | .error err => throw <| IO.userError s!"toolchain discovery failed: {err}"
  for (name, run) in suites do
    if args.isEmpty || args.contains name then
      run tc
  if !args.isEmpty then
    IO.println s!"Selected suites passed: {String.intercalate ", " args} (differential cases run: {<- differentialCasesRun.get})"
    return 0
  IO.println s!"All {suites.length} suites passed (differential cases run: {← differentialCasesRun.get})."
  return 0
