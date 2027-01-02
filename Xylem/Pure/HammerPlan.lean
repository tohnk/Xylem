import Xylem.Pure.Hammer
import Xylem.Pure.SmtExport

namespace Xylem.Pure

open Xylem.Core

/-! Bounded native proof discovery. All search choices are untrusted; even a
    successful plan must reparse and prove the original sequent in Isar. -/

/-- Try premises selected locally or proposed by a solver. Only the kernel's
    independently replayed proof of the original goal counts as a success. -/
def reconstructFromPremiseNames (target : HammerTarget)
    (candDefs : List String) (candThms : List String) : Except String (String × Thm) := do
  let hyps := target.hyps.map Prod.snd
  let validDefs := candDefs.filter (fun dn => (target.theory.findDef dn).isSome)
  let validThms := candThms.filterMap fun n => target.provedThms.find? (·.1 == n)
  let step := HolSteps.prefersSteps target.goal hyps
  let reconstruct (defs : List String) (thms : List (String × Thm)) (stepOnly := false) := do
    if step then
      if let .ok th := tacticArith hyps target.goal then return ("arith", th)
      let attempt := HolSteps.grind target.theory defs (thms.map Prod.snd) hyps target.goal
      if let .ok th := attempt then
        return (formatTacticCall "grind" (defs ++ thms.map Prod.fst), th)
      -- Do not hand an open induction step to iterative recursive unfolding.
      if stepOnly || HolSteps.stringEquation target.goal || (thms.any fun (_, h) => HolSteps.quantifiedEquation h.concl) ||
          HolSteps.hasRecursiveDef target.theory defs || (HolSteps.relational target.goal) then
        throw "could not certify the recursive step"
    reconstructWithPremises target.theory defs thms hyps target.goal
  let (initial, _) <- reconstruct validDefs validThms
  -- Minimize within the successful strategy. Re-running the entire tableau
  -- search for each missing fact is especially costly on quantified equations.
  let stepOnly := step && initial.startsWith "grind"
  -- Minimize first definitions, then lemmas. A failed deletion keeps the last proof.
  let (minDefs, tactic) := validDefs.foldl (fun state n =>
    let trial := state.1.filter (· != n)
    match reconstruct trial validThms stepOnly with
    | .ok (call, _) => (trial, call)
    | .error _ => state) (validDefs, initial)
  let (_, finalTac) := validThms.foldl (fun state item =>
    let trial := state.1.filter (·.1 != item.1)
    match reconstruct minDefs trial stepOnly with
    | .ok (call, _) => (trial, call)
    | .error _ => state) (validThms, tactic)
  -- Check the printed tactic independently: names might resolve differently in Isar.
  let replayed <- replayHammerTactic target finalTac
  return (finalTac, replayed)

namespace HammerPlan

private abbrev Solved := HammerProof × Thm

/-- Head operation and the function producing the array it observes. -/
private def observation? (goal : HolTerm) : Option (String × String) := do
  match (HolSteps.conclusion 32 goal).2 with
  | .eq (.app (.app (.const "Array.get" _) xs) _) _ => return ("Array.get", ← HolSteps.headName? xs)
  | .eq (.app (.const "Array.length" _) xs) _ => return ("Array.length", ← HolSteps.headName? xs)
  | _ => none

/-- A known input size can select a much smaller equation, e.g. the
    singleton law of an imported fold. Only a hint for premise selection. -/
private def lengthHint? : HolTerm → Option Int
  | .forall _ _ p => lengthHint? p
  | .imp p q | .and p q => lengthHint? p <|> lengthHint? q
  | .eq (.app (.const "Array.length" _) _) (.intLit n) => some n
  | _ => none

/-- Equations exposing a builder as a sequence of pushes. Use these at
    the *consumer*, before unfolding the implementation of the builder. -/
private def pushLaws (t : HammerTarget) (builders : List String) : List String :=
  let laws := t.provedThms.filter fun (_, th) =>
    match (HolSteps.conclusion 32 th.concl).2 with
    | .eq lhs (.app (.app (.const "Array.push" _) _) _) =>
      (HolSteps.headName? lhs).any builders.contains
    | _ => false
  (laws.take 3).map Prod.fst

private def boundsFor (t : HammerTarget) (refs : List String) :=
  t.provedThms.filter fun (_, th) =>
    match (HolSteps.conclusion 24 th.concl).2 with
    | .and (.le _ (.matchCtor call ..)) _
    | .and (.le _ call) (.le ..) | .and (.le _ call) (.lt ..)
    | .eq (.app (.const "Array.length" _) call) _ => (HolSteps.headName? call).any refs.contains
    | _ => false

/-- Fuse two operations through a push. E.g. a prefix extension exposes
    a push to a fold. For an observed transition, first take its equation
    returning the requested constructor; the equation may name another
    producer. Do not replace a known output with an unrelated helper. -/
private def pushChain (t : HammerTarget) (lhs rhs : HolTerm) : Option (List String) := do
  let head <- HolSteps.headName? lhs
  let refs := termConstRefsChecked [] 96 t.goal
  guard (refs.contains "Array.push" ||
    (refs.contains "Array.get" && (HolSteps.headName? rhs).any (termConstRefsChecked [] 96 lhs).contains))
  let entries := match rhs with
    | .ctorApp adt ctor .. => t.provedThms.filter fun (_, th) =>
        match (HolSteps.conclusion 24 th.concl).2 with
        | .eq l (.ctorApp ty c ..) => HolSteps.headName? l == some head && ty == adt && c == ctor
        | _ => false
    | _ => []
  guard (entries.length <= 2 && (!entries.isEmpty || !refs.contains "Array.push"))
  let visible := "Array.push" :: refs ++ entries.flatMap (fun (_, h) => HolSteps.conclusionRefs h.concl)
  let laws := t.provedThms.filter fun (_, h) =>
    (HolSteps.conclusionRefs h.concl).contains "Array.push" && (termConstRefsChecked [] 96 h.concl).all visible.contains
  let names := (entries ++ laws).map Prod.fst |>.eraseDups
  guard (names.length >= 2 && names.length <= 5)
  return names

/-- Prefer a published equation for a computed field over inlining its
    producer. An observer may also check a bound computed by a second
    observer; include its update law, but not the builder's implementation. -/
private def projectedUpdate (t : HammerTarget) (lhs : HolTerm) : Option (List String) := do
  let calls := (termConstRefsChecked [] 96 lhs).eraseDups
  guard (calls.contains "Array.push")
  if let .matchCtor x _ [(_, _, .var ..)] _ := lhs then
    let d <- (HolSteps.headName? x).bind t.theory.findDef
    let deps := termConstRefsChecked [] 96 d.body
    let laws := t.provedThms.filter fun (_, th) =>
      match (HolSteps.conclusion 24 th.concl).2 with
      | .eq l _ => (HolSteps.headName? l).any deps.contains && (termConstRefsChecked [] 48 l).contains "Array.push"
      | _ => false
    guard (!laws.isEmpty && !HolSteps.hasRecursiveDef t.theory [d.name])
    return d.name :: (laws.take 3).map Prod.fst
  let reader <- (HolSteps.headName? lhs).bind t.theory.findDef
  let (layout, writer) <- t.provedThms.findSome? fun (n, h) => do
    let .eq (.matchCtor x _ [(_, _, .var ..)] _) _ := (HolSteps.conclusion 24 h.concl).2 | none
    let w <- HolSteps.headName? x
    guard (w != reader.name && calls.contains w && (termConstRefsChecked [] 48 x).contains "Array.push")
    return (n, w)
  let names := (calls ++ termConstRefsChecked [] 96 reader.body).eraseDups.filter fun n =>
    n != writer && (t.theory.findDef n).isSome
  guard (names.length <= 3 && !HolSteps.hasRecursiveDef t.theory names)
  let bounds := t.provedThms.filter fun (_, th) =>
    match (HolSteps.conclusion 24 th.concl).2 with
    | .eq l _ => (HolSteps.headName? l).any (fun n => n != reader.name && names.contains n) &&
        (termConstRefsChecked [] 48 l).contains "Array.push"
    | _ => false
  return names ++ layout :: (bounds.take 2).map Prod.fst

/-- A lookup in a freshly built value can involve two *different* loops:
    one for the builder and one for the lookup. Keep both opaque. Expose
    only their entry points, shared arithmetic and size helpers. -/
private def lookupPlans (t : HammerTarget) (lhs : HolTerm) : List (List String) := Id.run do
  let calls := termConstRefsChecked [] 96 lhs
  let defs := calls.eraseDups.filterMap t.theory.findDef
  if !(2 <= defs.length && defs.length <= 3) || HolSteps.hasRecursiveDef t.theory (defs.map (·.name)) then return []
  let mut plans := []
  -- Repeated producer: the argument may itself be another observation
  -- of the same value. Follow equations for these calls one step further.
  if defs.any (fun d => calls.count d.name > 1) then
    let direct := t.provedThms.filter fun (_, th) =>
      match (HolSteps.conclusion 24 th.concl).2 with
      | .eq l _ =>
        let refs := (termConstRefsChecked [] 48 l).eraseDups
        refs.length > 1 && refs.all calls.contains
      | _ => false
    if direct.length >= 2 && direct.length <= 4 then
      let reach := direct.flatMap fun (_, th) => HolSteps.conclusionRefs th.concl
      let extra := t.provedThms.filter fun (_, th) =>
        match (peelForalls 24 th.concl).2 with
        | .eq l _ => (HolSteps.headName? l).any (fun n => !calls.contains n && reach.contains n) &&
            (termConstRefsChecked [] 48 l).all reach.contains
        | _ => false
      plans := [direct.map Prod.fst ++ (extra.take 4).map Prod.fst]
  if defs.length != 2 then return plans
  let deps := (defs.flatMap fun d => termConstRefsChecked [] 96 d.body).eraseDups.filter fun n => (t.theory.findDef n).isSome
  let (workers, helpers) := deps.partition (fun n => HolSteps.hasRecursiveDef t.theory [n])
  if workers.length < 2 || helpers.length > 2 then return plans
  let laws := t.provedThms.filter fun (_, h) =>
    if let some (_, f) := observation? h.concl then workers.contains f
    else match (HolSteps.conclusion 24 h.concl).2 with
      | .eq l _ => (HolSteps.headName? l).any workers.contains
      | _ => false
  if laws.isEmpty then return plans
  return plans ++ [defs.map (·.name) ++ helpers ++ (laws.take 8).map Prod.fst]

/-- Retain the one-line fast path at every node. Try `exact` before unfolding
    definitions, so a published lemma can stand in for its implementation. -/
private def direct (t : HammerTarget) : Option Solved := do
  let tactic (text : String) : Option Solved := do
    return (.tactic text, <- (replayHammerTactic t text).toOption)
  if t.hyps.any (fun (_, p) => alphaEq 1024 p t.goal) then return <- tactic "assumption"
  if let .eq a b := t.goal then
    if alphaEq 1024 a b then return <- tactic "refl"
  -- For finite fields of a record, first reuse any corresponding laws
  -- of its producers. Unfold only direct nonrecursive helpers otherwise.
  if let some root := HolSteps.finiteProducer? t.goal then
    if let some d := t.theory.findDef root then
      let refs := (termConstRefsChecked [] 96 d.body).eraseDups
      let facts := t.provedThms.filter fun (_, th) => (HolSteps.finiteProducer? th.concl).any refs.contains
      let defs := refs.filter fun n => (t.theory.findDef n).isSome && !HolSteps.hasRecursiveDef t.theory [n]
      let use := if facts.isEmpty then defs.take 6 else (facts.take 4).map Prod.fst
      if let some answer := tactic (formatTacticCall "grind" (root :: use)) then return answer
  -- A numeric field (or length of an array field) can follow from a
  -- helper's range or a loop-length law. Avoid expanding the builder.
  let projection? := match (HolSteps.conclusion 24 t.goal).2 with
    | .and (.le _ (.app (.const "Array.length" _) (.matchCtor call ..))) (.le ..)
    | .and (.le _ (.matchCtor call ..)) _ => HolSteps.headName? call
    | _ => none
  if let some name := projection? then
    if let some d := t.theory.findDef name then
      let ranges := boundsFor t (termConstRefsChecked [] 96 d.body)
      if !ranges.isEmpty then
        if let some answer := tactic (formatTacticCall "grind" (d.name :: (ranges.take 6).map Prod.fst)) then
          return answer
  -- For a result invariant, try the producer and postconditions of its
  -- immediate callees. No need to unfold unrelated recursive functions.
  if let some name := HolSteps.resultRoot? t.goal then
    let defn := t.theory.findDef name
    let refs := name :: (defn.map (fun d => termConstRefsChecked [] 96 d.body)).getD []
    let posts := t.provedThms.filter fun (_, th) => (HolSteps.resultRoot? th.concl).any refs.contains
    let names := (posts.take 4).map Prod.fst
    if !names.isEmpty then
      if let some answer := tactic (formatTacticCall "grind" names) then return answer
    if defn.isSome then
      if let some answer := tactic (formatTacticCall "grind" (name :: names)) then return answer
      let ranges := boundsFor t refs
      if !ranges.isEmpty then
        let deps := names ++ (ranges.take 6).map Prod.fst
        if let some answer := tactic (formatTacticCall "grind" (name :: deps)) then return answer
  -- Match get/length on a wrapper to the same observation on its
  -- immediate callees. This composes sizes of nested builders without
  -- expanding their elements, and reuses proofs of recursive workers.
  if let some (op, name) := observation? t.goal then
    if let some d := t.theory.findDef name then
      if !HolSteps.hasRecursiveDef t.theory [name] then
        let calls := termConstRefsChecked [] 96 d.body
        let laws := t.provedThms.filter fun (_, th) => (observation? th.concl).any fun (o, f) =>
          o == op && calls.contains f
        if !laws.isEmpty then
          if let some answer := tactic (formatTacticCall "grind" (name :: (laws.take 4).map Prod.fst)) then
            return answer
  -- For a thin wrapper around an imported combinator, prefer a law at
  -- the given size or input shape. Only unfold the local callback, not
  -- a state transition already supplied by a premise.
  if let .eq lhs _ := (HolSteps.conclusion 32 t.goal).2 then
    let size := lengthHint? t.goal
    let pushed := (termConstRefsChecked [] 48 lhs).contains "Array.push"
    if size.isSome || pushed then
      if let some d := (HolSteps.headName? lhs).bind t.theory.findDef then
        let refs := (termConstRefsChecked [] 96 d.body).eraseDups
        let ops := refs.filter fun name => t.opaqueSignatures.any (·.name == name)
        if !ops.isEmpty then
          let laws := t.provedThms.filter fun (_, th) =>
            match (HolSteps.conclusion 32 th.concl).2 with
            | .eq l _ => (HolSteps.headName? l).any ops.contains &&
                ((size.isSome && lengthHint? th.concl == size) ||
                 (pushed && (termConstRefsChecked [] 48 l).contains "Array.push"))
            | _ => false
          let defs := d.name :: refs.filter (fun f => (t.theory.findDef f).isSome)
          if !laws.isEmpty && defs.length <= 3 && !HolSteps.hasRecursiveDef t.theory defs then
            if let some answer := tactic (formatTacticCall "grind" (defs ++ (laws.take 3).map Prod.fst)) then return answer
  -- A successful search in a premise can supply the bounds needed by
  -- a consumer (e.g. recombining two string slices). Keep the searched
  -- value opaque and use the corresponding constructor characterization.
  if HolSteps.stringEquation t.goal then
    let (ps, body) := peelImps 8 (peelForalls 16 t.goal).2
    for p in ps do
      let .eq call@(.app ..) (.ctorApp _ ctor ..) := p | continue
      let some head := HolSteps.headName? call | continue
      let laws := t.provedThms.filter fun (_, h) =>
        match (HolSteps.conclusion 32 h.concl).2 with
        | .eq (.eq l (.ctorApp _ c ..)) _ => c == ctor && HolSteps.headName? l == some head
        | _ => false
      let fixed := termConstRefsChecked [] 96 p
      let defs := (termConstRefsChecked [] 96 body).eraseDups.filter fun f =>
        !fixed.contains f && (t.theory.findDef f).isSome
      if !laws.isEmpty && defs.length == 1 && !HolSteps.hasRecursiveDef t.theory defs then
        if let some answer := tactic (formatTacticCall "grind" (defs ++ (laws.take 2).map Prod.fst)) then return answer
  -- Read-after-update laws often return a constructor or observe a
  -- projected field. Try the calls on the left together, adding a
  -- shared helper only if it isn't already named in the premises.
  if let .eq lhs rhs := (HolSteps.conclusion 32 t.goal).2 then
    if let some names := pushChain t lhs rhs then
      if let some answer := tactic (formatTacticCall "grind" names) then return answer
    if let some names := projectedUpdate t lhs then
      if let some answer := tactic (formatTacticCall "grind" names) then return answer
    if rhs matches .ctorApp .. then
      for names in lookupPlans t lhs do
        if let some answer := tactic (formatTacticCall "grind" names) then return answer
    -- Specialize a recursive law at a named constant without stepping the
    -- recursion, or expose just the observer for a guarded projection.
    if let some d := (HolSteps.headName? lhs).bind t.theory.findDef then
      if HolSteps.hasRecursiveDef t.theory [d.name] then
        let constants := (termConstRefsChecked [] 48 lhs).eraseDups.filter fun n =>
          (t.theory.findDef n).any (fun c => c.body matches .intLit _)
        if !constants.isEmpty then
          let laws := t.provedThms.filter fun (_, th) =>
            match (HolSteps.conclusion 24 th.concl).2 with
            | .eq l _ => HolSteps.headName? l == some d.name
            | _ => false
          if !laws.isEmpty then
            if let some answer := tactic (formatTacticCall "grind" (constants ++ (laws.take 3).map Prod.fst)) then return answer
      else if (rhs matches .ctorApp _ _ [] _ | .ite ..) && (d.body matches .ite ..) then
        if let some answer := tactic (formatTacticCall "grind" [d.name]) then return answer
    -- When the result names a continuation and the premises already
    -- describe other calls, expand only the helper(s) absent from the
    -- statement. Inlining either continuation can duplicate case trees.
    if rhs matches .app .. then
      if let some d := (HolSteps.headName? lhs).bind t.theory.findDef then
        let fixed := termConstRefsChecked [] 96 t.goal
        let (seen, missing) := ((termConstRefsChecked [] 96 d.body).eraseDups.filter fun n =>
          (t.theory.findDef n).isSome).partition fixed.contains
        let continuation := (HolSteps.headName? rhs).any (fun n => seen.contains n && HolSteps.hasRecursiveDef t.theory [n])
        if (seen.length >= 2 || continuation) && missing.length == 1 && !HolSteps.hasRecursiveDef t.theory (d.name :: missing) then
          if let some answer := tactic (formatTacticCall "grind" (d.name :: missing)) then return answer
        -- Composition of an entry point with itself: try its checked
        -- equations before unfolding either occurrence or its worker.
        if HolSteps.headName? rhs == some d.name && (termConstRefsChecked [] 96 lhs).count d.name > 1 then
          let laws := t.provedThms.filter fun (_, h) =>
            match (HolSteps.conclusion 32 h.concl).2 with
            | .eq l _ => HolSteps.headName? l == some d.name
            | _ => false
          if !laws.isEmpty && laws.length <= 4 then
            if let some answer := tactic (formatTacticCall "grind" (laws.map Prod.fst)) then return answer
    let projection := lhs matches .app (.app (.const "Array.get" _) (.matchCtor ..)) _
    if projection || (rhs matches .ctorApp ..) then
      let calls := (termConstRefsChecked [] 96 lhs).eraseDups.filterMap t.theory.findDef
      let names := calls.map (·.name)
      -- A single transition producing a tuple or record often just
      -- needs its guard and constructor helper, not all the preceding
      -- transition equations (or induction on the input state).
      if let [d] := calls then
        if !projection then
          let refs := (termConstRefsChecked [] 96 d.body).eraseDups
          -- A premise can expose a composite input to a helper in a
          -- branch, e.g. take applied to the result of an append. Use
          -- equations connecting the helper to that input directly.
          let given := termConstRefsChecked [] 96 t.goal
          let bridges := t.provedThms.filter fun (_, h) =>
            match HolSteps.arrayLhs? h.concl with
            | some call => (HolSteps.headName? call).any fun f =>
                refs.contains f && !given.contains f && (termConstRefsChecked [] 48 call).any given.contains
            | none => false
          if !bridges.isEmpty && bridges.length <= 4 && !HolSteps.hasRecursiveDef t.theory [d.name] then
            if let some answer := tactic (formatTacticCall "grind" (d.name :: bridges.map Prod.fst)) then return answer
          -- A constructor can depend on sizes supplied by an opaque
          -- dependency. Instantiate its closed equations, not the code
          -- calculating the other fields.
          let constantsFor (names : List String) := (t.provedThms.filterMap fun (name, h) => do
            let .eq l (.intLit _) := h.concl | none
            let producer <- HolSteps.headName? l
            guard (names.contains producer)
            return (name, producer)).take 4
          let constants := constantsFor refs
          let helpers := refs.filter fun n => (t.theory.findDef n).isSome
          if !constants.isEmpty && !HolSteps.hasRecursiveDef t.theory [d.name] then
            if let some answer := tactic (formatTacticCall "grind" (d.name :: constants.map Prod.fst)) then return answer
            -- A wrapper can check one closed bound while a constructor
            -- helper uses another (e.g. size and stride). Don't count
            -- producers of the known constants as helpers to unfold.
            if let [helper] := helpers.filter fun n => !constants.any (·.2 == n) then
              if let some h := t.theory.findDef helper then
                if !HolSteps.hasRecursiveDef t.theory [helper] then
                  let laws := constantsFor (refs ++ termConstRefsChecked [] 96 h.body)
                  if let some answer := tactic (formatTacticCall "grind" (d.name :: helper :: laws.map Prod.fst)) then
                    return answer
          if helpers.length <= 2 && !HolSteps.hasRecursiveDef t.theory (d.name :: helpers) then
            if let some answer := tactic (formatTacticCall "grind" (d.name :: helpers)) then return answer
            -- A constructor helper may delegate one field to a separate
            -- classifier. Try one extra definition, not a transitive
            -- closure or a case split on every possible input.
            let nested := (helpers.flatMap fun n =>
              ((t.theory.findDef n).map fun h => termConstRefsChecked [] 96 h.body).getD []).eraseDups
            if let [field] := nested.filter fun n =>
                !given.contains n && !helpers.contains n && (t.theory.findDef n).isSome then
              if !HolSteps.hasRecursiveDef t.theory [field] then
                if let some answer := tactic (formatTacticCall "grind" (d.name :: field :: helpers)) then return answer
      if (calls.length == 2 || (projection && calls.length == 1)) && !HolSteps.hasRecursiveDef t.theory names then
        if let [reader, writer] := calls then
          let layouts := pushLaws t [writer.name]
          if !layouts.isEmpty then
            if let some answer := tactic (formatTacticCall "grind" (reader.name :: layouts)) then return answer
        let shared := match calls with
          | [f, g] =>
            let refs := termConstRefsChecked [] 96 g.body
            let named := termConstRefsChecked [] 96 t.goal
            (termConstRefsChecked [] 96 f.body).eraseDups.filter fun n =>
              refs.contains n && !named.contains n && (t.theory.findDef n).isSome && !HolSteps.hasRecursiveDef t.theory [n]
          | _ => []
        let defs := if shared.length == 1 then names ++ shared else names
        if let some answer := tactic (formatTacticCall "grind" defs) then return answer
  -- Extensional equality of composite arrays: try the length and read
  -- laws of the visible producers together before unfolding any builder.
  -- A split/rejoin can need *both* sets of laws, even for a primitive root.
  if (HolSteps.arrayLhs? t.goal).isSome then
    let refs := termConstRefsChecked [] 96 (HolSteps.conclusion 32 t.goal).2
    let laws := t.provedThms.filter fun (_, th) => (observation? th.concl).any fun (_, f) => refs.contains f
    if !laws.isEmpty && laws.length <= 6 then
      if let some answer := tactic (formatTacticCall "grind" (laws.map Prod.fst)) then return answer
  -- A symbolic case tree producing a sequence is expensive to compare
  -- extensionally with an opaque call. Try its defining equation first.
  if let some lhs := HolSteps.arrayLhs? t.goal then
    if let some n := HolSteps.headName? lhs then
      if (t.theory.findDef n).isSome then
        if let .eq _ rhs := (HolSteps.conclusion 32 t.goal).2 then
          if (findFirstIteCond 48 rhs).isSome then
            if let some answer := tactic (formatTacticCall "grind" [n]) then return answer
  if let .ok (call, th) := reconstructFromPremiseNames t [] [] then return (.tactic call, th)
  let hyps := t.hyps.map Prod.snd
  let step := HolSteps.prefersSteps t.goal hyps
  let (defs, thms) := selectPremises t.theory t.provedThms hyps t.goal 8 (if step then t.provedThms.length else 8)
  guard (!defs.isEmpty || !thms.isEmpty)
  for (name, _) in thms.take 8 do
    if let some answer := tactic ("exact " ++ name) then return answer
  -- Try just the head of a guarded computation law. For f x = (case ...)
  -- expanding every helper and specializing unrelated safety lemmas can
  -- swamp a proof that only needs f. Retain the fast path for aliases.
  let body := (HolSteps.conclusion 32 t.goal).2
  -- The bounded value can come from a tuple in a premise, not a
  -- function in the conclusion: f x = (s, n) → lo ≤ n ∧ n ≤ hi.
  -- Expose a single nonrecursive producer before specializing every
  -- equation that mentions f. Replay the ordinary grind tactic.
  if body matches .and (.le ..) (.le ..) then
    let roots := termConstRefsChecked [] 96 t.goal
    if let [d] := defs.filter (fun d => roots.contains d.name) then
      let calls := (termConstRefsChecked [] 96 d.body).eraseDups.filter (fun n => (t.theory.findDef n).isSome)
      if let [child] := calls then
        if !HolSteps.hasRecursiveDef t.theory [d.name, child] then
          if let some answer := tactic (formatTacticCall "grind" [d.name, child]) then return answer
  let head? := match body with
    | .eq lhs@(.app ..) _ => HolSteps.headName? lhs
    | .and (.le _ x) _ | .not x => HolSteps.headName? x
    | _ => HolSteps.headName? body
  if let some name := head? then
    let equation := match body with
      | .eq _ (.ctorApp ..) => step
      | .eq _ rhs => step && (termConstRefsChecked [] 128 rhs).contains name
      | _ => false
    if (t.theory.findDef name).isSome && (equation || !HolSteps.hasRecursiveDef t.theory [name]) then
      if let some answer := tactic (formatTacticCall "grind" [name]) then return answer
    if step && (t.theory.findDef name).isSome then
      -- Guard hypotheses may mention a large recursive search. For a law
      -- identifying two entry points, leave the search opaque on both sides.
      if let .eq _ rhs@(.app ..) := body then
        if let some other := HolSteps.headName? rhs then
          if other != name && (t.theory.findDef other).isSome && !HolSteps.hasRecursiveDef t.theory [name, other] then
            if let some answer := tactic (formatTacticCall "grind" [name, other]) then return answer
      -- Look through an outer data constructor too. A field can be built
      -- by a repeated write even though the goal isn't itself an array.
      if let .eq _ rhs@(.ctorApp ..) := body then
        let refs := termConstRefsChecked [] 96 rhs
        let repeated := thms.filter fun (_, h) =>
          match HolSteps.arrayLhs? h.concl with
          | some lhs => (HolSteps.headName? lhs).any fun head =>
            refs.contains head && (termConstRefsChecked [] 96 lhs).count head > 1
          | none => false
        if !repeated.isEmpty then
          if let .ok (call, th) := reconstructFromPremiseNames t [name] ((repeated.take 3).map Prod.fst) then
            return (.tactic call, th)
  if step then
    -- Keep loop definitions out of the rewrite set when a proved summary
    -- already suffices. Otherwise unfold only the calls present in the goal.
    let roots := collectHolTermSymbols 128 t.goal []
    let visible := defs.filter (fun d => roots.contains d.name)
    -- With an induction hypothesis, step the recursive worker alone
    -- before unfolding the helpers inside a per-element observation.
    -- Otherwise even a simple map expands both sides of the step.
    if !hyps.isEmpty && visible.length > 1 then
      let workers := visible.filter fun d => HolSteps.hasRecursiveDef t.theory [d.name]
      if workers.length == 1 then
        if let some answer := tactic (formatTacticCall "grind" (workers.map (·.name))) then return answer
    -- Step just the head of a fold equation (or its entry wrapper).
    -- Expanding the operator as well can duplicate the continuation in
    -- every branch. Prefer checked equations about the worker itself.
    if let .eq lhs _ := (HolSteps.conclusion 32 t.goal).2 then
      if let some root := HolSteps.headName? lhs then
        if let some d := visible.find? (·.name == root) then
          let workers := (termConstRefsChecked [] 96 d.body).filter fun n => HolSteps.hasRecursiveDef t.theory [n]
          if visible.length > 1 then
            let summaries := if workers.isEmpty then [] else thms.filter fun (_, h) =>
              match (HolSteps.conclusion 32 h.concl).2 with
              | .eq l _ => (HolSteps.headName? l).any workers.contains
              | _ => false
            if let .ok (call, th) := reconstructFromPremiseNames t [root] ((summaries.take 4).map Prod.fst) then
              return (.tactic call, th)
    -- A computation equation can be just one recursive unfolding. Try it
    -- before supplying unrelated laws about the same function.
    if !visible.isEmpty && ((HolSteps.arrayLhs? t.goal).isSome || !hyps.isEmpty) then
      if let .ok (call, th) := reconstructFromPremiseNames t (visible.map (·.name)) [] then
        return (.tactic call, th)
    let relevant := visible.foldl (fun acc d => collectHolTermSymbols 128 d.body acc) roots
    -- Observers composed with updates can share a nonrecursive index or
    -- validity check which appears only in their bodies. Unfold that one
    -- layer before enumerating combinations of conditional rewrite laws.
    if !visible.isEmpty && !visible.any (fun d => HolSteps.hasRecursiveDef t.theory [d.name]) then
      let helpers := relevant.filter fun n => !roots.contains n && (t.theory.findDef n).isSome &&
        !HolSteps.hasRecursiveDef t.theory [n]
      if helpers.length == 1 then
        if let some answer := tactic (formatTacticCall "grind" (visible.map (·.name) ++ helpers)) then return answer
    -- Filter *before* taking eight facts. In strict mode, dozens of VCs
    -- about primitive operations (pop, length, etc.) may otherwise crowd
    -- out the summaries we need. Opaque imported operations count too.
    let ops := relevant.filter fun n =>
      (t.theory.findDef n).isSome || t.opaqueSignatures.any (·.name == n)
    let candidates := thms.filter fun (_, th) =>
      ops.isEmpty || (termConstRefsChecked [] 128 th.concl).any ops.contains
    -- For f (g x), thin wrappers may expose f' (g' x). Try the equation
    -- for that *composition* before rewriting g' in isolation: the latter
    -- can destroy the match and expand a whole sequence of operations.
    if visible.length >= 2 then
      let inner := ops.filter fun n => !roots.contains n
      let composed := candidates.filter fun (_, th) =>
        match (HolSteps.conclusion 32 th.concl).2 with
        | .eq lhs _ => (HolSteps.headName? lhs).any fun head =>
            inner.contains head && (termConstRefsChecked [] 96 lhs).any fun n => n != head && inner.contains n
        | _ => false
      if !composed.isEmpty then
        let names := (composed.take 4).map Prod.fst
        if let .ok (call, th) := reconstructFromPremiseNames t (visible.map (·.name)) names then
          return (.tactic call, th)
    -- A result summary can expose a new branch test that occurs in
    -- neither the goal nor the wrapper. Include the test's own equations.
    let tests := candidates.flatMap fun (_, th) =>
      let body := (HolSteps.conclusion 32 th.concl).2
      match body with
      | .eq lhs (.ite c _ _) =>
        if (HolSteps.headName? lhs).any roots.contains then
          (termConstRefsChecked [] 48 c).filter fun n => !relevant.contains n
        else []
      | _ => []
    let guardLaws := thms.filter fun (_, th) =>
      match (peelForalls 24 th.concl).2 with
      | .eq lhs _ => (HolSteps.headName? lhs).any tests.contains
      | _ => false
    -- Array equations can introduce new primitives (e.g. concatenation)
    -- whose own equations mention no user function. Follow one such link,
    -- selecting by the rewrite side, not just shared bounds or types.
    let equations := if (HolSteps.arrayLhs? t.goal).isNone then [] else
      let reachable := candidates.foldl (fun acc (_, th) =>
        if (HolSteps.arrayLhs? th.concl).isSome then collectHolTermSymbols 128 th.concl acc else acc) relevant
      thms.filter fun (_, th) => (HolSteps.arrayLhs? th.concl).any fun lhs =>
        let triggers := termConstRefsChecked [] 128 lhs
        !triggers.isEmpty && triggers.all reachable.contains
    -- An invariant can also imply a property of a *plain* array: no
    -- defined function occurs in the implication. Reserve a slot for
    -- the closest such result when proving a relational loop step.
    let bridges := if ops.isEmpty || !HolSteps.relational t.goal || hyps.isEmpty then [] else
      let plain := thms.filter fun (_, th) => HolSteps.relational th.concl &&
        (collectHolTermSymbols 128 th.concl []).all roots.contains &&
        !(termConstRefsChecked [] 128 th.concl).any ops.contains
      ((sortByScoreDesc <| plain.map fun item => (HolSteps.conclusionRefs item.2.concl |>.length, item)).take 1).map Prod.snd
    -- A direct equation about a nested call can expose a composition law
    -- before any of the implementations need unfolding. Prefer such rewrites
    -- to facts mentioning only symbols *inside* these implementations.
    let directRules := candidates.filter fun (_, th) =>
      match (peelForalls 24 th.concl).2 with
      | .eq lhs _ => (HolSteps.headName? lhs).any roots.contains
      | _ => false
    -- Two projections may expose a common cut. Select its range lemma
    -- from the right sides of their equations before unfolding the calls.
    if directRules.length >= 2 && HolSteps.stringEquation t.goal then
      let deps := directRules.flatMap fun (_, th) => HolSteps.conclusionRefs th.concl
      let ranges := thms.filter fun (_, th) =>
        match (HolSteps.conclusion 32 th.concl).2 with
        | .and (.le _ x) _ => (HolSteps.headName? x).any deps.contains
        | _ => false
      if !ranges.isEmpty then
        let focused := ((directRules.take 4 ++ ranges.take 4).map Prod.fst).eraseDups
        if let .ok (call, th) := reconstructFromPremiseNames t [] focused then return (.tactic call, th)
    let rules := ((equations ++ bridges ++ guardLaws ++ directRules ++ candidates).map Prod.fst).eraseDups.take 8
    if !rules.isEmpty then
      if let .ok (call, th) := reconstructFromPremiseNames t [] rules then return (.tactic call, th)
    -- A wrapper equation may mention its worker on the right. Unfold
    -- just the nonrecursive entry points and keep worker summaries intact,
    -- rather than stepping into both sides of an undecided branch.
    let (workers, wrappers) := visible.partition fun d => (termConstRefsChecked [] 128 d.body).contains d.name
    if !workers.isEmpty && !wrappers.isEmpty then
      let summaries := candidates.filter fun (_, th) =>
        match (HolSteps.conclusion 32 th.concl).2 with
        | .eq lhs _ => (HolSteps.headName? lhs).any fun name => workers.any (·.name == name)
        | _ => false
      if !summaries.isEmpty then
        if let .ok (call, th) := reconstructFromPremiseNames t (wrappers.map (·.name)) (summaries.take 8 |>.map Prod.fst) then
          return (.tactic call, th)
    let (call, th) <- (reconstructFromPremiseNames t (visible.map (·.name)) rules).toOption
    return (.tactic call, th)
  let (call, th) <- (reconstructFromPremiseNames t (defs.map (·.name)) (thms.map Prod.fst)).toOption
  return (.tactic call, th)

-- State lives *outside* the option: even a failed alternative spends its nodes.
private abbrev Search := OptionT (StateM Nat)

private structure Focus where
  target : HammerTarget
  unfolded : List String := []
  applied : List String := []
  splitHyps : List String := []

private abbrev Next := Focus -> Search HammerProof

private def need (x : Option α) : Search α := OptionT.mk (pure x)

private def tryEach (xs : List α) (f : α -> Search Solved) : Search Solved :=
  match xs with
  | [] => failure
  | x :: rest => f x <|> tryEach rest f

/-- Check the composed block, not merely each child. Failed syntax, unexpected
    captures or missing preconditions can then backtrack like any other miss. -/
private def block (t : HammerTarget) (steps : String) : Search Solved := do
  let proof := HammerProof.steps steps
  let th <- need (replayHammerProof t proof.render).toOption
  return (proof, th)

private def namesInUse (t : HammerTarget) : List String :=
  (t.goal :: t.hyps.map Prod.snd).flatMap (freeVarNames 1024) ++ t.hyps.map Prod.fst ++
    t.provedThms.map Prod.fst ++ t.theory.defs.map (·.name)

private def introduce (s : Focus) (next : Next) : Search Solved := do
  let t := s.target
  let (head, child) <- match t.goal with
    | .forall v ty body => do
      let n := freshAvoid v (namesInUse t)
      let g <- need (substTermChecked 1024 v (.var n ty) body).toOption
      pure (s!"fix {n} : {ty.render}", { t with goal := g })
    | .imp p q => do
      let h := freshAvoid "h" (namesInUse t)
      pure (s!"assume {h} : {p.render}", { t with goal := q, hyps := t.hyps ++ [(h, p)] })
    | _ => failure
  let proof <- next { s with target := child }
  block t (head ++ "\n" ++ proof.asSteps child.goal)

private def branch (label : String) (child : HammerTarget) (proof : HammerProof) (beforeCase : Bool) : String :=
  let text := match proof with
    | .tactic _ => " " ++ proof.render
    | .steps _ => "\n" ++ indentProof (proof.asSteps child.goal beforeCase)
  indentProof s!"case {label} =>{text}"

private def fields (adtTy : HolTy) (tys : List HolTy) (avoid : List String) : List (String × HolTy) :=
  let recursive := (tys.filter (· == adtTy)).length
  let step := fun (acc : List (String × HolTy)) ty =>
    let base := if ty == adtTy then
        if recursive != 2 then "child" else if acc.any (·.2 == adtTy) then "right" else "left"
      else if ty == .int then "n" else "value"
    let n := freshAvoid base (avoid ++ acc.map Prod.fst)
    acc ++ [(n, ty)]
  tys.foldl step []

/-- The same rule covers enumeration, payload constructors and structural
    induction. Only instantiate *visible* constructors at the subject's types. -/
private def inductionOn (s : Focus) (next : Next) (v : String) (ty : HolTy) (body : HolTerm) : Search Solved := do
  let t := s.target
  let .adt name args := ty | failure
  let adt <- need (t.theory.findAdt name)
  guard (!adt.ctors.isEmpty && adt.ctors.length <= 32 && adt.typeParams.length == args.length)
  guard (adt.ctors.length <= (← get))
  guard ((freeVarNames 1024 body).contains v && !t.hyps.any (fun (_, p) => (freeVarNames 1024 p).contains v))
  let avoid := v :: namesInUse t ++ (peelForalls 32 body).1.map Prod.fst
  let arms <- adt.ctors.zipIdx.mapM fun (ctor, i) => do
    let tys <- need (ctor.fieldTys.mapM (substHolTyChecked 64 (adt.typeParams.zip args))).toOption
    guard (tys.length <= 16)
    let params := fields ty tys avoid
    let (goal, ihs) <- need (inductionCaseGoal v name args body ctor.name params).toOption
    let child := { t with goal, hyps := t.hyps ++ ihs }
    let proof <- next { s with target := child }
    let binders := String.join (params.map fun (n, fieldTy) => s!" ({n} : {fieldTy.render})")
    return branch (ctor.name ++ binders) child proof (i + 1 < adt.ctors.length)
  block t (String.intercalate "\n" (s!"induction {v}" :: arms))

/-- Keep any variables quantified *after* the lower bound generalized. This
    lets the step use its IH with different data, not just a smaller counter. -/
private def strongInduction (s : Focus) (next : Next) : Search Solved := do
  let t := s.target
  let .forall v .int (.imp (.le base (.var w .int)) body) := t.goal | failure
  guard (v == w && (freeVarNames 1024 body).contains v)
  let ih := freshAvoid "ih" (v :: namesInUse t)
  let hyps <- need (intInductionStep v ih base body t.hyps).toOption
  let proof <- next { s with target := { t with goal := body, hyps } }
  block t (s!"induct_int {v} >= {base.render} with {ih} =>\n" ++ indentProof (proof.asSteps body))

/-- A refutation may name exactly the right facts but omit the constructor
    split. Try just the outer datatype (at most eight branches), using only
    those names for one-tactic leaves. `inductionOn` checks the entire block
    in the original context; this does not rerun general native search. -/
def reconstructByConstructors (target : HammerTarget) (defs thms : List String) :
    Option (HammerProof × Thm) := do
  let .forall v ty@(.adt ..) body := target.goal | none
  guard (!defs.isEmpty || !thms.isEmpty)
  let leaf : Next := fun child => do
    let (tac, _) <- need (reconstructFromPremiseNames child.target defs thms).toOption
    return .tactic tac
  ((inductionOn { target } leaf v ty body).run.run 8).1

private def splitVars (s : Focus) (next : Next) : Search Solved := do
  let t := s.target
  let vars <- need (freeVarTypesChecked 1024 t.goal).toOption
  tryEach vars fun (v, ty) => do
    match ty with
    | .adt .. => inductionOn s next v ty t.goal
    | .bool =>
      let cond := HolTerm.var v .bool
      guard (!t.hyps.any (fun (_, h) => alphaEq 1024 cond h || alphaEq 1024 (.not cond) h))
      let pos := { t with hyps := t.hyps ++ [("_caseT", cond)] }
      let neg := { t with hyps := t.hyps ++ [("_caseF", .not cond)] }
      let yes <- next { s with target := pos }
      let no <- next { s with target := neg }
      block t (String.intercalate "\n" [s!"cases {v}", branch "True" pos yes true, branch "False" neg no false])
    | _ => failure

private def splitOr (s : Focus) (next : Next) : Search Solved := do
  let t := s.target
  tryEach t.hyps fun (name, prop) => do
    let .or p q := prop | failure
    guard (!s.splitHyps.contains name)
    let used := namesInUse t
    let l := freshAvoid "hLeft" used
    let r := freshAvoid "hRight" used
    let left := { t with hyps := t.hyps ++ [(l, p)] }
    let right := { t with hyps := t.hyps ++ [(r, q)] }
    let path := { s with splitHyps := name :: s.splitHyps }
    let a <- next { path with target := left }
    let b <- next { path with target := right }
    block t (String.intercalate "\n" [s!"cases_or {name}", branch ("Left " ++ l) left a true,
      branch ("Right " ++ r) right b false])

/-- Prove separate facts with independent plans, then use the original Isar
    `have` / `by arith` steps to combine them propositionally. -/
private def facts (s : Focus) (next : Next) (props : List HolTerm) : Search String := do
  let t := s.target
  let avoid := namesInUse t
  let parts <- props.zipIdx.mapM fun (p, i) => do
    let name := freshAvoid s!"fact{i+1}" avoid
    let proof <- next { s with target := { t with goal := p } }
    let sep := if proof matches .tactic _ then " " else "\n"
    return s!"have {name} : {p.render}{sep}{proof.render}\n"
  return String.join parts

private def conjunction (s : Focus) (next : Next) : Search Solved := do
  let .and p q := s.target.goal | failure
  block s.target ((<- facts s next [p, q]) ++ "by arith")

/-- Work backwards from a selected `forall xs. P -> ... -> G`. Only consider
    instances determined by G. Every antecedent needs an independent proof. -/
private def applyLemma (s : Focus) (next : Next) : Search Solved := do
  let t := s.target
  let (_, lemmas) := selectPremises t.theory t.provedThms (t.hyps.map Prod.snd) t.goal 8 8
  tryEach lemmas fun (name, th) => do
    guard (!s.applied.contains name)
    let (vs, body) := peelForalls 8 th.concl
    let (ps, goal) := peelImps 4 body
    guard (!ps.isEmpty)
    let env <- need (matchHolTerm 256 vs goal t.goal [])
    let inst <- need (instForallThm th vs env).toOption
    let (guards, concl) := peelImps 4 inst.concl
    guard (alphaEq 1024 concl t.goal && !guards.any (alphaEq 1024 t.goal))
    let steps <- facts { s with applied := name :: s.applied } next guards
    block t (steps ++ s!"by simp [{name}]")

private def unfoldOne (s : Focus) (next : Next) : Search Solved := do
  let t := s.target
  let defs := (collectHolTermSymbols 128 t.goal []).filter fun n =>
    !s.unfolded.contains n && (t.theory.findDef n).isSome
  -- Prefer exposing a forwarding call before expanding a recursive worker.
  let (aliases, rest) := defs.partition fun name => (t.theory.findDef name).any fun d =>
    (HolSteps.headName? d.body).any fun f => f != name && (t.theory.findDef f).isSome
  tryEach ((aliases ++ rest).take 4) fun name => do
    let (expanded, _) <- need (unfoldTermWithProof 32 t.theory [name] t.goal).toOption
    let (goal, _) <- need (reduceTermWithProof 32 t.theory expanded).toOption
    guard (!alphaEq 1024 goal t.goal)
    let proof <- next { s with target := { t with goal }, unfolded := name :: s.unfolded }
    block t (s!"unfold {name}\n" ++ proof.asSteps goal)

/-- A one-tactic branch still spends a search node. `block` checks the
    entire proposed induction, including the instantiated tactic. -/
private def grindLeaf (names : List String) : Next := fun _ => do
  let remaining <- get
  guard (remaining > 0)
  set (remaining - 1)
  pure (.tactic (formatTacticCall "grind" names))

/-- A builder's induction invariant may name its seed as `fold init empty`
    rather than `init`. If a read law has that extra producer, use a proved
    identity for it *backwards*, only in the builder argument. Pick bindings
    only when the goal supplies a single variable of each required type.
    Both the intermediate read and its use must replay in the original goal. -/
private def seededRead (s : Focus) : Search Solved := do
  let t := s.target
  let some ("Array.get", worker) := observation? t.goal | failure
  let (vs, p) := peelForalls 16 t.goal
  let ([guardTerm], .eq lhs rhs) := peelImps 2 p | failure
  let producer <- need (HolSteps.headName? rhs)
  guard (!(termConstRefsChecked [] 96 lhs).contains producer)
  let (read, _) <- need (t.provedThms.find? fun (_, h) =>
    observation? h.concl == some ("Array.get", worker) && match (HolSteps.conclusion 24 h.concl).2 with
    | .eq l _ => (termConstRefsChecked [] 96 l).contains producer
    | _ => false)
  let (identity, arg, value) <- need (t.provedThms.findSome? fun (n, h) => do
    let (bs, .eq call (.var _ _)) := peelForalls 8 h.concl | none
    guard (HolSteps.headName? call == some producer)
    let env <- bs.mapM fun (b, ty) => do
      let [(v, _)] := vs.filter (·.2 == ty) | none
      return (b, HolTerm.var v ty)
    let .eq x (.var a _) := (← (instForallThm h bs env).toOption).concl | none
    return (n, a, x))
  let expanded <- need (substTermChecked 96 arg value lhs).toOption
  guard (!alphaEq 256 expanded lhs)
  let readProof <- grindLeaf [read] s
  let useProof <- grindLeaf [identity] s
  let used := namesInUse t ++ vs.map Prod.fst
  let fixes := String.join (vs.map fun (v, ty) => s!"fix {v} : {ty.render}\n")
  let steps := s!"assume {freshAvoid "h" used} : {guardTerm.render}\n" ++
    s!"have {freshAvoid "step" used} : {(HolTerm.eq expanded rhs).render} {readProof.render}\n{useProof.render}"
  block t (fixes ++ steps)

/-- For an array built from a record's fields, expose the record before
    applying layout equations. Otherwise none of the pushes are visible. -/
private def recordLength (s : Focus) : Search Solved := do
  let t := s.target
  let .forall v ty@(.adt n _) body := t.goal | failure
  let .eq (.app (.const "Array.length" _) (.app (.const producer _) (.var w _))) _ := body | failure
  guard (v == w && (t.theory.findAdt n).any (·.ctors.length == 1))
  let d <- need (t.theory.findDef producer)
  let laws := pushLaws t (termConstRefsChecked [] 96 d.body)
  guard (!laws.isEmpty && !HolSteps.hasRecursiveDef t.theory [producer])
  inductionOn s (grindLeaf (producer :: laws)) v ty body

/-- A recursive scan can delegate *both* building its accumulator and
    computing a step size. Try just the helper's push law and integer
    equations for direct callees. Other facts about the scan (including earlier
    induction results) can be very costly to instantiate here. -/
private def builderStep (s : Focus) : Search Solved := do
  let t := s.target
  let induct := t.goal matches .forall _ .int (.imp (.le _ (.var _ .int)) _)
  let refs := (HolSteps.conclusionRefs t.goal).eraseDups
  guard (induct || refs.contains "Array.push")
  let [name] := refs.filter (fun n => HolSteps.hasRecursiveDef t.theory [n]) | failure
  -- A base case doesn't take a step and usually needs no size law.
  if !induct then
    let .eq _ rhs := (HolSteps.conclusion 24 t.goal).2 | failure
    guard (HolSteps.headName? rhs == some name)
  let d <- need (t.theory.findDef name)
  let deps := (termConstRefsChecked [] 96 d.body).filter (· != name)
  let pushes := pushLaws t deps
  guard (!pushes.isEmpty)
  let equations := t.provedThms.filter fun (_, h) =>
    match (peelForalls 24 h.concl).2 with
    | .eq l _ => (HolSteps.headName? l).any deps.contains && holTermTy? 64 l == some .int
    | _ => false
  guard (!equations.isEmpty && equations.length <= 3)
  let names := name :: pushes ++ equations.map Prod.fst
  if induct then return <- strongInduction s (grindLeaf names)
  let tactic := formatTacticCall "grind" names
  return (.tactic tactic, <- need (replayHammerTactic t tactic).toOption)

/-- A pointwise observation of a recursive builder or a comparison
    involving its output may only need the array laws of a *different*
    helper at the base case. Keep the recursive step to one unfolding. -/
private def arrayInduction (s : Focus) : Search Solved := do
  let t := s.target
  let .forall v .int (.imp (.le _ (.var _ .int)) body) := t.goal | failure
  let .eq lhs _ := (HolSteps.conclusion 32 body).2 | failure
  let refs := (termConstRefsChecked [] 96 lhs).eraseDups
  let [name] := refs.filter (fun n => HolSteps.hasRecursiveDef t.theory [n]) | failure
  guard ((freeVarNames 128 lhs).contains v)
  let worker <- need (t.theory.findDef name)
  let deps := (termConstRefsChecked [] 96 worker.body).filter (· != name)
  -- An accumulator may be the result of processing a prefix. Look for
  -- an equation extending that same result through a direct helper call,
  -- rather than expanding the result function in every induction branch.
  if let .eq _ rhs := (HolSteps.conclusion 32 body).2 then
    let shared := (termConstRefsChecked [] 96 rhs).filter fun n => n != name && refs.contains n
    let steps := t.provedThms.filter fun (_, h) =>
      match (HolSteps.conclusion 32 h.concl).2 with
      | .eq l r => (HolSteps.headName? l).any deps.contains && (HolSteps.headName? r).any fun f =>
          shared.contains f && (termConstRefsChecked [] 64 l).contains f
      | _ => false
    if !steps.isEmpty && steps.length <= 3 then
      if let some done <- optional (strongInduction s (grindLeaf (name :: steps.map Prod.fst))) then return done
  -- Extending a fold with a push introduces one extra worker call
  -- in the base case. Try its identity-on-accumulator law first.
  if refs.contains "Array.push" then
    let bases := t.provedThms.filter fun (_, h) =>
      match (HolSteps.conclusion 32 h.concl).2 with
      | .eq l (.var ..) => HolSteps.headName? l == some name
      | _ => false
    if !bases.isEmpty && bases.length <= 3 then
      if let some done <- optional (strongInduction s (grindLeaf (name :: bases.map Prod.fst))) then return done
  let directRead := (observation? body) == some ("Array.get", name)
  if directRead then
    if let some done <- optional (strongInduction s (grindLeaf [name])) then return done
    let pushes := pushLaws t deps
    if !pushes.isEmpty then
      if let some done <- optional (strongInduction s (grindLeaf (name :: pushes))) then return done
  let read := refs.contains "Array.get" || (HolSteps.arrayLhs? body).isSome
  guard (read || refs.contains "Array.length")
  let hints := t.provedThms.filter fun (_, h) => (observation? h.concl).any fun (op, helper) =>
    (op == "Array.length" || read) && deps.contains helper
  guard (!hints.isEmpty)
  strongInduction s (grindLeaf (name :: (hints.take 4).map Prod.fst))

/-- In a range proof for a recursive result, keep the recursion visible
    to induction. Use bounds on its immediate callees for individual steps. -/
private def projectedInduction (s : Focus) : Search Solved := do
  let t := s.target
  let .forall v .int (.imp (.le _ (.var _ .int)) body) := t.goal | failure
  let .and (.le _ (.matchCtor call ..)) _ := (HolSteps.conclusion 32 body).2 | failure
  let d <- need ((HolSteps.headName? call).bind t.theory.findDef)
  guard (HolSteps.hasRecursiveDef t.theory [d.name] && (freeVarNames 96 call).contains v)
  let ranges := boundsFor t (termConstRefsChecked [] 96 d.body)
  strongInduction s (grindLeaf (d.name :: (ranges.take 4).map Prod.fst))

/-- A loop splitting a concatenated input can expose both a suffix
    equation for the worker and a first-step equation for its wrapper.
    Try those together before unfolding the wrapper under the IH. -/
private def splitInduction (s : Focus) : Search Solved := do
  let t := s.target
  let .forall v .int (.imp (.le _ (.var _ .int)) body) := t.goal | failure
  let .eq lhs rhs := (HolSteps.conclusion 32 body).2 | failure
  let some left := HolSteps.headName? lhs | failure
  let some right := HolSteps.headName? rhs | failure
  guard (left != right && (freeVarNames 128 lhs).contains v)
  -- If the worker is on the right, the first chunk can finish without
  -- taking a step. Use the entry equation and bounds on the step size.
  if (termConstRefsChecked [] 96 lhs).contains right && HolSteps.hasRecursiveDef t.theory [right] then
    let d <- need (t.theory.findDef right)
    let helpers := termConstRefsChecked [] 96 d.body
    let laws := t.provedThms.filter fun (_, h) =>
      match (HolSteps.conclusion 32 h.concl).2 with
      | .eq l r => HolSteps.headName? l == some left && HolSteps.headName? r == some right
      | .and (.le _ f) (.le ..) => (HolSteps.headName? f).any helpers.contains
      | _ => false
    guard (!laws.isEmpty)
    return <- strongInduction s (grindLeaf (right :: (laws.take 4).map Prod.fst))
  guard ((termConstRefsChecked [] 96 rhs).contains left && HolSteps.hasRecursiveDef t.theory [left])
  let deps := termConstRefsChecked [] 96 lhs
  let laws := t.provedThms.filter fun (_, h) =>
    match (HolSteps.conclusion 32 h.concl).2 with
    | .eq l (.ite ..) => HolSteps.headName? l == some right
    | .eq l _ => HolSteps.headName? l == some left && (termConstRefsChecked [] 96 l).all deps.contains
    | _ => false
  guard (!laws.isEmpty)
  strongInduction s (grindLeaf (left :: (laws.take 4).map Prod.fst))

private def search : Nat -> Focus -> Search Solved
  | 0, _ => failure
  | depth + 1, s => do
    let remaining <- get
    guard (remaining > 0)
    set (remaining - 1)
    let t := s.target
    if depth > 0 && remaining > 1 then
      if let some done <- optional (seededRead s) then return done
      if let some done <- optional (recordLength s) then return done
      if let some done <- optional (builderStep s) then return done
      if let some done <- optional (arrayInduction s) then return done
      if let some done <- optional (projectedInduction s) then return done
      if let some done <- optional (splitInduction s) then return done
    if let some done := direct t then return done
    guard (depth > 0 && remaining > 1)
    let next : Next := fun child => Prod.fst <$> search depth child
    -- Split while antecedents mentioning the subject are still part of the
    -- motive. After `assume`, generalizing that subject would be invalid.
    let onBinder := match t.goal with
      | .forall v ty@(.adt ..) body => inductionOn s next v ty body
      | .forall _ .int _ => strongInduction s next
      | _ => failure
    onBinder <|> introduce s next <|> splitOr s next <|> splitVars s next <|>
      conjunction s next <|> applyLemma s next <|> unfoldOne s next

end HammerPlan

/-- Deterministic native search. Limits bound the whole tree, not each arm.
    The shell additionally enforces the shared wall-clock deadline. -/
def planHammerProof (target : HammerTarget) (maxDepth := 10) (maxGoals := 64) : Option (HammerProof × Thm) :=
  ((HammerPlan.search maxDepth { target }).run.run maxGoals).1

end Xylem.Pure
