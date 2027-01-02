import Xylem.Core.TypeCheck

namespace Xylem.Core

/-!
Totality Checker for Layers 1 (`core`), 2 (`format`), and non-`partial` Layer 3 (`shell`) functions
(SPEC.md Section 5.2).
Written in proof-friendly pure recursive style (zero `Id.run`, zero `let mut`, zero `partial`).

Soundness invariants enforced:
  1. Fail-closed call-site collection (`collectCallSites` returns `Except TotalityError`,
     never silently returning `[]` on fuel exhaustion).
  2. Strict binder shadowing: every `let`, `case`, and `lambda` pattern removes all shadowed
     variable names from `subterms`, `aliases`, and `conds`, and records them in `shadowed`
     so outer provenance/assumptions can NEVER leak onto shadowed inner bindings.
  3. Termination measures (`f.decreases`) are scanned for call sites and forbidden from calling
     `f` or any function in `f`'s SCC (eliminating circular `decreases (f x)` unsoundness!).
  4. `callerDec` always refers to `caller`'s unshadowed original parameters (never rewritten by
     inner `let` aliases!).
-/

structure TotalityError where
  file : String
  span : Span
  message : String
  deriving Repr, BEq

/-- Normalized linear integer expression `const + Σ c_i * v_i`. -/
structure LinExpr where
  const : Int
  coeffs : List (String × Int)
  deriving Repr, BEq

def LinExpr.zero : LinExpr := { const := 0, coeffs := [] }
def LinExpr.ofInt (k : Int) : LinExpr := { const := k, coeffs := [] }
def LinExpr.ofVar (v : String) : LinExpr := { const := 0, coeffs := [(v, 1)] }

def addCoeff (v : String) (c : Int) : List (String × Int) -> List (String × Int)
  | [] => if c == 0 then [] else [(v, c)]
  | (k, cur) :: rest =>
    if k == v then
      let nc := cur + c
      if nc == 0 then rest else (k, nc) :: rest
    else (k, cur) :: addCoeff v c rest

def LinExpr.add (a b : LinExpr) : LinExpr :=
  { const := a.const + b.const
  , coeffs := b.coeffs.foldl (fun acc (v, c) => addCoeff v c acc) a.coeffs }

def LinExpr.neg (a : LinExpr) : LinExpr :=
  { const := -a.const, coeffs := a.coeffs.map (fun (v, c) => (v, -c)) }

def LinExpr.sub (a b : LinExpr) : LinExpr :=
  LinExpr.add a (LinExpr.neg b)

def LinExpr.scale (k : Int) (a : LinExpr) : LinExpr :=
  if k == 0 then LinExpr.zero
  else { const := k * a.const, coeffs := a.coeffs.map (fun (v, c) => (v, k * c)) }

/-- Extract the underlying variable name from a synthetic length atom (`@len:<op>:<var>`)
    so shadowing and alias invalidation treat `@len:<op>:v` identically to `v`. -/
def linAtomBaseVar (atom : String) : String :=
  if atom.startsWith "@len:" then
    match atom.splitOn ":" with
    | ["@len", _, v] => v
    | _ => atom
  else atom

def lenBuiltinTag? : BuiltinOp -> Option String
  | .arrayLength => some "Array.length"
  | .stringLength => some "String.length"
  | .strSliceLen => some "StrSlice.len"
  | .sliceLen => some "Slice.len"
  | _ => none

def unwrapLocalVar? : TExpr -> Option String
  | .localVar v _ _ => some v
  | .borrow (.localVar v _ _) _ _ => some v
  | _ => none

/-- Parse a `TExpr` into a normalized `LinExpr` if it is a linear integer combination
    (including invariant length atoms `Array.length xs`, `String.length s`, `StrSlice.len sv`, `Slice.len sl`). -/
def texprToLin? (fuel : Nat) (e : TExpr) : Option LinExpr :=
  match fuel with
  | 0 => none
  | fuel' + 1 =>
    match e with
    | .intLit n _ => some (LinExpr.ofInt n)
    | .localVar v _ _ => some (LinExpr.ofVar v)
    | .call (.builtinRef op _ _ _) [arg] _ _ =>
      match lenBuiltinTag? op, unwrapLocalVar? arg with
      | some tag, some v => some (LinExpr.ofVar s!"@len:{tag}:{v}")
      | _, _ => none
    | .unary .neg arg _ _ =>
      match texprToLin? fuel' arg with
      | some l => some l.neg
      | none => none
    | .binary .add l r _ _ _ =>
      match texprToLin? fuel' l, texprToLin? fuel' r with
      | some la, some rb => some (LinExpr.add la rb)
      | _, _ => none
    | .binary .sub l r _ _ _ =>
      match texprToLin? fuel' l, texprToLin? fuel' r with
      | some la, some rb => some (LinExpr.sub la rb)
      | _, _ => none
    | .binary .mul (.intLit k _) r _ _ _ =>
      match texprToLin? fuel' r with
      | some rb => some (LinExpr.scale k rb)
      | none => none
    | .binary .mul l (.intLit k _) _ _ _ =>
      match texprToLin? fuel' l with
      | some la => some (LinExpr.scale k la)
      | none => none
    | _ => none

/-- Substitute variables in a `LinExpr` according to `env`. -/
def substLinExpr (env : List (String × LinExpr)) (e : LinExpr) : Option LinExpr :=
  let rec go (acc : LinExpr) : List (String × Int) -> Option LinExpr
    | [] => some acc
    | (v, c) :: rest =>
      match env.find? (fun (k, _) => k == v) with
      | some (_, repl) => go (LinExpr.add acc (LinExpr.scale c repl)) rest
      | none => go (LinExpr.add acc { const := 0, coeffs := [(v, c)] }) rest
  go (LinExpr.ofInt e.const) e.coeffs

/-- Path linear constraint `lhs <= 0` or `lhs != 0` collected from enclosing `case`/guards. -/
inductive LinCond where
  | leZero (expr : LinExpr)
  | neqZero (expr : LinExpr)
  deriving Repr, BEq

def linExprMentionsAny (names : List String) (e : LinExpr) : Bool :=
  e.coeffs.any (fun (v, _) => names.contains v || names.contains (linAtomBaseVar v))

def linCondMentionsAny (names : List String) : LinCond -> Bool
  | .leZero e | .neqZero e => linExprMentionsAny names e

def extractCondsFromBool (fuel : Nat) (negate : Bool) (e : TExpr) : List LinCond :=
  match fuel with
  | 0 => []
  | fuel' + 1 =>
    match e with
    | .unary .not arg _ _ => extractCondsFromBool fuel' (!negate) arg
    | .binary .and l r _ _ _ =>
      if !negate then extractCondsFromBool fuel' false l ++ extractCondsFromBool fuel' false r
      else []
    | .binary .or l r _ _ _ =>
      if negate then extractCondsFromBool fuel' true l ++ extractCondsFromBool fuel' true r
      else []
    | .binary .lt l r _ _ _ =>
      match texprToLin? 32 l, texprToLin? 32 r with
      | some la, some rb =>
        if !negate then [.leZero (LinExpr.add (LinExpr.sub la rb) (LinExpr.ofInt 1))]
        else [.leZero (LinExpr.sub rb la)]
      | _, _ => []
    | .binary .le l r _ _ _ =>
      match texprToLin? 32 l, texprToLin? 32 r with
      | some la, some rb =>
        if !negate then [.leZero (LinExpr.sub la rb)]
        else [.leZero (LinExpr.add (LinExpr.sub rb la) (LinExpr.ofInt 1))]
      | _, _ => []
    | .binary .gt l r _ _ _ =>
      extractCondsFromBool fuel' negate (.binary .lt r l .int .bool (Span.point { offset := 0, line := 1, col := 1 }))
    | .binary .ge l r _ _ _ =>
      extractCondsFromBool fuel' negate (.binary .le r l .int .bool (Span.point { offset := 0, line := 1, col := 1 }))
    | .binary .eq l r _ _ _ =>
      match texprToLin? 32 l, texprToLin? 32 r with
      | some la, some rb =>
        let diff := LinExpr.sub la rb
        if !negate then [.leZero diff, .leZero diff.neg]
        else [.neqZero diff]
      | _, _ => []
    | .binary .neq l r _ _ _ =>
      extractCondsFromBool fuel' (!negate) (.binary .eq l r .int .bool (Span.point { offset := 0, line := 1, col := 1 }))
    | _ => []

/-- One pass of integer disequality tightening (`e <= 0 /\ (e != 0 \/ -e != 0) ==> e + 1 <= 0`). -/
def tightenLinConds (conds : List LinCond) : List LinCond :=
  conds.foldl (fun acc c =>
    match c with
    | .leZero e =>
      let hasNeq := conds.any fun c2 =>
        match c2 with
        | .neqZero d => d == e || d == e.neg
        | .leZero _ => false
      if hasNeq then .leZero (LinExpr.add e (LinExpr.ofInt 1)) :: acc else acc
    | .neqZero _ => acc) conds

/-- Check whether `target >= 0` (i.e. `-target <= 0`) follows from `conds` via constant check,
    direct linear matching, or integer disequality tightening. -/
def provesNonNeg (conds : List LinCond) (target : LinExpr) : Bool :=
  let negTarget := target.neg
  if target.coeffs.isEmpty then
    target.const >= 0
  else
    let tightened2 := tightenLinConds (tightenLinConds conds)
    let directHit := tightened2.any fun c =>
      match c with
      | .leZero ce =>
        let diff := LinExpr.sub negTarget ce
        diff.coeffs.isEmpty && diff.const <= 0
      | .neqZero _ => false
    if directHit then true
    else
      tightened2.any fun c1 =>
        match c1 with
        | .leZero e1 =>
          tightened2.any fun c2 =>
            match c2 with
            | .leZero e2 =>
              let diff := LinExpr.sub negTarget (LinExpr.add e1 e2)
              diff.coeffs.isEmpty && diff.const <= 0
            | .neqZero _ => false
        | .neqZero _ => false

/-- Subterm provenance entry `(varName, rootParamName, isStrictSubterm)`. -/
abbrev SubtermMap := List (String × String × Bool)

def lookupSubterm (v : String) : SubtermMap -> Option (String × Bool)
  | [] => none
  | (k, root, strict) :: rest => if k == v then some (root, strict) else lookupSubterm v rest

def unwrapBorrowVar : TExpr -> Option String
  | .localVar v _ _ => some v
  | .borrow inner _ _ => unwrapBorrowVar inner
  | .call (.builtinRef .boxUnbox _ _ _) [inner] _ _ => unwrapBorrowVar inner
  | .call (.builtinRef .boxGet _ _ _) [inner] _ _ => unwrapBorrowVar inner
  | _ => none

def collectTotPatNames (fuel : Nat) (p : TPat) : Except String (List String) :=
  match fuel with
  | 0 => .error "totality checker: pattern nesting depth exceeded"
  | fuel' + 1 =>
    match p with
    | .wild _ _ | .boolLit _ _ | .intLit _ _ | .fixedIntLit _ _ _ | .charLit _ _ | .unitLit _ => .ok []
    | .var v _ _ => .ok [v]
    | .tuple es _ _ =>
      es.foldlM (fun acc sub => do .ok (acc ++ (<- collectTotPatNames fuel' sub))) []
    | .ctor _ _ _ args _ _ =>
      args.foldlM (fun acc sub => do .ok (acc ++ (<- collectTotPatNames fuel' sub))) []
    | .record _ _ fs _ _ _ =>
      fs.foldlM (fun acc (_, _, sub) => do .ok (acc ++ (<- collectTotPatNames fuel' sub))) []

def dropSubterms (names : List String) (sub : SubtermMap) : SubtermMap :=
  sub.filter (fun (v, _, _) => !names.contains v)

def dropAliases (names : List String) (als : List (String × LinExpr)) :
    List (String × LinExpr) :=
  als.filter (fun (v, e) => !names.contains v && !linExprMentionsAny names e)

def dropConds (names : List String) (conds : List LinCond) : List LinCond :=
  conds.filter (fun c => !linCondMentionsAny names c)

private def bindPatSubterms (fuel : Nat) (root : String) (strictNow : Bool) (p : TPat) : SubtermMap :=
  match fuel with
  | 0 => []
  | fuel' + 1 =>
    match p with
    | .wild _ _ | .boolLit _ _ | .intLit _ _ | .fixedIntLit _ _ _ | .charLit _ _ | .unitLit _ => []
    | .var v _ _ => [(v, root, strictNow)]
    | .tuple es _ _ =>
      es.foldl (fun acc sub => acc ++ bindPatSubterms fuel' root true sub) []
    | .ctor _ _ _ args _ _ =>
      args.foldl (fun acc sub => acc ++ bindPatSubterms fuel' root true sub) []
    | .record _ _ fs _ _ _ =>
      fs.foldl (fun acc (_, _, sub) => acc ++ bindPatSubterms fuel' root true sub) []

structure CallSite where
  callee : String
  args : List TExpr
  isHigherOrderRef : Bool
  subterms : SubtermMap
  conds : List LinCond
  aliases : List (String × LinExpr)
  shadowed : List String
  span : Span

/-- Fail-closed pure recursive collector of all calls/references to local functions along with
    shadowing-safe structural subterm context, linear path conditions, and `let` aliases. -/
def collectCallSites (fuel : Nat) (file : String) (localNames : List String)
    (subterms : SubtermMap) (conds : List LinCond) (aliases : List (String × LinExpr))
    (shadowed : List String) (e : TExpr) : Except TotalityError (List CallSite) :=
  match fuel with
  | 0 =>
    .error { file := file, span := Span.point { offset := 0, line := 1, col := 1 }
           , message := "totality checker: expression depth exceeded" }
  | fuel' + 1 =>
    let liftPat (sp : Span) (r : Except String (List String)) : Except TotalityError (List String) :=
      match r with | .ok xs => .ok xs | .error m => .error { file := file, span := sp, message := m }
    let walkList (xs : List TExpr) : Except TotalityError (List CallSite) :=
      xs.foldlM (fun acc x => do
        .ok (acc ++ (<- collectCallSites fuel' file localNames subterms conds aliases shadowed x))) []
    match e with
    | .intLit _ _ | .int32Lit _ _ | .uint32Lit _ _ | .uint64Lit _ _ | .byteLit _ _
    | .floatLit _ _ | .float32Lit _ _ | .boolLit _ _ | .charLit _ _ | .stringLit _ _ | .unitLit _
    | .localVar _ _ _ | .foreignRef _ _ _ _ | .builtinRef _ _ _ _ | .derivedCompareRef _ _ _ _ | .derivedDebugRef _ _ _ _ => .ok []
    | .topRef fnName _ _ sp =>
      if localNames.contains fnName then
        .ok [{ callee := fnName, args := [], isHigherOrderRef := true
             , subterms := subterms, conds := conds, aliases := aliases
             , shadowed := shadowed, span := sp }]
      else .ok []
    | .ctorVal _ _ _ args _ _ | .tupleLit args _ _ | .arrayLit args _ _ _ => walkList args
    | .recordLit _ _ fs _ _ => walkList (fs.map Prod.snd)
    | .fieldAccess t _ _ _ _ _ _ _ | .borrow t _ _ | .copyExpr t _ _ _ | .unary _ t _ _ =>
      collectCallSites fuel' file localNames subterms conds aliases shadowed t
    | .recordUpdate b _ _ us _ _ => do
      let bcs <- collectCallSites fuel' file localNames subterms conds aliases shadowed b
      let ucs <- walkList (us.map Prod.snd)
      .ok (bcs ++ ucs)
    | .lambda params body _ sp => do
      -- Shadow all lambda parameter names out of `subterms` and `aliases`, and clear `conds`!
      let pNames <- params.foldlM (fun acc (p, _) => do
        .ok (acc ++ (<- liftPat sp (collectTotPatNames 64 p)))) []
      collectCallSites fuel' file localNames
        (dropSubterms pNames subterms) [] (dropAliases pNames aliases) (pNames ++ shadowed) body
    | .binary .and l r _ _ _ => do
      let cL <- collectCallSites fuel' file localNames subterms conds aliases shadowed l
      let condsR := extractCondsFromBool 32 false l ++ conds
      let cR <- collectCallSites fuel' file localNames subterms condsR aliases shadowed r
      .ok (cL ++ cR)
    | .binary .or l r _ _ _ => do
      let cL <- collectCallSites fuel' file localNames subterms conds aliases shadowed l
      let condsR := extractCondsFromBool 32 true l ++ conds
      let cR <- collectCallSites fuel' file localNames subterms condsR aliases shadowed r
      .ok (cL ++ cR)
    | .binary _ l r _ _ _ => do
      let cL <- collectCallSites fuel' file localNames subterms conds aliases shadowed l
      let cR <- collectCallSites fuel' file localNames subterms conds aliases shadowed r
      .ok (cL ++ cR)
    | .call callee args _ sp => do
      let argCalls <- walkList args
      match callee with
      | .topRef fnName _ _ _ =>
        let thisCall :=
          if localNames.contains fnName then
            [{ callee := fnName, args := args, isHigherOrderRef := false
             , subterms := subterms, conds := conds, aliases := aliases
             , shadowed := shadowed, span := sp }]
          else []
        .ok (thisCall ++ argCalls)
      | other => do
        let oCalls <- collectCallSites fuel' file localNames subterms conds aliases shadowed other
        .ok (oCalls ++ argCalls)
    | .letIn binds body _ sp => do
      let (accCalls, finSub, finConds, finAls, finShad) <-
        binds.foldlM
          (fun (st : List CallSite × SubtermMap × List LinCond × List (String × LinExpr) × List String) b => do
            let (acc, sub, curConds, als, shad) := st
            let rhsCalls <- collectCallSites fuel' file localNames sub curConds als shad b.rhs
            let pNames <- liftPat sp (collectTotPatNames 64 b.pat)
            -- First evaluate provenance of `b.rhs` under PRE-shadowing `sub`/`als`,
            -- then strictly purge all `pNames` before adding the new bindings!
            let rhsSub? :=
              match unwrapBorrowVar b.rhs with
              | some v => lookupSubterm v sub
              | none => none
            let rhsLin? :=
              match texprToLin? 32 b.rhs with
              | some rawLin => substLinExpr als rawLin
              | none => none
            let subDropped := dropSubterms pNames sub
            let alsDropped := dropAliases pNames als
            let condsDropped := dropConds pNames curConds
            let shad' := pNames ++ shad
            let sub' :=
              match rhsSub? with
              | some (root, strict) => bindPatSubterms 32 root strict b.pat ++ subDropped
              | none => subDropped
            let als' :=
              match b.pat, rhsLin? with
              | .var vn _ _, some resolvedLin =>
                -- Only keep alias if resolved expression doesn't self-reference a newly shadowed name!
                if linExprMentionsAny pNames resolvedLin then alsDropped
                else (vn, resolvedLin) :: alsDropped
              | _, _ => alsDropped
            .ok (acc ++ rhsCalls, sub', condsDropped, als', shad'))
          ([], subterms, conds, aliases, shadowed)
      let bodyCalls <- collectCallSites fuel' file localNames finSub finConds finAls finShad body
      .ok (accCalls ++ bodyCalls)
    | .caseGuards guards _ _ => do
      let (accCalls, _) <-
        guards.foldlM
          (fun (st : List CallSite × List LinCond) g => do
            let (acc, curConds) := st
            match g.cond with
            | none => do
              let bc <- collectCallSites fuel' file localNames subterms curConds aliases shadowed g.body
              .ok (acc ++ bc, curConds)
            | some c => do
              let cc <- collectCallSites fuel' file localNames subterms curConds aliases shadowed c
              let bc <- collectCallSites fuel' file localNames subterms
                (extractCondsFromBool 32 false c ++ curConds) aliases shadowed g.body
              .ok (acc ++ cc ++ bc, extractCondsFromBool 32 true c ++ curConds))
          ([], conds)
      .ok accCalls
    | .caseOf scrut _ _ arms _ sp => do
      let scrutCalls <- collectCallSites fuel' file localNames subterms conds aliases shadowed scrut
      let scrutSub? :=
        match unwrapBorrowVar scrut with
        | some v => lookupSubterm v subterms
        | none => none
      let scrutLin? :=
        match texprToLin? 32 scrut with
        | some rawL => substLinExpr aliases rawL
        | none => none
      let (armAllCalls, _) <-
        arms.foldlM
          (fun (accPair : List CallSite × List LinCond) (arm : TCaseArm) => do
            let (acc, priorNegConds) := accPair
            let pNames <- liftPat sp (collectTotPatNames 64 arm.pat)
            let baseSub := dropSubterms pNames subterms
            let baseAls := dropAliases pNames aliases
            let armSub :=
              match scrutSub? with
              | some (root, strict) => bindPatSubterms 32 root strict arm.pat ++ baseSub
              | none => baseSub
            let (armMatchConds, nextNegConds, armAliases) :=
              match arm.pat with
              | .boolLit true _ =>
                (extractCondsFromBool 32 false scrut, extractCondsFromBool 32 true scrut ++ priorNegConds, baseAls)
              | .boolLit false _ =>
                (extractCondsFromBool 32 true scrut, extractCondsFromBool 32 false scrut ++ priorNegConds, baseAls)
              | .intLit k _ =>
                match scrutLin? with
                | some sl =>
                  let diff := LinExpr.sub sl (LinExpr.ofInt k)
                  ([LinCond.leZero diff, LinCond.leZero diff.neg], LinCond.neqZero diff :: priorNegConds, baseAls)
                | none => ([], priorNegConds, baseAls)
              | .var vn _ _ =>
                match scrutLin? with
                | some sl =>
                  let als' := if linExprMentionsAny pNames sl then baseAls else (vn, sl) :: baseAls
                  ([], priorNegConds, als')
                | none => ([], priorNegConds, baseAls)
              | _ => ([], priorNegConds, baseAls)
            let armConds := dropConds pNames (armMatchConds ++ priorNegConds ++ conds)
            let armShad := pNames ++ shadowed
            let armCalls <-
              match arm.body with
              | some b => collectCallSites fuel' file localNames armSub armConds armAliases armShad b
              | none => do
                let (gCalls, _) <-
                  arm.guards.foldlM
                    (fun (gPair : List CallSite × List LinCond) (g : TGuardBranch) => do
                      let (ga, cg) := gPair
                      match g.cond with
                      | none => do
                        let bc <- collectCallSites fuel' file localNames armSub cg armAliases armShad g.body
                        .ok (ga ++ bc, cg)
                      | some c => do
                        let cc <- collectCallSites fuel' file localNames armSub cg armAliases armShad c
                        let bc <- collectCallSites fuel' file localNames armSub
                          (extractCondsFromBool 32 false c ++ cg) armAliases armShad g.body
                        .ok (ga ++ cc ++ bc, extractCondsFromBool 32 true c ++ cg))
                    ([], armConds)
                .ok gCalls
            .ok (acc ++ armCalls, nextNegConds))
          ([], [])
      .ok (scrutCalls ++ armAllCalls)

/-- Pure recursive graph reachability over a bounded list of local functions. -/
private def reachableFrom (edges : List (String × List String)) (start : String) : List String :=
  let step (visited : List String) : List String :=
    visited.foldl (fun acc u =>
      match edges.find? (fun (k, _) => k == u) with
      | none => acc
      | some (_, nbrs) =>
        nbrs.foldl (fun a v => if a.contains v then a else v :: a) acc) visited
  let directNbrs :=
    match edges.find? (fun (k, _) => k == start) with
    | some (_, ns) => ns
    | none => []
  let rec loop (fuel : Nat) (vis : List String) : List String :=
    match fuel with
    | 0 => vis
    | fuel' + 1 =>
      let next := step vis
      if next.length == vis.length then vis else loop fuel' next
  loop (edges.length + 1) directNbrs

private def extractParamNames (params : List (TPat × InferTy)) : List (Nat × String) :=
  let rec go (idx : Nat) : List (TPat × InferTy) -> List (Nat × String)
    | [] => []
    | (p, _) :: rest =>
      match p with
      | .var n _ _ => (idx, n) :: go (idx + 1) rest
      | _ => go (idx + 1) rest
  go 0 params

private def initSubterms (params : List (TPat × InferTy)) : SubtermMap :=
  (extractParamNames params).map (fun (_, n) => (n, n, false))

private def isStructuralOnParam (fnName : String) (paramIdx : Nat) (paramName : String)
    (calls : List CallSite) : Bool :=
  let selfCalls := calls.filter (fun c => c.callee == fnName)
  selfCalls.all fun cs =>
    if cs.isHigherOrderRef then false
    else
      match cs.args[paramIdx]? with
      | some argExpr =>
        match unwrapBorrowVar argExpr with
        | some v =>
          match lookupSubterm v cs.subterms with
          | some (root, true) => root == paramName
          | _ => false
        | none => false
      | none => false

private def hasStructuralWitness (f : TFn) (calls : List CallSite) : Bool :=
  (extractParamNames f.params).any fun (idx, pname) =>
    isStructuralOnParam f.name idx pname calls

/-- Verify a single recursive call under explicit `decreases` measures `callerDec` and `calleeDec`.
    Note: `callerDec` always refers to `caller`'s original unshadowed parameters (NEVER rewritten
    by inner shadowed `cs.aliases`!). -/
private def checkDecreasesCall (file : String) (layer : Layer) (caller : TFn) (callee : TFn)
    (callerDec calleeDec : TExpr) (cs : CallSite) (strictLowerBound : Bool) :
    Except TotalityError Unit := do
  if cs.isHigherOrderRef then
    throw { file := file, span := cs.span
          , message := s!"recursive function `{caller.displayName}` cannot reference `{callee.displayName}` as an unapplied higher-order value (cannot verify termination measure)" }
  match texprToLin? 32 callerDec, texprToLin? 32 calleeDec with
  | some mCurr, some mCalleeRaw =>
    -- Build parameter substitution `calleeParam_i := arg_i` (resolved through caller aliases,
    -- rejecting any shadowed arg variable whose alias was lost!), plus invariant `@len:<op>:<pname>`
    -- bindings when an unshadowed collection/string/slice variable is passed unchanged.
    let lenTags := ["Array.length", "String.length", "StrSlice.len", "Slice.len"]
    let paramBindings := (extractParamNames callee.params).flatMap fun (idx, pname) =>
      match cs.args[idx]? with
      | some argE =>
        let baseBind :=
          match texprToLin? 32 argE with
          | some rawA =>
            match substLinExpr cs.aliases rawA with
            | some resolvedA =>
              if linExprMentionsAny cs.shadowed resolvedA then []
              else [(pname, resolvedA)]
            | none => []
          | none => []
        let lenBinds :=
          match unwrapLocalVar? argE with
          | some av =>
            if cs.shadowed.contains av then []
            else lenTags.map (fun tag => (s!"@len:{tag}:{pname}", LinExpr.ofVar s!"@len:{tag}:{av}"))
          | none => []
        baseBind ++ lenBinds
      | none => []
    -- Check for integer division by constant `>= 2` when `decreases x` (ONLY if `fp` is NOT shadowed!)
    let isDivDecrease : Bool :=
      match calleeDec, callerDec with
      | .localVar cp _ _, .localVar fp _ _ =>
        if cs.shadowed.contains fp then false
        else
          match (extractParamNames callee.params).find? (fun (_, n) => n == cp) with
          | some (idx, _) =>
            match cs.args[idx]? with
            | some (.binary .div (.localVar av _ _) (.intLit d _) _ _ _) =>
              av == fp && decide (d >= 2) &&
              (!strictLowerBound || provesNonNeg cs.conds (LinExpr.sub (LinExpr.ofVar fp) (LinExpr.ofInt 1)))
            | _ => false
          | none => false
      | _, _ => false
    if isDivDecrease then
      return ()
    -- Ensure EVERY variable in `mCalleeRaw` was actually bound in `paramBindings`!
    let allCalleeVarsBound :=
      mCalleeRaw.coeffs.all (fun (v, _) => paramBindings.any (fun (k, _) => k == v))
    if !allCalleeVarsBound then
      if strictLowerBound then
        throw { file := file, span := cs.span
              , message := s!"cannot statically verify `decreases` measure on recursive call to `{callee.displayName}` from `{caller.displayName}`" }
      else return ()
    match substLinExpr paramBindings mCalleeRaw with
    | none =>
      if strictLowerBound then
        throw { file := file, span := cs.span
              , message := s!"cannot statically verify `decreases` measure on recursive call to `{callee.displayName}` from `{caller.displayName}`" }
      else return ()
    | some mCall =>
      let delta := LinExpr.sub mCurr mCall
      let strictDec := provesNonNeg cs.conds (LinExpr.sub delta (LinExpr.ofInt 1))
      if !strictDec then
        if delta.coeffs.isEmpty && delta.const <= 0 then
          throw { file := file, span := cs.span
                , message := s!"`decreases` measure does not strictly decrease on call to `{callee.displayName}` from `{caller.displayName}`" }
        else if strictLowerBound then
          throw { file := file, span := cs.span
                , message := s!"cannot statically verify strict decrease of `decreases` measure on call to `{callee.displayName}` from `{caller.displayName}`" }
        else return ()
      else if strictLowerBound then
        let nonNeg := provesNonNeg cs.conds mCall || provesNonNeg cs.conds (LinExpr.sub mCurr (LinExpr.ofInt 1))
        if !nonNeg then
          throw { file := file, span := cs.span
                , message := s!"`decreases` measure on `{caller.displayName}` must be guarded non-negative before recursive call to `{callee.displayName}` (e.g., guard with `n <= 0`)" }
        else return ()
      else return ()
  | _, _ =>
    if strictLowerBound then
      let hint :=
        if layer == .shell then
          "in `shell` modules (mark `partial` for unbounded loops, or use a linear measure)"
        else
          "in `format` modules (or move to `core` with an explicit HOL proof)"
      throw { file := file, span := cs.span
            , message := s!"`decreases` expression in `{caller.displayName}` must be a linear integer measure {hint}" }
    else return ()

/-- Include references from measures as well as bodies. HOL termination VCs
    and the syntactic totality check must agree on which calls are recursive. -/
private def moduleCalls (tm : TModule) : Except TotalityError (List (TFn × List CallSite × List CallSite)) := do
  let localNames := tm.functions.map TFn.name
  tm.functions.mapM fun f => do
    let collect := collectCallSites 2048 tm.file localNames (initSubterms f.params) [] [] []
    let bodyCalls <- collect f.body
    let decCalls <- match f.decreases with
      | none => .ok []
      | some decExpr => collect decExpr
    .ok (f, bodyCalls, decCalls)

private def callEdges (fnCallData : List (TFn × List CallSite × List CallSite)) : List (String × List String) :=
  fnCallData.map fun (f, calls, decCalls) =>
    let allCs := calls ++ decCalls
    let targets := allCs.foldl (fun acc c => if acc.contains c.callee then acc else c.callee :: acc) []
    (f.name, targets)

/-- Build the graph once per HOL export. Given an actual local edge
    `caller → callee`, only a path back makes this a recursive step. -/
def recursiveCalls (tm : TModule) : String -> String -> Except TotalityError Bool :=
  let graph := (moduleCalls tm).map callEdges
  fun caller callee =>
    if caller == callee then .ok true
    else graph.map fun edges => (reachableFrom edges callee).contains caller

/-- Verify totality for every non-`partial` function in a `TModule`. -/
def checkModuleTotality (tm : TModule) : Except TotalityError Unit := do
  let localNames := tm.functions.map TFn.name
  let fnCallData <- moduleCalls tm
  let edges := callEdges fnCallData
  let findFn (name : String) : Option TFn :=
    tm.functions.find? (fun f => f.name == name)

  let strictLowerBound := tm.layer != .core

  let rec checkAll : List (TFn × List CallSite × List CallSite) -> Except TotalityError Unit
    | [] => .ok ()
    | (f, calls, decCalls) :: rest => do
      if !f.isPartial then
        let reach := reachableFrom edges f.name
        -- Forbid ANY function's `decreases` measure from calling itself or any function in its SCC!
        let sccNames := localNames.filter fun g =>
          g == f.name || (reach.contains g && (reachableFrom edges g).contains f.name)
        match decCalls.find? (fun cs => sccNames.contains cs.callee || (reachableFrom edges cs.callee).contains f.name) with
        | some badDecCall =>
          throw { file := tm.file, span := badDecCall.span
                , message := s!"`decreases` measure of `{f.displayName}` cannot call recursive function `{badDecCall.callee}` in the same recursion cycle" }
        | none => pure ()
        if reach.contains f.name then
          let isMutual := sccNames.length > 1
          if !isMutual && f.decreases.isNone && hasStructuralWitness f calls then
            pure ()
          else
            match f.decreases with
            | none =>
              if isMutual then
                throw { file := tm.file, span := f.span
                      , message := s!"mutually recursive function `{f.displayName}` requires an explicit `decreases <expr>` clause (or `partial` in `shell`)" }
              else
                throw { file := tm.file, span := f.span
                      , message := s!"recursive function `{f.displayName}` is not structurally decreasing and requires an explicit `decreases <expr>` clause (or `partial` in `shell`)" }
            | some callerDec =>
              let sccCalls := calls.filter (fun cs => sccNames.contains cs.callee)
              let rec checkCalls : List CallSite -> Except TotalityError Unit
                | [] => .ok ()
                | cs :: csRest => do
                  match findFn cs.callee with
                  | none => checkCalls csRest
                  | some callee =>
                    match callee.decreases with
                    | none =>
                      throw { file := tm.file, span := callee.span
                            , message := s!"mutually recursive function `{callee.displayName}` (called from `{f.displayName}`) also requires an explicit `decreases <expr>` clause" }
                    | some calleeDec =>
                      checkDecreasesCall tm.file tm.layer f callee callerDec calleeDec cs strictLowerBound
                      checkCalls csRest
              checkCalls sccCalls
      checkAll rest
  checkAll fnCallData

end Xylem.Core
