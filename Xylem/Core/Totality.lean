import Xylem.Core.TypeCheck

namespace Xylem.Core

/-!
Totality Checker for Layers 1 (`core`), 2 (`pure`), and non-`partial` Layer 3 (`shell`) functions
(SPEC.md Section 5.2).
Written in proof-friendly pure recursive style (zero `Id.run`, zero `let mut`, zero `partial`).

Checks every non-`partial` function in a `TModule`:
  1. Non-recursive functions (not in any call-graph cycle) are immediately total.
  2. Single-function self-recursive functions without `decreases` must decrease structurally
     on a single ADT/tuple/record parameter (every recursive call passes a strict syntactic
     subterm of that parameter, with no higher-order self-reference escaping).
  3. Non-structural recursive functions and mutually recursive SCCs require explicit
     `decreases <expr>` clauses (`Int`-typed).
     - Blatantly non-decreasing measures (e.g. `f n` or `f (n + 1)`) are rejected immediately
       in all layers.
     - In `pure` / `shell` (no mandatory HOL precondition proofs), every recursive call must
       statically satisfy both strict decrease (`m_call < m_curr`) and non-negativity
       (`0 <= m_call`) from local path conditions (`case` patterns, guards, `&&`/`||`).
     - In `core` (Layer 1), exact termination VCs (`0 <= m_curr /\ 0 <= m_call /\ m_call < m_curr`)
       are additionally exported by `HolExport.lean` for formal discharge against `requires`.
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

private def addCoeff (v : String) (c : Int) : List (String × Int) -> List (String × Int)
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
  { const := -a.const
  , coeffs := a.coeffs.map (fun (v, c) => (v, -c)) }

def LinExpr.sub (a b : LinExpr) : LinExpr :=
  LinExpr.add a (LinExpr.neg b)

def LinExpr.scale (k : Int) (a : LinExpr) : LinExpr :=
  if k == 0 then LinExpr.zero
  else { const := k * a.const, coeffs := a.coeffs.map (fun (v, c) => (v, k * c)) }

/-- Parse a `TExpr` into a normalized `LinExpr` if it is a linear integer combination. -/
def texprToLin? (fuel : Nat) (e : TExpr) : Option LinExpr :=
  match fuel with
  | 0 => none
  | fuel' + 1 =>
    match e with
    | .intLit n _ => some (LinExpr.ofInt n)
    | .localVar v _ _ => some (LinExpr.ofVar v)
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
private inductive LinCond where
  | leZero (expr : LinExpr) -- `expr <= 0`
  | neqZero (expr : LinExpr) -- `expr != 0`
  deriving Repr, BEq

private def extractCondsFromBool (fuel : Nat) (negate : Bool) (e : TExpr) : List LinCond :=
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
        -- `l < r` <=> `l - r + 1 <= 0`; negated `!(l < r)` <=> `r - l <= 0`
        if !negate then [.leZero (LinExpr.add (LinExpr.sub la rb) (LinExpr.ofInt 1))]
        else [.leZero (LinExpr.sub rb la)]
      | _, _ => []
    | .binary .le l r _ _ _ =>
      match texprToLin? 32 l, texprToLin? 32 r with
      | some la, some rb =>
        -- `l <= r` <=> `l - r <= 0`; negated `!(l <= r)` <=> `r - l + 1 <= 0`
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

/-- Check whether `target >= 0` (i.e. `-target <= 0`) follows from `conds` via constant check,
    direct linear matching, or integer disequality tightening (`e >= 0 /\ e != 0 => e - 1 >= 0`). -/
private def provesNonNeg (conds : List LinCond) (target : LinExpr) : Bool :=
  let negTarget := target.neg -- want `negTarget <= 0`
  if target.coeffs.isEmpty then
    target.const >= 0
  else
    -- Tighten any `e <= 0` with `e != 0` to `e + 1 <= 0` (equivalently `-e >= 0 /\ -e != 0 => -e >= 1`).
    let tightened := conds.foldl (fun acc c =>
      match c with
      | .leZero e =>
        let hasNeq := conds.any fun c2 =>
          match c2 with
          | .neqZero d => d == e || d == e.neg
          | .leZero _ => false
        if hasNeq then .leZero (LinExpr.add e (LinExpr.ofInt 1)) :: acc else acc
      | .neqZero _ => acc) conds
    -- Run 2 passes of tightening (handles `n >= 0 /\ n != 0 /\ n != 1 => n >= 2`!)
    let tightened2 := tightened.foldl (fun acc c =>
      match c with
      | .leZero e =>
        let hasNeq := tightened.any fun c2 =>
          match c2 with
          | .neqZero d => d == e || d == e.neg
          | .leZero _ => false
        if hasNeq then .leZero (LinExpr.add e (LinExpr.ofInt 1)) :: acc else acc
      | .neqZero _ => acc) tightened
    -- Check if any `leZero c` implies `negTarget <= 0`, i.e., `negTarget - c` is a constant `<= 0`.
    let directHit := tightened2.any fun c =>
      match c with
      | .leZero ce =>
        let diff := LinExpr.sub negTarget ce
        diff.coeffs.isEmpty && diff.const <= 0
      | .neqZero _ => false
    if directHit then true
    else
      -- Also check pairwise sum of two `leZero` constraints (`c1 <= 0 /\ c2 <= 0 => c1 + c2 <= 0`).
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
private abbrev SubtermMap := List (String × String × Bool)

private def lookupSubterm (v : String) : SubtermMap -> Option (String × Bool)
  | [] => none
  | (k, root, strict) :: rest => if k == v then some (root, strict) else lookupSubterm v rest

private def unwrapBorrowVar : TExpr -> Option String
  | .localVar v _ _ => some v
  | .borrow inner _ _ => unwrapBorrowVar inner
  | _ => none

private def bindPatSubterms (fuel : Nat) (root : String) (strictNow : Bool) (p : TPat) : SubtermMap :=
  match fuel with
  | 0 => []
  | fuel' + 1 =>
    match p with
    | .wild _ _ | .boolLit _ _ | .intLit _ _ | .charLit _ _ | .unitLit _ => []
    | .var v _ _ => [(v, root, strictNow)]
    | .tuple es _ _ =>
      es.foldl (fun acc sub => acc ++ bindPatSubterms fuel' root true sub) []
    | .ctor _ _ _ args _ _ =>
      args.foldl (fun acc sub => acc ++ bindPatSubterms fuel' root true sub) []
    | .record _ _ fs _ _ _ =>
      fs.foldl (fun acc (_, _, sub) => acc ++ bindPatSubterms fuel' root true sub) []

private structure CallSite where
  callee : String
  args : List TExpr
  isHigherOrderRef : Bool
  subterms : SubtermMap
  conds : List LinCond
  aliases : List (String × LinExpr)
  span : Span

/-- Pure recursive collector of all calls/references to local functions along with their
    exact structural subterm context, linear path conditions, and `let` linear aliases. -/
private def collectCallSites (fuel : Nat) (localNames : List String)
    (subterms : SubtermMap) (conds : List LinCond) (aliases : List (String × LinExpr))
    (e : TExpr) : List CallSite :=
  match fuel with
  | 0 => []
  | fuel' + 1 =>
    let walkList (xs : List TExpr) : List CallSite :=
      xs.foldl (fun acc x => acc ++ collectCallSites fuel' localNames subterms conds aliases x) []
    match e with
    | .intLit _ _ | .floatLit _ _ | .boolLit _ _ | .charLit _ _ | .stringLit _ _ | .unitLit _
    | .localVar _ _ _ | .foreignRef _ _ _ _ | .builtinRef _ _ _ _ | .derivedCompareRef _ _ _ _ => []
    | .topRef fnName _ _ sp =>
      if localNames.contains fnName then
        [{ callee := fnName, args := [], isHigherOrderRef := true
         , subterms := subterms, conds := conds, aliases := aliases, span := sp }]
      else []
    | .ctorVal _ _ _ args _ _ | .tupleLit args _ _ | .arrayLit args _ _ _ => walkList args
    | .recordLit _ _ fs _ _ => walkList (fs.map Prod.snd)
    | .fieldAccess t _ _ _ _ _ _ _ | .borrow t _ _ | .copyExpr t _ _ _ | .unary _ t _ _ =>
      collectCallSites fuel' localNames subterms conds aliases t
    | .recordUpdate b _ _ us _ _ =>
      collectCallSites fuel' localNames subterms conds aliases b ++ walkList (us.map Prod.snd)
    | .lambda _ body _ _ =>
      collectCallSites fuel' localNames subterms [] aliases body
    | .binary .and l r _ _ _ =>
      let cL := collectCallSites fuel' localNames subterms conds aliases l
      let condsR := extractCondsFromBool 32 false l ++ conds
      let cR := collectCallSites fuel' localNames subterms condsR aliases r
      cL ++ cR
    | .binary .or l r _ _ _ =>
      let cL := collectCallSites fuel' localNames subterms conds aliases l
      let condsR := extractCondsFromBool 32 true l ++ conds
      let cR := collectCallSites fuel' localNames subterms condsR aliases r
      cL ++ cR
    | .binary _ l r _ _ _ =>
      collectCallSites fuel' localNames subterms conds aliases l
      ++ collectCallSites fuel' localNames subterms conds aliases r
    | .call callee args _ sp =>
      let argCalls := walkList args
      match callee with
      | .topRef fnName _ _ _ =>
        let thisCall :=
          if localNames.contains fnName then
            [{ callee := fnName, args := args, isHigherOrderRef := false
             , subterms := subterms, conds := conds, aliases := aliases, span := sp }]
          else []
        thisCall ++ argCalls
      | other =>
        collectCallSites fuel' localNames subterms conds aliases other ++ argCalls
    | .letIn binds body _ _ =>
      let (accCalls, finSub, finAls) :=
        binds.foldl
          (fun (acc, sub, als) b =>
            let rhsCalls := collectCallSites fuel' localNames sub conds als b.rhs
            let sub' :=
              match unwrapBorrowVar b.rhs with
              | some v =>
                match lookupSubterm v sub with
                | some (root, strict) => bindPatSubterms 32 root strict b.pat ++ sub
                | none => sub
              | none => sub
            let als' :=
              match b.pat with
              | .var vn _ _ =>
                match texprToLin? 32 b.rhs with
                | some rawLin =>
                  match substLinExpr als rawLin with
                  | some resolvedLin => (vn, resolvedLin) :: als
                  | none => als
                | none => als
              | _ => als
            (acc ++ rhsCalls, sub', als'))
          ([], subterms, aliases)
      accCalls ++ collectCallSites fuel' localNames finSub conds finAls body
    | .caseGuards guards _ _ =>
      let (accCalls, _) :=
        guards.foldl
          (fun (acc, curConds) g =>
            match g.cond with
            | none =>
              (acc ++ collectCallSites fuel' localNames subterms curConds aliases g.body, curConds)
            | some c =>
              let cc := collectCallSites fuel' localNames subterms curConds aliases c
              let bc := collectCallSites fuel' localNames subterms (extractCondsFromBool 32 false c ++ curConds) aliases g.body
              (acc ++ cc ++ bc, extractCondsFromBool 32 true c ++ curConds))
          ([], conds)
      accCalls
    | .caseOf scrut _ _ arms _ _ =>
      let scrutCalls := collectCallSites fuel' localNames subterms conds aliases scrut
      let scrutSub? :=
        match unwrapBorrowVar scrut with
        | some v => lookupSubterm v subterms
        | none => none
      let scrutLin? :=
        match texprToLin? 32 scrut with
        | some rawL => substLinExpr aliases rawL
        | none => none
      let (armAllCalls, _) :=
        arms.foldl
          (fun (accPair : List CallSite × List LinCond) (arm : TCaseArm) =>
            let (acc, priorNegConds) := accPair
            let armSub :=
              match scrutSub? with
              | some (root, strict) => bindPatSubterms 32 root strict arm.pat ++ subterms
              | none => subterms
            let (armMatchConds, nextNegConds, armAliases) :=
              match arm.pat with
              | .boolLit true _ =>
                (extractCondsFromBool 32 false scrut, extractCondsFromBool 32 true scrut ++ priorNegConds, aliases)
              | .boolLit false _ =>
                (extractCondsFromBool 32 true scrut, extractCondsFromBool 32 false scrut ++ priorNegConds, aliases)
              | .intLit k _ =>
                match scrutLin? with
                | some sl =>
                  let diff := LinExpr.sub sl (LinExpr.ofInt k)
                  ([LinCond.leZero diff, LinCond.leZero diff.neg], LinCond.neqZero diff :: priorNegConds, aliases)
                | none => ([], priorNegConds, aliases)
              | .var vn _ _ =>
                match scrutLin? with
                | some sl => ([], priorNegConds, (vn, sl) :: aliases)
                | none => ([], priorNegConds, aliases)
              | _ => ([], priorNegConds, aliases)
            let armConds := armMatchConds ++ priorNegConds ++ conds
            let armCalls :=
              match arm.body with
              | some b => collectCallSites fuel' localNames armSub armConds armAliases b
              | none =>
                let (gCalls, _) :=
                  arm.guards.foldl
                    (fun (gPair : List CallSite × List LinCond) (g : TGuardBranch) =>
                      let (ga, cg) := gPair
                      match g.cond with
                      | none =>
                        (ga ++ collectCallSites fuel' localNames armSub cg armAliases g.body, cg)
                      | some c =>
                        let cc := collectCallSites fuel' localNames armSub cg armAliases c
                        let bc := collectCallSites fuel' localNames armSub (extractCondsFromBool 32 false c ++ cg) armAliases g.body
                        (ga ++ cc ++ bc, extractCondsFromBool 32 true c ++ cg))
                    (([], armConds) : List CallSite × List LinCond)
                gCalls
            (acc ++ armCalls, nextNegConds))
          (([], []) : List CallSite × List LinCond)
      scrutCalls ++ armAllCalls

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
    In `strictLowerBound = true` (`pure`/`shell`), requires proving both `m_call < m_curr` and
    `0 <= m_call` from local path conditions. In `core` (`strictLowerBound = false`), rejects
    blatantly non-decreasing measures immediately and delegates full well-foundedness + preconditions
    to the Layer 1 HOL VC generator. -/
private def checkDecreasesCall (file : String) (caller : TFn) (callee : TFn)
    (callerDec calleeDec : TExpr) (cs : CallSite) (strictLowerBound : Bool) :
    Except TotalityError Unit := do
  if cs.isHigherOrderRef then
    throw { file := file, span := cs.span
          , message := s!"recursive function `{caller.displayName}` cannot reference `{callee.displayName}` as an unapplied higher-order value (cannot verify termination measure)" }
  match texprToLin? 32 callerDec, texprToLin? 32 calleeDec with
  | some mCurrRaw, some mCalleeRaw =>
    let mCurr := match substLinExpr cs.aliases mCurrRaw with | some m => m | none => mCurrRaw
    -- Build parameter substitution `calleeParam_i := arg_i` (resolved through caller aliases)
    let paramBindings := (extractParamNames callee.params).filterMap fun (idx, pname) =>
      match cs.args[idx]? with
      | some argE =>
        match texprToLin? 32 argE with
        | some rawA =>
          match substLinExpr cs.aliases rawA with
          | some resolvedA => some (pname, resolvedA)
          | none => some (pname, rawA)
        | none => none
      | none => none
    -- Check for integer division by constant `>= 2` when `decreases x` (e.g. `f (x / 2)`)
    let isDivDecrease : Bool :=
      match calleeDec, callerDec with
      | .localVar cp _ _, .localVar fp _ _ =>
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
    match substLinExpr paramBindings mCalleeRaw with
    | none =>
      if strictLowerBound then
        throw { file := file, span := cs.span
              , message := s!"cannot statically verify `decreases` measure on recursive call to `{callee.displayName}` from `{caller.displayName}`" }
      else return ()
    | some mCall =>
      -- Check `mCurr - mCall >= 1` (strict decrease!)
      let delta := LinExpr.sub mCurr mCall
      let strictDec := provesNonNeg cs.conds (LinExpr.sub delta (LinExpr.ofInt 1))
      if !strictDec then
        -- Check if blatantly non-decreasing (`mCurr - mCall <= 0` unconditionally)
        if delta.coeffs.isEmpty && delta.const <= 0 then
          throw { file := file, span := cs.span
                , message := s!"`decreases` measure does not strictly decrease on call to `{callee.displayName}` from `{caller.displayName}`" }
        else if strictLowerBound then
          throw { file := file, span := cs.span
                , message := s!"cannot statically verify strict decrease of `decreases` measure on call to `{callee.displayName}` from `{caller.displayName}`" }
        else return ()
      else if strictLowerBound then
        -- In `pure`/`shell`, require `0 <= mCall` (or `1 <= mCurr`) from local path conditions!
        let nonNeg := provesNonNeg cs.conds mCall || provesNonNeg cs.conds (LinExpr.sub mCurr (LinExpr.ofInt 1))
        if !nonNeg then
          throw { file := file, span := cs.span
                , message := s!"`decreases` measure on `{caller.displayName}` must be guarded non-negative before recursive call to `{callee.displayName}` (e.g., guard with `n <= 0`)" }
        else return ()
      else return ()
  | _, _ =>
    if strictLowerBound then
      throw { file := file, span := cs.span
            , message := s!"`decreases` expression in `{caller.displayName}` must be a linear integer measure in `pure` modules (or move to `core` with an explicit HOL proof)" }
    else return ()

/-- Verify totality for every non-`partial` function in a `TModule`. -/
def checkModuleTotality (tm : TModule) : Except TotalityError Unit := do
  let localNames := tm.functions.map TFn.name
  let fnCallData : List (TFn × List CallSite) :=
    tm.functions.map fun f =>
      let calls := collectCallSites 2048 localNames (initSubterms f.params) [] [] f.body
      (f, calls)
  let edges : List (String × List String) :=
    fnCallData.map fun (f, calls) =>
      let targets := calls.foldl (fun acc c => if acc.contains c.callee then acc else c.callee :: acc) []
      (f.name, targets)
  let findFn (name : String) : Option TFn :=
    tm.functions.find? (fun f => f.name == name)

  let strictLowerBound := tm.layer != .core

  let rec checkAll : List (TFn × List CallSite) -> Except TotalityError Unit
    | [] => .ok ()
    | (f, calls) :: rest => do
      if !f.isPartial then
        let reach := reachableFrom edges f.name
        if reach.contains f.name then
          -- Compute SCC members: all `g` mutually reachable with `f`.
          let sccNames := localNames.filter fun g =>
            g == f.name || (reach.contains g && (reachableFrom edges g).contains f.name)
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
                      checkDecreasesCall tm.file f callee callerDec calleeDec cs strictLowerBound
                      checkCalls csRest
              checkCalls sccCalls
      checkAll rest
  checkAll fnCallData

end Xylem.Core
