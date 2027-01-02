import Xylem.Core.HolKernel
import Xylem.Core.Isar

namespace Xylem.Pure

open Xylem.Core

/-!
Pure Layer 2 SMT-LIB2 (`ALL` + `declare-datatypes` + `:named` unsat-core + model) exporter
and MePo-style premise selector for Xylem's untrusted external-solver Sledgehammer bridge.
- Pure, total, zero IO, zero `partial`/`unsafe`/`panic!`.
- **UNTRUSTED ORACLE LAYER:** Output of `SmtExport` is fed to external SMT solvers
  purely to discover premise subsets (`get-unsat-core`) or Nitpick-style counterexamples
  (`get-value`). Every proof claim MUST be reconstructed inside `Xylem.Core.HolKernel`!
-/

inductive PremiseRef where
  | defPrem (name : String)
  | thmPrem (name : String)
  | hypPrem (name : String)
  | axiomPrem (name : String)
  deriving Repr, BEq

inductive SolverOutcome where
  | unsat (usedDefs : List String) (usedThms : List String)
  | sat (modelRaw : String)
  | unknown (reason : String)
  deriving Repr, BEq

structure SmtQuery where
  script : String
  premiseMap : List (String × PremiseRef)
  skolemVars : List (String × String) -- `(smtName, origName)`
  selectedDefs : List String
  selectedThms : List String
  deriving Repr

/-! ### 1. MePo-Style Symbol-Overlap Premise Selector -/

def addUniqueStr (xs : List String) (s : String) : List String :=
  if xs.contains s then xs else xs ++ [s]

def mergeUniqueStr (xs ys : List String) : List String :=
  ys.foldl addUniqueStr xs

def collectHolTermSymbols (fuel : Nat) (t : HolTerm) (acc : List String) : List String :=
  match fuel with
  | 0 => acc
  | fuel' + 1 =>
    match t with
    | .const n _ => addUniqueStr acc n
    | .app f a | .eq f a | .and f a | .or f a | .imp f a
    | .add f a | .sub f a | .mul f a | .ediv f a | .emod f a
    | .lt f a | .le f a =>
      collectHolTermSymbols fuel' a (collectHolTermSymbols fuel' f acc)
    | .not a | .neg a | .lam _ _ a | .forall _ _ a | .exists _ _ a =>
      collectHolTermSymbols fuel' a acc
    | .ite c a b =>
      collectHolTermSymbols fuel' b (collectHolTermSymbols fuel' a (collectHolTermSymbols fuel' c acc))
    | .ctorApp adt cn args _ =>
      let acc1 := addUniqueStr (addUniqueStr acc adt) cn
      args.foldl (fun st x => collectHolTermSymbols fuel' x st) acc1
    | .matchCtor s adt arms _ =>
      let acc1 := addUniqueStr (collectHolTermSymbols fuel' s acc) adt
      arms.foldl (fun st (cn, _, b) => collectHolTermSymbols fuel' b (addUniqueStr st cn)) acc1
    | .var _ _ | .intLit _ | .boolLit _ | .charLit _ | .strLit _ | .floatLit _ _ => acc

/-- Score a candidate premise's symbol set against active goal symbols (MePo overlap ratio × 1000). -/
def mepoScore (goalSyms candSyms : List String) : Nat :=
  if candSyms.isEmpty then 0
  else
    let hits := (candSyms.filter (fun s => goalSyms.contains s)).length
    if hits == 0 then 0
    else (hits * 1000) / (candSyms.length + 1) + hits * 100

/-- Simple deterministic insertion sort by descending score (total, zero `partial`). -/
def sortByScoreDesc {α : Type} (xs : List (Nat × α)) : List (Nat × α) :=
  let rec insertItem (item : Nat × α) : List (Nat × α) -> List (Nat × α)
    | [] => [item]
    | h :: t => if item.1 >= h.1 then item :: h :: t else h :: insertItem item t
  xs.foldl (fun acc x => insertItem x acc) []

/-- Select relevant definitions and proved theorems for `(hyps, goal)` using 2-round MePo
    symbol-overlap expansion so large modules stay fast under external solvers. -/
def selectPremises (thy : HolTheory) (provedThms : List (String × Thm))
    (hyps : List HolTerm) (goal : HolTerm)
    (maxDefs : Nat := 32) (maxThms : Nat := 48) :
    List HolFnDef × List (String × Thm) :=
  let seedSyms :=
    (goal :: hyps).foldl (fun acc t => collectHolTermSymbols 256 t acc) []
  -- Round 1: collect symbols of directly referenced definitions (transitive closure up to 3 hops)
  let rec expandDefSyms (rounds : Nat) (syms : List String) : List String :=
    match rounds with
    | 0 => syms
    | r' + 1 =>
      let added := thy.defs.foldl (fun acc d =>
        if syms.contains d.name then
          let bodyS := collectHolTermSymbols 256 d.body []
          let preS := match d.precond? with | some p => collectHolTermSymbols 256 p [] | none => []
          mergeUniqueStr acc (mergeUniqueStr bodyS preS)
        else acc) syms
      if added.length == syms.length then added else expandDefSyms r' added
  let activeSyms := expandDefSyms 3 seedSyms
  let scoredDefs : List (Nat × HolFnDef) :=
    thy.defs.filterMap fun d =>
      let dSyms := addUniqueStr (collectHolTermSymbols 256 d.body []) d.name
      -- Follow calls forward. A function that merely calls a goal symbol (e.g.
      -- a test driver) can drag its entire unrelated vocabulary into the query.
      if activeSyms.contains d.name then some (mepoScore activeSyms dSyms, d) else none
  let pickedDefs := ((sortByScoreDesc scoredDefs).take maxDefs).map Prod.snd
  let expandedSyms :=
    pickedDefs.foldl (fun acc d => mergeUniqueStr acc (addUniqueStr (collectHolTermSymbols 256 d.body []) d.name)) activeSyms
  let closedThms := provedThms.filter (fun (_, th) => th.hyps.isEmpty)
  let scoredThms : List (Nat × (String × Thm)) :=
    closedThms.filterMap fun item@(_, th) =>
      let tSyms := collectHolTermSymbols 256 th.concl []
      let sc := mepoScore expandedSyms tSyms
      -- Keep zero-symbol / small arithmetic lemmas too if total theorems are few
      if sc > 0 || closedThms.length <= maxThms then some (sc + 1, item) else none
  let pickedThms := ((sortByScoreDesc scoredThms).take maxThms).map Prod.snd
  (pickedDefs, pickedThms)

/-! ### 2. SMT-LIB2 Identifier & Sort Sanitization -/

def sanitizeSmtChar (c : Char) : String :=
  if ('a' <= c && c <= 'z') || ('A' <= c && c <= 'Z') || ('0' <= c && c <= '9') || c == '_' then
    String.singleton c
  else if c == '.' then "_dot_"
  else if c == '$' then "_dlr_"
  else s!"_x{c.toNat}_"

def smtIdent (prefix_ name : String) : String :=
  let body := String.join (name.toList.map sanitizeSmtChar)
  s!"{prefix_}{body}"

def smtSortId (fuel : Nat) (ty : HolTy) : String :=
  match fuel with
  | 0 => "Opaque"
  | fuel' + 1 =>
    match ty with
    | .int => "Int"
    | .bool => "Bool"
    | .byte => "Int"
    | .char => "Int"
    | .float => "Real"
    | .string => "String"
    | .unit => "XyUnit"
    | .array e => s!"XyArr_{smtSortId fuel' e}"
    | .arena e => s!"XyArn_{smtSortId fuel' e}"
    | .tuple es =>
      let parts := es.map (smtSortId fuel')
      s!"XyTup_{es.length}_{String.intercalate "_" parts}"
    | .adt name args =>
      let base := smtIdent "XyAdt_" name
      if args.isEmpty then base
      else s!"{base}_of_{String.intercalate "_" (args.map (smtSortId fuel'))}"
    | .tvar v => smtIdent "XyTVar_" v
    | .arrow a b => s!"XyFun_{smtSortId fuel' a}_to_{smtSortId fuel' b}"

def smtSort (ty : HolTy) : String :=
  match ty with
  | .int => "Int"
  | .bool => "Bool"
  | .byte => "Int"
  | .char => "Int"
  | .float => "Real"
  | .string => "String"
  | _ => smtSortId 16 ty

private def collectTermTypes (fuel : Nat) (t : HolTerm) (acc : List HolTy) : List HolTy :=
  let addTy (xs : List HolTy) (ty : HolTy) : List HolTy :=
    if xs.contains ty then xs else xs ++ [ty]
  let rec addSubTys (tf : Nat) (ty : HolTy) (xs : List HolTy) : List HolTy :=
    match tf with
    | 0 => addTy xs ty
    | tf' + 1 =>
      let xs1 := addTy xs ty
      match ty with
      | .array e | .arena e => addSubTys tf' e xs1
      | .tuple es => es.foldl (fun st x => addSubTys tf' x st) xs1
      | .adt _ args => args.foldl (fun st x => addSubTys tf' x st) xs1
      | .arrow a b => addSubTys tf' b (addSubTys tf' a xs1)
      | _ => xs1
  match fuel with
  | 0 => acc
  | fuel' + 1 =>
    match t with
    | .var _ ty | .const _ ty => addSubTys 8 ty acc
    | .lam _ ty b | .forall _ ty b | .exists _ ty b =>
      collectTermTypes fuel' b (addSubTys 8 ty acc)
    | .app f a | .eq f a | .and f a | .or f a | .imp f a
    | .add f a | .sub f a | .mul f a | .ediv f a | .emod f a
    | .lt f a | .le f a =>
      collectTermTypes fuel' a (collectTermTypes fuel' f acc)
    | .not a | .neg a => collectTermTypes fuel' a acc
    | .ite c a b =>
      collectTermTypes fuel' b (collectTermTypes fuel' a (collectTermTypes fuel' c acc))
    | .ctorApp _ _ args ty =>
      let acc1 := addSubTys 8 ty acc
      args.foldl (fun st x => collectTermTypes fuel' x st) acc1
    | .matchCtor s _ arms ty =>
      let acc1 := addSubTys 8 ty (collectTermTypes fuel' s acc)
      arms.foldl (fun st (_, ps, b) =>
        let st1 := ps.foldl (fun s2 (_, pt) => addSubTys 8 pt s2) st
        collectTermTypes fuel' b st1) acc1
    | .intLit _ | .boolLit _ | .charLit _ | .strLit _ | .floatLit _ _ => acc

/-! ### 3. SMT-LIB2 Term Rendering -/

private def smtIntLit (n : Int) : String :=
  if n >= 0 then s!"{n}" else s!"(- {-n})"

def smtEscapeString (s : String) : String :=
  String.join (s.toList.map fun c =>
    if c == '"' then "\"\""
    else if c.toNat < 32 || c.toNat > 126 then " "
    else String.singleton c)

private def smtCtorName (adtName : String) (adtArgs : List HolTy) (cname : String) : String :=
  if adtName == "_Tuple" then
    s!"xy_mk_{smtSortId 16 (.tuple adtArgs)}"
  else
    let sortSuffix := smtSortId 16 (.adt adtName adtArgs)
    s!"xy_ctor_{sortSuffix}_{smtIdent "" cname}"

private def smtProjName (adtName : String) (adtArgs : List HolTy) (cname : String) (idx : Nat) : String :=
  s!"{smtCtorName adtName adtArgs cname}_f{idx}"

-- Separate the instances in e.g. `map (map m f) g`. Use the same type
-- key at declarations, call sites and defining equations, not a type
-- variable name chosen by the type checker when the library was compiled.
private def smtFn (name : String) (ty : HolTy) : String :=
  let key := (holTyKeyChecked 128 ty).toOption.getD (smtSort ty)
  smtIdent "fn_" name ++ "__" ++ smtIdent "" key

private def smtApply (ty : HolTy) : String := "xy_apply_" ++ smtSort ty

private def smtTerm (fuel : Nat) (varRenames : List (String × String)) (t : HolTerm) : String :=
  let lookupVar (n : String) : String :=
    match varRenames.find? (fun (k, _) => k == n) with
    | some (_, rn) => rn
    | none => smtIdent "v_" n
  match fuel with
  | 0 => "true"
  | fuel' + 1 =>
    -- Recognize built-in `Array.*` operations first so they match our SMT array declarations
    match t with
    | .app (.const "Array.length" (.arrow (.array ety) .int)) a =>
      s!"(xy_arr_len_{smtSortId 8 ety} {smtTerm fuel' varRenames a})"
    | .app (.app (.const "Array.get" (.arrow (.array ety) (.arrow .int _))) a) i =>
      s!"(xy_arr_get_{smtSortId 8 ety} {smtTerm fuel' varRenames a} {smtTerm fuel' varRenames i})"
    | .app (.app (.app (.const "Array.set" (.arrow (.array ety) _)) a) i) v =>
      s!"(xy_arr_set_{smtSortId 8 ety} {smtTerm fuel' varRenames a} {smtTerm fuel' varRenames i} {smtTerm fuel' varRenames v})"
    | .app (.app (.const "Array.push" (.arrow (.array ety) _)) a) v =>
      s!"(xy_arr_push_{smtSortId 8 ety} {smtTerm fuel' varRenames a} {smtTerm fuel' varRenames v})"
    | .app (.app (.const "Array.replicate" (.arrow .int (.arrow ety _))) n) v =>
      s!"(xy_arr_rep_{smtSortId 8 ety} {smtTerm fuel' varRenames n} {smtTerm fuel' varRenames v})"
    | .app (.app (.app (.const "Array.swap" (.arrow (.array ety) _)) a) i) j =>
      s!"(xy_arr_swap_{smtSortId 8 ety} {smtTerm fuel' varRenames a} {smtTerm fuel' varRenames i} {smtTerm fuel' varRenames j})"
    | .app (.const "String.length" _) s =>
      s!"(str.len {smtTerm fuel' varRenames s})"
    | .var n _ => lookupVar n
    | .const "()" .unit => "xy_unit"
    | .const n ty => smtFn n ty
    | .intLit n => smtIntLit n
    | .boolLit true => "true"
    | .boolLit false => "false"
    | .charLit c => s!"{c.toNat}"
    | .strLit s => s!"\"{smtEscapeString s}\""
    | .floatLit raw _ =>
      if raw.startsWith "-" then s!"(- {(raw.drop 1).toString})" else raw
    | .eq l r => s!"(= {smtTerm fuel' varRenames l} {smtTerm fuel' varRenames r})"
    | .not p => s!"(not {smtTerm fuel' varRenames p})"
    | .and l r => s!"(and {smtTerm fuel' varRenames l} {smtTerm fuel' varRenames r})"
    | .or l r => s!"(or {smtTerm fuel' varRenames l} {smtTerm fuel' varRenames r})"
    | .imp l r => s!"(=> {smtTerm fuel' varRenames l} {smtTerm fuel' varRenames r})"
    | .ite c a b =>
      s!"(ite {smtTerm fuel' varRenames c} {smtTerm fuel' varRenames a} {smtTerm fuel' varRenames b})"
    | .add l r => s!"(+ {smtTerm fuel' varRenames l} {smtTerm fuel' varRenames r})"
    | .sub l r => s!"(- {smtTerm fuel' varRenames l} {smtTerm fuel' varRenames r})"
    | .mul l r => s!"(* {smtTerm fuel' varRenames l} {smtTerm fuel' varRenames r})"
    | .ediv l r => s!"(div {smtTerm fuel' varRenames l} {smtTerm fuel' varRenames r})"
    | .emod l r => s!"(mod {smtTerm fuel' varRenames l} {smtTerm fuel' varRenames r})"
    | .neg a => s!"(- {smtTerm fuel' varRenames a})"
    | .lt l r => s!"(< {smtTerm fuel' varRenames l} {smtTerm fuel' varRenames r})"
    | .le l r => s!"(<= {smtTerm fuel' varRenames l} {smtTerm fuel' varRenames r})"
    | .forall v vt b =>
      let smtV := smtIdent "bv_" v
      s!"(forall (({smtV} {smtSort vt})) {smtTerm fuel' ((v, smtV) :: varRenames) b})"
    | .exists v vt b =>
      let smtV := smtIdent "bv_" v
      s!"(exists (({smtV} {smtSort vt})) {smtTerm fuel' ((v, smtV) :: varRenames) b})"
    | .ctorApp adt cn args ty =>
      let adtArgs :=
        match ty with
        | .adt _ as => as
        | .tuple es => es
        | _ => []
      let cSym := smtCtorName adt adtArgs cn
      if args.isEmpty then cSym
      else s!"({cSym} {String.intercalate " " (args.map (smtTerm fuel' varRenames))})"
    | .matchCtor scrut adt arms _ =>
      let sStr := smtTerm fuel' varRenames scrut
      let adtArgs :=
        match holTermTy? 256 scrut with
        | some (.adt _ as) => as
        | some (.tuple es) => es
        | _ => []
      let renderArmBody (cn : String) (ps : List (String × HolTy)) (b : HolTerm) : String :=
        let binds := (List.range ps.length).filterMap fun idx =>
          match ps[idx]? with
          | some (pn, _) =>
            let pv := smtIdent "mv_" pn
            some (pn, pv, s!"({pv} ({smtProjName adt adtArgs cn idx} {sStr}))")
          | none => none
        let ren' := binds.map (fun (pn, pv, _) => (pn, pv)) ++ varRenames
        let bStr := smtTerm fuel' ren' b
        if binds.isEmpty then bStr
        else s!"(let ({String.intercalate " " (binds.map (fun (_, _, s) => s))}) {bStr})"
      let rec chainArms : List (String × List (String × HolTy) × HolTerm) -> String
        | [] => "true"
        | [(cn, ps, b)] => renderArmBody cn ps b
        | (cn, ps, b) :: rest =>
          let isTest := s!"((_ is {smtCtorName adt adtArgs cn}) {sStr})"
          s!"(ite {isTest} {renderArmBody cn ps b} {chainArms rest})"
      chainArms arms
    | .app f a =>
      let rec collectSpine (cur : HolTerm) (acc : List HolTerm) : HolTerm × List HolTerm :=
        match cur with
        | .app f a => collectSpine f (a :: acc)
        | h => (h, acc)
      let (head, args) := collectSpine t []
      match head with
      | .const fn ty =>
        let renderedArgs := args.map (smtTerm fuel' varRenames)
        s!"({smtFn fn ty} {String.intercalate " " renderedArgs})"
      | _ =>
        -- A callback is an opaque value with a typed application operator.
        -- Recur on f for a curried callback, as each step has a different type.
        let op := smtApply ((holTermTy? 512 f).getD .unit)
        s!"({op} {smtTerm fuel' varRenames f} {smtTerm fuel' varRenames a})"
    | .lam _ _ _ => "xy_lam_opaque"

/-! ### 4. Complete SMT-LIB2 Query Generator -/

private def collectConstApps (fuel : Nat) (t : HolTerm) (acc : List (String × List HolTy × HolTy)) :
    List (String × List HolTy × HolTy) :=
  let addFn (xs : List (String × List HolTy × HolTy)) (entry : String × List HolTy × HolTy) :=
    if xs.contains entry then xs else xs ++ [entry]
  let rec splitArrow (af : Nat) (ty : HolTy) : List HolTy × HolTy :=
    match af with
    | 0 => ([], ty)
    | af' + 1 =>
      match ty with
      | .arrow a b =>
        let (ps, r) := splitArrow af' b
        (a :: ps, r)
      | _ => ([], ty)
  let isBuiltinArrOrStr (n : String) : Bool :=
    ["Array.length", "Array.get", "Array.set", "Array.push", "Array.replicate", "Array.swap",
     "String.length"].contains n
  match fuel with
  | 0 => acc
  | fuel' + 1 =>
    match t with
    | .const n ty =>
      if isBuiltinArrOrStr n || n == "()" then acc
      else
        let (ps, r) := splitArrow 16 ty
        addFn acc (n, ps, r)
    | .app f a | .eq f a | .and f a | .or f a | .imp f a
    | .add f a | .sub f a | .mul f a | .ediv f a | .emod f a
    | .lt f a | .le f a =>
      collectConstApps fuel' a (collectConstApps fuel' f acc)
    | .not a | .neg a | .lam _ _ a | .forall _ _ a | .exists _ _ a =>
      collectConstApps fuel' a acc
    | .ite c a b =>
      collectConstApps fuel' b (collectConstApps fuel' a (collectConstApps fuel' c acc))
    | .ctorApp _ _ args _ =>
      args.foldl (fun st x => collectConstApps fuel' x st) acc
    | .matchCtor s _ arms _ =>
      arms.foldl (fun st (_, _, b) => collectConstApps fuel' b st) (collectConstApps fuel' s acc)
    | _ => acc

private def defType (d : HolFnDef) : HolTy :=
  d.params.foldr (fun (_, p) ret => .arrow p ret) d.retTy

private def specializeDef (d : HolFnDef) (ty : HolTy) : Option HolFnDef := do
  let sig := defType d
  if sig == ty then return d
  let env <- matchHolTy 64 [] sig ty
  let params <- d.params.mapM fun (n, p) => do return (n, <- (substHolTyChecked 64 env p).toOption)
  let retTy <- (substHolTyChecked 64 env d.retTy).toOption
  let subst := fun t => (substTermTyChecked 128 env t).toOption
  let body <- subst d.body
  let precond? <- d.precond?.mapM subst
  return { d with params, retTy, body, precond? }

/-- Instantiate only the definitions MePo selected, at their actual call
    types. Follow the same three hops through bodies *and guards*. Stop at
    128 instances; further calls remain uninterpreted, never unguarded. -/
private def smtInstances (defs : List HolFnDef) (roots : List HolTerm) : List HolFnDef := Id.run do
  let mut todo := roots
  let mut seen : List (String × HolTy) := []
  let mut instances := []
  for _ in [:4] do
    let calls := todo.foldl (fun acc t => collectConstApps 128 t acc) []
    todo := []
    for (name, ps, r) in calls do
      let ty := ps.foldr HolTy.arrow r
      if seen.contains (name, ty) then continue
      let some d := defs.find? (·.name == name) | continue
      let some inst := specializeDef d ty | continue
      seen := (name, ty) :: seen
      instances := instances ++ [inst]
      if instances.length >= 128 then return instances
      todo := inst.body :: inst.precond?.toList ++ todo
    if todo.isEmpty then break
  return instances

/-- Expose the same outer binders and premises for discovery and witness checking. -/
private def skolemizeGoal (fuel : Nat) (g : HolTerm) (varsAcc : List (String × HolTy)) (hypsAcc : List HolTerm) :
      List (String × HolTy) × List HolTerm × HolTerm :=
    match fuel with
    | 0 => (varsAcc, hypsAcc, g)
    | fuel' + 1 =>
      match g with
      | .forall v vt b => skolemizeGoal fuel' b (varsAcc ++ [(v, vt)]) hypsAcc
      | .imp p q => skolemizeGoal fuel' q varsAcc (hypsAcc ++ [p])
      | _ => (varsAcc, hypsAcc, g)

/-- Encode a `HammerTarget` (with MePo premise selection and goal skolemization) into an SMT-LIB2
    query script compatible with Z3 and cvc5.
    - When `wantModel = false`, emits `(check-sat)` + `(get-unsat-core)` for premise extraction.
    - When `wantModel = true`, emits `(check-sat)` + `(get-value …)` for just the exposed variables. -/
def encodeGoalToSmtLib2 (thy : HolTheory) (provedThms : List (String × Thm))
    (hyps : List (String × HolTerm)) (goal : HolTerm)
    (wantModel : Bool := false) (maxDefs : Nat := 32) (maxThms : Nat := 48) : SmtQuery := Id.run do
  let (skVars, skHyps, rawGoal) := skolemizeGoal 32 goal [] []
  let rawHyps := hyps.map Prod.snd ++ skHyps
  -- A projected witness need not interpret every quantified definition or lemma
  -- from the proof search. Inline one layer of unconditional calls after opening
  -- the binders; validate any resulting values against the *original* HOL goal.
  let inlineForModel (t : HolTerm) :=
    if !wantModel then t else
      match unfoldTermWithProof 32 thy (collectHolTermSymbols 128 t []) t with
      | .ok (body, eq) => if eq.hyps.isEmpty then body else t
      | .error _ => t
  let innerGoal := inlineForModel rawGoal
  let allHypTerms := rawHyps.map inlineForModel
  let (templates, selThms) := selectPremises thy (if wantModel then [] else provedThms) allHypTerms innerGoal maxDefs maxThms

  -- Collect all types appearing in the query (goal, hyps, selected defs, selected theorems)
  let roots := innerGoal :: allHypTerms ++ selThms.map (fun (_, th) => th.concl)
  let selDefs := smtInstances templates roots
  let baseTerms := roots ++ selDefs.map (·.body) ++ selDefs.filterMap (·.precond?)
  let defParamTys : List HolTy :=
    selDefs.flatMap (fun d => d.retTy :: d.params.map Prod.snd)
  let skVarTys : List HolTy := skVars.map Prod.snd
  let rawTys :=
    baseTerms.foldl (fun acc t => collectTermTypes 128 t acc) (defParamTys ++ skVarTys)
  let allTys := rawTys.foldl (fun acc ty => if acc.contains ty then acc else acc ++ [ty]) []

  let mut lines : List String := []
  if !wantModel then
    lines := lines ++ ["(set-option :produce-unsat-cores true)"]
  else
    lines := lines ++ ["(set-option :produce-models true)"]
  lines := lines ++ ["(set-logic ALL)"]

  -- 1. Declare custom sorts & datatypes
  let mut declaredSorts : List String := ["Int", "Bool", "Real", "String"]
  if allTys.contains .unit then
    lines := lines ++ ["(declare-datatypes ((XyUnit 0)) (((xy_unit))))"]
    declaredSorts := "XyUnit" :: declaredSorts

  -- Collect non-recursive / recursive concrete ADTs from `thy.adts` that appear in `allTys`
  let adtInstances : List (String × List HolTy) :=
    allTys.filterMap fun ty =>
      match ty with
      | .adt name args => some (name, args)
      | _ => none
  -- First declare any opaque / non-ADT / arrow / tvar / array / arena sorts
  for ty in allTys do
    let sName := smtSort ty
    if !declaredSorts.contains sName then
      match ty with
      | .adt name _ =>
        if (thy.findAdt name).isNone then
          lines := lines ++ [s!"(declare-sort {sName} 0)"]
          declaredSorts := sName :: declaredSorts
      | .tuple _ => pure ()
      | _ =>
        lines := lines ++ [s!"(declare-sort {sName} 0)"]
        declaredSorts := sName :: declaredSorts

  -- Emit `declare-datatypes` for concrete tuples
  for ty in allTys do
    match ty with
    | .tuple es =>
      let sName := smtSort ty
      if !declaredSorts.contains sName then
        let cname := smtCtorName "_Tuple" es "_Tuple"
        let fields := (List.range es.length).filterMap fun idx =>
          match es[idx]? with
          | some et => some s!"({smtProjName "_Tuple" es "_Tuple" idx} {smtSort et})"
          | none => none
        lines := lines ++ [s!"(declare-datatypes (({sName} 0)) ((({cname} {String.intercalate " " fields}))))"]
        declaredSorts := sName :: declaredSorts
    | _ => pure ()

  -- Emit `declare-datatypes` in a single mutually-aware block for all concrete registered ADTs
  let mut dtSorts : List String := []
  let mut dtBodies : List String := []
  for (adtName, adtArgs) in adtInstances do
    let sName := smtSort (.adt adtName adtArgs)
    if !declaredSorts.contains sName then
      match thy.findAdt adtName with
      | some adtDef =>
        if adtArgs.length == adtDef.typeParams.length && !adtDef.ctors.isEmpty then
          let tyEnv := adtDef.typeParams.zip adtArgs
          let ctorDecls := adtDef.ctors.map fun cdef =>
            let cname := smtCtorName adtName adtArgs cdef.name
            let fields := (List.range cdef.fieldTys.length).filterMap fun idx =>
              match cdef.fieldTys[idx]? with
              | some fty =>
                let instFty := match substHolTyChecked 64 tyEnv fty with | .ok t => t | .error _ => fty
                some s!"({smtProjName adtName adtArgs cdef.name idx} {smtSort instFty})"
              | none => none
            if fields.isEmpty then s!"({cname})"
            else s!"({cname} {String.intercalate " " fields})"
          dtSorts := dtSorts ++ [s!"({sName} 0)"]
          dtBodies := dtBodies ++ [s!"({String.intercalate " " ctorDecls})"]
          declaredSorts := sName :: declaredSorts
        else
          lines := lines ++ [s!"(declare-sort {sName} 0)"]
          declaredSorts := sName :: declaredSorts
      | none =>
        lines := lines ++ [s!"(declare-sort {sName} 0)"]
        declaredSorts := sName :: declaredSorts
  if !dtSorts.isEmpty then
    lines := lines ++ [s!"(declare-datatypes ({String.intercalate " " dtSorts}) ({String.intercalate " " dtBodies}))"]

  -- 2. Declare `Array` ops & core axioms for every concrete `Array ety` sort in the query
  let arrElemTys : List HolTy :=
    allTys.filterMap fun ty => match ty with | .array ety => some ety | _ => none
  let mut premMap : List (String × PremiseRef) := []
  for ety in arrElemTys do
    let eId := smtSortId 8 ety
    let eSort := smtSort ety
    let aSort := smtSort (.array ety)
    lines := lines ++
      [ s!"(declare-fun xy_arr_len_{eId} ({aSort}) Int)"
      , s!"(declare-fun xy_arr_get_{eId} ({aSort} Int) {eSort})"
      , s!"(declare-fun xy_arr_set_{eId} ({aSort} Int {eSort}) {aSort})"
      , s!"(declare-fun xy_arr_push_{eId} ({aSort} {eSort}) {aSort})"
      , s!"(declare-fun xy_arr_rep_{eId} (Int {eSort}) {aSort})"
      , s!"(declare-fun xy_arr_swap_{eId} ({aSort} Int Int) {aSort})"
      , s!"(assert (! (forall ((a {aSort})) (<= 0 (xy_arr_len_{eId} a))) :named ax_arr_nonneg_{eId}))"
      , s!"(assert (! (forall ((a {aSort}) (i Int) (v {eSort})) (=> (and (<= 0 i) (< i (xy_arr_len_{eId} a))) (= (xy_arr_len_{eId} (xy_arr_set_{eId} a i v)) (xy_arr_len_{eId} a)))) :named ax_arr_lenset_{eId}))"
      , s!"(assert (! (forall ((a {aSort}) (i Int) (v {eSort}) (j Int)) (=> (and (<= 0 i) (< i (xy_arr_len_{eId} a)) (<= 0 j) (< j (xy_arr_len_{eId} a))) (= (xy_arr_get_{eId} (xy_arr_set_{eId} a i v) j) (ite (= j i) v (xy_arr_get_{eId} a j))))) :named ax_arr_getset_{eId}))"
      , s!"(assert (! (forall ((a {aSort}) (v {eSort})) (= (xy_arr_len_{eId} (xy_arr_push_{eId} a v)) (+ (xy_arr_len_{eId} a) 1))) :named ax_arr_lenpush_{eId}))"
      , s!"(assert (! (forall ((a {aSort}) (v {eSort}) (j Int)) (=> (and (<= 0 j) (< j (+ (xy_arr_len_{eId} a) 1))) (= (xy_arr_get_{eId} (xy_arr_push_{eId} a v) j) (ite (= j (xy_arr_len_{eId} a)) v (xy_arr_get_{eId} a j))))) :named ax_arr_getpush_{eId}))"
      , s!"(assert (! (forall ((n Int) (v {eSort})) (=> (<= 0 n) (= (xy_arr_len_{eId} (xy_arr_rep_{eId} n v)) n))) :named ax_arr_lenrep_{eId}))"
      , s!"(assert (! (forall ((n Int) (v {eSort}) (j Int)) (=> (and (<= 0 n) (<= 0 j) (< j n)) (= (xy_arr_get_{eId} (xy_arr_rep_{eId} n v) j) v))) :named ax_arr_getrep_{eId}))"
      , s!"(assert (! (forall ((a {aSort}) (i Int) (j Int)) (=> (and (<= 0 i) (< i (xy_arr_len_{eId} a)) (<= 0 j) (< j (xy_arr_len_{eId} a))) (= (xy_arr_len_{eId} (xy_arr_swap_{eId} a i j)) (xy_arr_len_{eId} a)))) :named ax_arr_lenswap_{eId}))"
      , s!"(assert (! (forall ((a {aSort}) (i Int) (j Int) (k Int)) (=> (and (<= 0 i) (< i (xy_arr_len_{eId} a)) (<= 0 j) (< j (xy_arr_len_{eId} a)) (<= 0 k) (< k (xy_arr_len_{eId} a))) (= (xy_arr_get_{eId} (xy_arr_swap_{eId} a i j) k) (ite (= k i) (xy_arr_get_{eId} a j) (ite (= k j) (xy_arr_get_{eId} a i) (xy_arr_get_{eId} a k)))))) :named ax_arr_getswap_{eId}))"
      ]

  -- 3. Declare all user/uninterpreted function symbols referenced in the query
  let mut declaredFns : List String := []
  for ty in allTys do
    if let .arrow a b := ty then
      let op := smtApply ty
      if !declaredFns.contains op then
        lines := lines ++ [s!"(declare-fun {op} ({smtSort ty} {smtSort a}) {smtSort b})"]
        declaredFns := op :: declaredFns
  for d in selDefs do
    let fnSym := smtFn d.name (defType d)
    if !declaredFns.contains fnSym then
      let pSorts := String.intercalate " " (d.params.map (fun (_, pt) => smtSort pt))
      lines := lines ++ [s!"(declare-fun {fnSym} ({pSorts}) {smtSort d.retTy})"]
      declaredFns := fnSym :: declaredFns
  let extraConsts := baseTerms.foldl (fun acc t => collectConstApps 128 t acc) []
  for (cname, ps, rty) in extraConsts do
    let fnSym := smtFn cname (ps.foldr HolTy.arrow rty)
    if !declaredFns.contains fnSym then
      let pSorts := String.intercalate " " (ps.map smtSort)
      lines := lines ++ [s!"(declare-fun {fnSym} ({pSorts}) {smtSort rty})"]
      declaredFns := fnSym :: declaredFns

  -- 4. Declare free variables (including skolemized goal quantifiers!)
  let freeVarPairs : List (String × HolTy) :=
    let fromGoalHyps := (rawGoal :: rawHyps).foldl (fun acc t =>
      match freeVarTypesChecked 512 t with
      | .ok vs => vs.foldl (fun a (vn, vt) => if a.any (·.1 == vn) then a else a ++ [(vn, vt)]) acc
      | .error _ => acc) []
    skVars.foldl (fun a (vn, vt) => if a.any (·.1 == vn) then a else a ++ [(vn, vt)]) fromGoalHyps
  let mut skolemMap : List (String × String) := []
  for (vn, vt) in freeVarPairs do
    let smtV := smtIdent "v_" vn
    lines := lines ++ [s!"(declare-const {smtV} {smtSort vt})"]
    skolemMap := skolemMap ++ [(smtV, vn)]

  -- 5. Assert selected function definitions with `:named def_<idx>`
  let mut defIdx : Nat := 0
  for d in selDefs do
    let tag := s!"def_{defIdx}"
    defIdx := defIdx + 1
    premMap := premMap ++ [(tag, .defPrem d.name)]
    let fnSym := smtFn d.name (defType d)
    let ren := d.params.map (fun (pn, _) => (pn, smtIdent "p_" pn))
    let lhs :=
      if d.params.isEmpty then fnSym
      else s!"({fnSym} {String.intercalate " " (ren.map Prod.snd)})"
    let rhs := smtTerm 128 ren d.body
    let eqBody :=
      match d.precond? with
      | none => s!"(= {lhs} {rhs})"
      | some pre => s!"(=> {smtTerm 128 ren pre} (= {lhs} {rhs}))"
    let fullFormula :=
      if d.params.isEmpty then eqBody
      else
        let binders := String.intercalate " " (d.params.map fun (pn, pt) => s!"({smtIdent "p_" pn} {smtSort pt})")
        s!"(forall ({binders}) {eqBody})"
    lines := lines ++ [s!"(assert (! {fullFormula} :named {tag}))"]

  -- 6. Assert selected proved theorems with `:named thm_<idx>`
  let mut thmIdx : Nat := 0
  for (tname, th) in selThms do
    let tag := s!"thm_{thmIdx}"
    thmIdx := thmIdx + 1
    premMap := premMap ++ [(tag, .thmPrem tname)]
    lines := lines ++ [s!"(assert (! {smtTerm 128 [] th.concl} :named {tag}))"]

  -- 7. Assert local hypotheses & skolemized antecedents
  let mut hypIdx : Nat := 0
  for h in allHypTerms do
    let tag := s!"hyp_{hypIdx}"
    hypIdx := hypIdx + 1
    premMap := premMap ++ [(tag, .hypPrem tag)]
    lines := lines ++ [s!"(assert (! {smtTerm 128 [] h} :named {tag}))"]

  -- 8. Assert negated goal & check-sat
  lines := lines ++ [s!"(assert (! (not {smtTerm 128 [] innerGoal}) :named __goal_neg))"]
  lines := lines ++ ["(check-sat)"]
  if wantModel then
    if !skolemMap.isEmpty then
      lines := lines ++ [s!"(get-value ({String.intercalate " " (skolemMap.map Prod.fst)}))"]
  else
    lines := lines ++ ["(get-unsat-core)"]
  return { script := String.intercalate "\n" lines ++ "\n"
         , premiseMap := premMap
         , skolemVars := skolemMap
         , selectedDefs := (selDefs.map (·.name)).eraseDups
         , selectedThms := selThms.map Prod.fst }

/-! ### 5. SMT-LIB2 Output & Counterexample Model Parsers -/

def splitSexprTokens (s : String) : List String :=
  let rec go (cs : List Char) (cur : List Char) (acc : List String) : List String :=
    match cs with
    | [] =>
      let acc' := if cur.isEmpty then acc else String.ofList cur.reverse :: acc
      acc'.reverse
    | c :: rest =>
      if c == '(' || c == ')' || c == ' ' || c == '\t' || c == '\r' || c == '\n' then
        let acc' := if cur.isEmpty then acc else String.ofList cur.reverse :: acc
        go rest [] acc'
      else
        go rest (c :: cur) acc
  go s.toList [] []

/-- Parse `unsat` + `(get-unsat-core)` or `sat` from Z3 / cvc5 stdout. -/
def parseSmtOutput (premiseMap : List (String × PremiseRef)) (stdout : String) : SolverOutcome :=
  let nonEmpty :=
    (stdout.splitOn "\n").filterMap fun ln =>
      let tr := ln.trimAscii.toString
      if tr.isEmpty then none else some tr
  match nonEmpty with
  | [] => .unknown "empty solver output"
  | first :: rest =>
    if first == "unsat" then
      let coreToks := splitSexprTokens (String.intercalate " " rest)
      let (defs, thms) :=
        coreToks.foldl (fun (acc : List String × List String) tok =>
          match premiseMap.find? (fun (k, _) => k == tok) with
          | some (_, .defPrem dn) => (addUniqueStr acc.1 dn, acc.2)
          | some (_, .thmPrem tn) => (acc.1, addUniqueStr acc.2 tn)
          | _ => acc) ([], [])
      .unsat defs thms
    else if first == "sat" then
      .sat (String.intercalate "\n" rest)
    else
      .unknown first

/-- Parse only complete, scalar `get-value` replies. A second `sat` is essential:
    `unknown` can come with plausible-looking assignments and a timeout is not a value. -/
private def projectedValues (stdout : String) (expected : Nat) : Option (List (String × String)) := do
  let toks := (((stdout.replace "(" " ( ").replace ")" " ) ").replace "\n" " ").replace "\t" " "
  let toks := ((toks.replace "\r" " ").splitOn " ").filter (!·.isEmpty)
  let rec pairs : Nat -> List String -> Option (List (String × String))
    | 0, [")"] => some []
    | count+1, "(" :: name :: "(" :: "-" :: n :: ")" :: ")" :: rest => do
      guard (n.length <= 512 && n.toNat?.isSome)
      return (name, "-" ++ n) :: (<- pairs count rest)
    | count+1, "(" :: name :: v :: ")" :: rest => do
      guard (v.length <= 512 && (v == "true" || v == "false" || v.toInt?.isSome))
      return (name, v) :: (<- pairs count rest)
    | _, _ => none
  let "sat" :: "(" :: rest := toks | none
  pairs expected rest

/-- Only names registered by the exporter can reach the user. -/
def parseSmtModelBindings (skolemVars : List (String × String)) (modelStdout : String) :
    List (String × String) :=
  ((projectedValues modelStdout skolemVars.length).getD []).filterMap fun (name, value) =>
    match skolemVars.find? (fun (sn, _) => sn == name) with
    | some (_, original) => if value.isEmpty then none else some (original, value)
    | none => none

/-- Accept a witness only if the kernel proves *all* local hypotheses, all exposed
    antecedents, and the negated conclusion at those values, from no assumptions.
    In particular, do not supply the hypotheses to the tactic as unverified facts. -/
def validateHammerWitness (target : HammerTarget) (bindings : List (String × String)) :
    Except String Unit := do
  let (vars, premises, conclusion) := skolemizeGoal 32 target.goal [] []
  let facts := target.hyps.map Prod.snd ++ premises
  let claim := facts.foldr HolTerm.and (.not conclusion)
  let free <- freeVarTypesChecked 512 claim
  let outer <- freeVarNamesChecked 512 (target.hyps.foldr (fun h t => HolTerm.and h.2 t) target.goal)
  let names := vars.map Prod.fst ++ outer
  if names.eraseDups.length != names.length then throw "shadowed variable in model"
  if bindings.length != names.length || (bindings.map Prod.fst).eraseDups.length != bindings.length then
    throw "missing or duplicate model values"
  let values <- names.mapM fun name => do
    let some (_, value) := bindings.find? (·.1 == name) | throw "missing model value"
    let some (_, ty) := (vars ++ free).find? (·.1 == name) | throw "unknown model variable"
    match ty, value with
    | .bool, "true" => pure (name, HolTerm.boolLit true)
    | .bool, "false" => pure (name, HolTerm.boolLit false)
    | .int, v =>
      let some i := v.toInt? | throw "invalid integer witness"
      pure (name, HolTerm.intLit i)
    | _, _ => throw "unsupported model type"
  let ground <- substManyChecked 1024 values claim
  if !(<- freeVarNamesChecked 1024 ground).isEmpty then throw "open witness"
  let (defs, _) := selectPremises target.theory [] [] ground
  let th <- tacticSimp target.theory (defs.map (·.name)) [] ground
  if !th.hyps.isEmpty || !alphaEq 1024 th.concl ground then throw "witness did not close"

end Xylem.Pure
