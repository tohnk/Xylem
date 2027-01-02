import Xylem.Core.HolKernel
import Xylem.Pure.SmtExport

namespace Xylem.Pure

open Xylem.Core

/-!
Pure Layer 2 typed TPTP (`tff`) and untyped first-order (`fof`) exporter and
SZS/TSTP proof-premise extractor for first-order ATPs (`vampire`, `eprover`, `zipperposition`, `spass`).
- Pure, total, zero IO, zero `partial`/`unsafe`/`panic!`.
- **UNTRUSTED ORACLE LAYER:** Only used to discover used axiom/lemma subsets from refutation proofs;
  every proof MUST be reconstructed inside `Xylem.Core.HolKernel`!
-/

structure TptpQuery where
  script : String
  premiseMap : List (String × PremiseRef)
  selectedDefs : List String
  selectedThms : List String
  deriving Repr

def sanitizeTptpChar (c : Char) : String :=
  if ('a' <= c && c <= 'z') || ('A' <= c && c <= 'Z') || ('0' <= c && c <= '9') || c == '_' then
    String.singleton c
  else if c == '.' then "_dot_"
  else s!"_x{c.toNat}_"

def tptpLower (prefix_ name : String) : String :=
  -- TPTP constants/functions/types must start with lowercase letter
  s!"{prefix_}{String.join (name.toList.map sanitizeTptpChar)}"

def tptpVar (name : String) : String :=
  -- TPTP quantified variables MUST start with uppercase letter
  s!"V_{String.join (name.toList.map sanitizeTptpChar)}"

private def tptpSort (fuel : Nat) (ty : HolTy) : String :=
  match fuel with
  | 0 => "xy_opaque"
  | fuel' + 1 =>
    match ty with
    | .int => "$int"
    | .bool => "$o"
    | .byte => "$int"
    | .char => "$int"
    | .float => "$real"
    | .string => "xy_string"
    | .unit => "xy_unit"
    | .array e => s!"xy_arr_{tptpLower "" (smtSortId 8 e)}"
    | .arena e => s!"xy_arn_{tptpLower "" (smtSortId 8 e)}"
    | .tuple es => s!"xy_tup_{es.length}_{String.intercalate "_" (es.map (fun t => tptpLower "" (smtSortId 8 t)))}"
    | .adt name args =>
      let base := tptpLower "xy_adt_" name
      if args.isEmpty then base
      else s!"{base}_{String.intercalate "_" (args.map (fun t => tptpLower "" (smtSortId 8 t)))}"
    | .tvar v => tptpLower "xy_tv_" v
    | .arrow a b => s!"xy_fun_{tptpLower "" (tptpSort fuel' a)}_{tptpLower "" (tptpSort fuel' b)}"

private def binder (fof : Bool) (v : String) (ty : HolTy) : String :=
  if fof then tptpVar v else s!"{tptpVar v} : {tptpSort 8 ty}"

-- E and SPASS use the untyped equality fragment: arithmetic becomes uninterpreted
-- symbols, not a claim about machine integers. A refutation can only suggest facts.
private def tptpTerm (fof : Bool) (fuel : Nat) (boundVars : List (String × String)) (t : HolTerm) : String :=
  let lookupVar (n : String) : String :=
    match boundVars.find? (fun (k, _) => k == n) with
    | some (_, vn) => vn
    | none => tptpLower "sk_" n
  match fuel with
  | 0 => "$true"
  | fuel' + 1 =>
    let op (n : String) := if fof then "xy_" ++ n else "$" ++ n
    let render := tptpTerm fof fuel' boundVars
    match t with
    | .app (.const "Array.length" (.arrow (.array ety) .int)) a =>
      s!"xy_arr_len_{tptpLower "" (smtSortId 8 ety)}({render a})"
    | .app (.app (.const "Array.get" (.arrow (.array ety) (.arrow .int _))) a) i =>
      s!"xy_arr_get_{tptpLower "" (smtSortId 8 ety)}({render a}, {render i})"
    | .app (.app (.app (.const "Array.set" (.arrow (.array ety) _)) a) i) v =>
      s!"xy_arr_set_{tptpLower "" (smtSortId 8 ety)}({render a}, {render i}, {render v})"
    | .app (.app (.const "Array.push" (.arrow (.array ety) _)) a) v =>
      s!"xy_arr_push_{tptpLower "" (smtSortId 8 ety)}({render a}, {render v})"
    | .app (.app (.const "Array.replicate" (.arrow .int (.arrow ety _))) n) v =>
      s!"xy_arr_rep_{tptpLower "" (smtSortId 8 ety)}({render n}, {render v})"
    | .app (.app (.app (.const "Array.swap" (.arrow (.array ety) _)) a) i) j =>
      s!"xy_arr_swap_{tptpLower "" (smtSortId 8 ety)}({render a}, {render i}, {render j})"
    | .var n _ => lookupVar n
    | .const n _ => tptpLower "fn_" n
    | .intLit n => if fof then tptpLower "num_" (toString n) else if n >= 0 then s!"{n}" else s!"{op "uminus"}({-n})"
    | .boolLit true => "$true"
    | .boolLit false => "$false"
    | .charLit c => if fof then s!"char_{c.toNat}" else s!"{c.toNat}"
    | .strLit s => tptpLower "str_" s
    | .floatLit raw _ => if fof then tptpLower "real_" raw else raw
    | .eq l r =>
      if holTermTy? 128 l == some .bool then
        s!"({render l} <=> {render r})"
      else
        s!"({render l} = {render r})"
    | .not p => s!"(~ ({render p}))"
    | .and l r => s!"({render l} & {render r})"
    | .or l r => s!"({render l} | {render r})"
    | .imp l r => s!"({render l} => {render r})"
    | .ite c a b =>
      if holTermTy? 128 a == some .bool then
        s!"(({render c} => {render a}) & ((~ {render c}) => {render b}))"
      else
        s!"{op "ite"}({render c}, {render a}, {render b})"
    | .add l r => s!"{op "sum"}({render l}, {render r})"
    | .sub l r => s!"{op "difference"}({render l}, {render r})"
    | .mul l r => s!"{op "product"}({render l}, {render r})"
    | .ediv l r => s!"{op "quotient_e"}({render l}, {render r})"
    | .emod l r => s!"{op "remainder_e"}({render l}, {render r})"
    | .neg a => s!"{op "uminus"}({render a})"
    | .lt l r => s!"{op "less"}({render l}, {render r})"
    | .le l r => s!"{op "lesseq"}({render l}, {render r})"
    | .forall v vt b =>
      let tv := tptpVar v
      s!"(! [{binder fof v vt}] : ({tptpTerm fof fuel' ((v, tv) :: boundVars) b}))"
    | .exists v vt b =>
      let tv := tptpVar v
      s!"(? [{binder fof v vt}] : ({tptpTerm fof fuel' ((v, tv) :: boundVars) b}))"
    | .ctorApp adt cn args _ =>
      let cSym := tptpLower s!"ctor_{adt}_" cn
      if args.isEmpty then cSym
      else s!"{cSym}({String.intercalate ", " (args.map render)})"
    | .app _ _ =>
      let rec collectSpine (cur : HolTerm) (acc : List HolTerm) : HolTerm × List HolTerm :=
        match cur with
        | .app f a => collectSpine f (a :: acc)
        | h => (h, acc)
      let (head, args) := collectSpine t []
      match head with
      | .const fn _ =>
        let rArgs := args.map render
        if rArgs.isEmpty then tptpLower "fn_" fn
        else s!"{tptpLower "fn_" fn}({String.intercalate ", " rArgs})"
      | _ =>
        args.foldl (fun acc a => s!"xy_apply({acc}, {render a})") (render head)
    | _ => "xy_opaque_term"

private def collectTptpTypes (fuel : Nat) (t : HolTerm) (acc : List HolTy) : List HolTy :=
  let addTy (xs : List HolTy) (ty : HolTy) := if xs.contains ty then xs else xs ++ [ty]
  match fuel with
  | 0 => acc
  | fuel' + 1 =>
    match t with
    | .var _ ty | .const _ ty => addTy acc ty
    | .lam _ ty b | .forall _ ty b | .exists _ ty b => collectTptpTypes fuel' b (addTy acc ty)
    | .app f a | .eq f a | .and f a | .or f a | .imp f a
    | .add f a | .sub f a | .mul f a | .ediv f a | .emod f a
    | .lt f a | .le f a =>
      collectTptpTypes fuel' a (collectTptpTypes fuel' f acc)
    | .not a | .neg a => collectTptpTypes fuel' a acc
    | .ite c a b =>
      collectTptpTypes fuel' b (collectTptpTypes fuel' a (collectTptpTypes fuel' c acc))
    | .ctorApp _ _ args ty => args.foldl (fun st x => collectTptpTypes fuel' x st) (addTy acc ty)
    | .matchCtor s _ arms ty =>
      arms.foldl (fun st (_, _, b) => collectTptpTypes fuel' b st) (collectTptpTypes fuel' s (addTy acc ty))
    | _ => acc

/-- Encode a `HammerTarget` into typed TPTP or an untyped FOF abstraction for E/SPASS. -/
def encodeGoalToTptp (thy : HolTheory) (provedThms : List (String × Thm))
    (hyps : List (String × HolTerm)) (goal : HolTerm)
    (maxDefs : Nat := 32) (maxThms : Nat := 48) (fof := false) : TptpQuery := Id.run do
  let hypTerms := hyps.map Prod.snd
  let (selDefs, selThms) := selectPremises thy provedThms hypTerms goal maxDefs maxThms
  let lang := if fof then "fof" else "tff"
  let mut lines : List String := [s!"% Xylem Sledgehammer TPTP {lang} export (untrusted oracle)"]
  if !fof then
    let allTerms := goal :: hypTerms ++ selThms.map (fun (_, th) => th.concl) ++ selDefs.map (·.body)
    let allTys :=
      allTerms.foldl (fun acc t => collectTptpTypes 128 t acc)
        (selDefs.flatMap (fun d => d.retTy :: d.params.map Prod.snd))

    let mut declaredSorts : List String := ["$int", "$o", "$real"]
    let mut tyIdx : Nat := 0
    for ty in allTys do
      let s := tptpSort 8 ty
      if !declaredSorts.contains s then
        lines := lines ++ [s!"tff(ty_{tyIdx}, type, {s} : $tType)."]
        tyIdx := tyIdx + 1
        declaredSorts := s :: declaredSorts

    -- Declare function signatures for selected defs
    let mut fnIdx : Nat := 0
    let mut declaredFns : List String := []
    for d in selDefs do
      let sym := tptpLower "fn_" d.name
      if !declaredFns.contains sym then
        let sig :=
          if d.params.isEmpty then tptpSort 8 d.retTy
          else
            let ps := String.intercalate " * " (d.params.map (fun (_, pt) => tptpSort 8 pt))
            if d.params.length == 1 then s!"{ps} > {tptpSort 8 d.retTy}"
            else s!"({ps}) > {tptpSort 8 d.retTy}"
        lines := lines ++ [s!"tff(fn_{fnIdx}, type, {sym} : {sig})."]
        fnIdx := fnIdx + 1
        declaredFns := sym :: declaredFns

    -- Declare free variables as Skolem constants
    let freeVars :=
      (goal :: hypTerms).foldl (fun acc t =>
        match freeVarTypesChecked 512 t with
        | .ok vs => vs.foldl (fun a (vn, vt) => if a.any (·.1 == vn) then a else a ++ [(vn, vt)]) acc
        | .error _ => acc) []
    let mut skIdx : Nat := 0
    for (vn, vt) in freeVars do
      lines := lines ++ [s!"tff(sk_{skIdx}, type, {tptpLower "sk_" vn} : {tptpSort 8 vt})."]
      skIdx := skIdx + 1

  -- Emit named axioms for selected defs & proved theorems
  let mut premMap : List (String × PremiseRef) := []
  let mut defIdx : Nat := 0
  for d in selDefs do
    let tag := s!"def_{defIdx}"
    defIdx := defIdx + 1
    premMap := premMap ++ [(tag, .defPrem d.name)]
    let sym := tptpLower "fn_" d.name
    let bvs := d.params.map (fun (pn, _) => (pn, tptpVar pn))
    let lhs :=
      if d.params.isEmpty then sym
      else s!"{sym}({String.intercalate ", " (bvs.map Prod.snd)})"
    -- FOF cannot pass a predicate (the guard) as an argument to a function.
    -- Split the defining equation into guarded equations under the same binders.
    let rec equation (body : HolTerm) : String :=
      match body with
      | .ite c yes no =>
        let guard := tptpTerm fof 128 bvs c
        s!"(({guard} => {equation yes}) & ((~ {guard}) => {equation no}))"
      | _ => s!"({lhs} = {tptpTerm fof 128 bvs body})"
    let eqF :=
      if d.retTy == .bool then s!"({lhs} <=> {tptpTerm fof 128 bvs d.body})"
      else if fof then equation d.body
      else s!"({lhs} = {tptpTerm fof 128 bvs d.body})"
    let bodyF :=
      match d.precond? with
      | none => eqF
      | some pre => s!"(({tptpTerm fof 128 bvs pre}) => {eqF})"
    let fullF :=
      if d.params.isEmpty then bodyF
      else
        let binders := String.intercalate ", " (d.params.map fun (pn, pt) => binder fof pn pt)
        s!"(! [{binders}] : {bodyF})"
    lines := lines ++ [s!"{lang}({tag}, axiom, {fullF})."]

  let mut thmIdx : Nat := 0
  for (tname, th) in selThms do
    let tag := s!"thm_{thmIdx}"
    thmIdx := thmIdx + 1
    premMap := premMap ++ [(tag, .thmPrem tname)]
    lines := lines ++ [s!"{lang}({tag}, axiom, {tptpTerm fof 128 [] th.concl})."]

  let mut hypIdx : Nat := 0
  for h in hypTerms do
    let tag := s!"hyp_{hypIdx}"
    hypIdx := hypIdx + 1
    premMap := premMap ++ [(tag, .hypPrem tag)]
    lines := lines ++ [s!"{lang}({tag}, axiom, {tptpTerm fof 128 [] h})."]

  lines := lines ++ [s!"{lang}(goal, conjecture, {tptpTerm fof 128 [] goal})."]
  return { script := String.intercalate "\n" lines ++ "\n"
         , premiseMap := premMap
         , selectedDefs := selDefs.map (·.name)
         , selectedThms := selThms.map Prod.fst }

/-- Parse SZS status and TSTP referenced axiom names (`def_N` / `thm_N`) or SPASS formula references. -/
def parseTptpOutput (premiseMap : List (String × PremiseRef)) (stdout : String) : SolverOutcome :=
  let hasSub (needle : String) : Bool := (stdout.splitOn needle).length > 1
  if hasSub "SZS status Theorem" || hasSub "SZS status Unsatisfiable" || hasSub "SPASS beiseite: Proof found." then
    let spassUsed := (stdout.splitOn "\n").findSome? fun ln =>
      if ln.startsWith "Formulae used in the proof :" then some (ln.splitOn " ") else none
    let addUnique (xs : List String) (s : String) := if xs.contains s then xs else xs ++ [s]
    let (defs, thms) :=
      premiseMap.foldl (fun (acc : List String × List String) (tag, ref) =>
        -- Check whether `tag` appears in a TSTP `file(..., <tag>)` or `tff(<tag>,` reference
        let mentioned := hasSub s!", {tag})" || hasSub s!",{tag})" || hasSub s!"({tag}," ||
          hasSub s!",'{tag}')" || (spassUsed.getD []).contains tag
        if mentioned then
          match ref with
          | .defPrem dn => (addUnique acc.1 dn, acc.2)
          | .thmPrem tn => (acc.1, addUnique acc.2 tn)
          | _ => acc
        else acc) ([], [])
    .unsat defs thms
  else if hasSub "SZS status CounterSatisfiable" || hasSub "SZS status Satisfiable" then
    .sat "CounterSatisfiable (run Z3/cvc5 for concrete counterexample values)"
  else
    .unknown "no SZS Theorem status reported"

end Xylem.Pure
