import Xylem.Core.Int64

namespace Xylem.Core

/-!
Built-in LCF-style Higher-Order Logic (HOL) Kernel for Xylem v1 (SPEC.md Section 7).
- Pure, total, proof-friendly Lean 4 (zero `Id.run`, zero `let mut`, zero `partial`).
- Opaque `Thm` type (`private mk ::`): NO external module can construct a `Thm` except through
  the verified primitive inference rules below.
- Fail-closed throughout:
  * All variable-collection, substitution, alpha-equivalence, key-encoding, and typing helpers
    return explicit `.error` on fuel exhaustion (zero silent `| 0 => t` or `| 0 => []` fallbacks).
  * Scoped free-variable typing enforces that every variable name carries a single consistent
    `HolTy` across hypotheses and conclusions.
  * Injective length-prefixed structural term keys (`holTermKeyChecked`) prevent any lossy
    `render` collisions in the linear arithmetic solver (`HolLin`).
  * Finite-only `.floatLit` enforcement (`!isNaN && !isInf`) in typing and `alphaEq`.
  * Theory-aware `.ctorApp`/`.matchCtor` validation in `Thm.matchReduce` and `Thm.defUnfold`.
  * Strict positivity + eigenvariable freshness against BOTH `outerHyps` AND `goal` in
    `Thm.adtInduction`.
  * Domain-guarded `Thm.defUnfold` for `requires`-guarded recursive (`decreases`) functions.
-/

inductive HolTy where
  | bool
  | int
  | byte
  | float
  | char
  | string
  | unit
  | array (elem : HolTy)
  | arena (elem : HolTy)
  | tuple (elems : List HolTy)
  | adt (name : String) (args : List HolTy)
  | arrow (dom cod : HolTy)
  | tvar (name : String)
  deriving Repr

mutual
  def HolTy.beq : HolTy -> HolTy -> Bool
    | .bool, .bool => true
    | .int, .int => true
    | .byte, .byte => true
    | .float, .float => true
    | .char, .char => true
    | .string, .string => true
    | .unit, .unit => true
    | .array a, .array b => HolTy.beq a b
    | .arena a, .arena b => HolTy.beq a b
    | .tuple as, .tuple bs => HolTy.beqList as bs
    | .adt na as, .adt nb bs => na == nb && HolTy.beqList as bs
    | .arrow d1 c1, .arrow d2 c2 => HolTy.beq d1 d2 && HolTy.beq c1 c2
    | .tvar n1, .tvar n2 => n1 == n2
    | _, _ => false

  def HolTy.beqList : List HolTy -> List HolTy -> Bool
    | [], [] => true
    | a :: as, b :: bs => HolTy.beq a b && HolTy.beqList as bs
    | _, _ => false
end

instance : BEq HolTy := ⟨HolTy.beq⟩

def HolTy.render : HolTy -> String :=
  let rec go (fuel : Nat) (t : HolTy) : String :=
    match fuel with
    | 0 => "..."
    | fuel' + 1 =>
      match t with
      | .bool => "Bool"
      | .int => "Int"
      | .byte => "Byte"
      | .float => "Float"
      | .char => "Char"
      | .string => "String"
      | .unit => "Unit"
      | .array e => s!"(Array {go fuel' e})"
      | .arena e => s!"(Arena {go fuel' e})"
      | .tuple es => "(" ++ String.intercalate ", " (es.map (go fuel')) ++ ")"
      | .adt name [] => name
      | .adt name args => s!"({name} {String.intercalate " " (args.map (go fuel'))})"
      | .arrow a b => s!"({go fuel' a} -> {go fuel' b})"
      | .tvar n => n
  go 64

/-- Simply-typed Higher-Order Logic term language. -/
inductive HolTerm where
  | var (name : String) (ty : HolTy)
  | const (name : String) (ty : HolTy)
  | boolLit (val : Bool)
  | charLit (val : Char)
  | intLit (val : Int)
  | strLit (val : String)
  | floatLit (raw : String) (val : Float)
  | app (fn arg : HolTerm)
  | lam (param : String) (paramTy : HolTy) (body : HolTerm)
  | eq (lhs rhs : HolTerm)
  | not (p : HolTerm)
  | and (lhs rhs : HolTerm)
  | or (lhs rhs : HolTerm)
  | imp (lhs rhs : HolTerm)
  | ite (cond onTrue onFalse : HolTerm)
  | forall (param : String) (paramTy : HolTy) (body : HolTerm)
  | exists (param : String) (paramTy : HolTy) (body : HolTerm)
  | add (lhs rhs : HolTerm)
  | sub (lhs rhs : HolTerm)
  | mul (lhs rhs : HolTerm)
  | ediv (lhs rhs : HolTerm)
  | emod (lhs rhs : HolTerm)
  | neg (arg : HolTerm)
  | lt (lhs rhs : HolTerm)
  | le (lhs rhs : HolTerm)
  | ctorApp (adtName ctorName : String) (args : List HolTerm) (ty : HolTy)
  | matchCtor (scrut : HolTerm) (adtName : String)
      (arms : List (String × List (String × HolTy) × HolTerm)) (resTy : HolTy)
  deriving Repr

def HolTerm.gt (a b : HolTerm) : HolTerm := .lt b a
def HolTerm.ge (a b : HolTerm) : HolTerm := .le b a
def HolTerm.neq (a b : HolTerm) : HolTerm := .not (.eq a b)

def HolTerm.inI64 (t : HolTerm) : HolTerm :=
  .and (.le (.intLit i64Min) t) (.le t (.intLit i64Max))

def HolTerm.byteToInt (t : HolTerm) : HolTerm :=
  .app (.const "Byte.toInt" (.arrow .byte .int)) t

def HolTerm.inByte (t : HolTerm) : HolTerm :=
  .and (.le (.intLit 0) (.byteToInt t)) (.le (.byteToInt t) (.intLit 255))

def HolTerm.isFinite (t : HolTerm) : HolTerm :=
  .app (.const "Float.isFinite" (.arrow .float .bool)) t

def HolTerm.floatLe (a b : HolTerm) : HolTerm :=
  .app (.app (.const "Float.le" (.arrow .float (.arrow .float .bool))) a) b

def HolTerm.floatLt (a b : HolTerm) : HolTerm :=
  .app (.app (.const "Float.lt" (.arrow .float (.arrow .float .bool))) a) b

def HolTerm.floatAdd (a b : HolTerm) : HolTerm :=
  .app (.app (.const "Float.add" (.arrow .float (.arrow .float .float))) a) b

def HolTerm.floatSub (a b : HolTerm) : HolTerm :=
  .app (.app (.const "Float.sub" (.arrow .float (.arrow .float .float))) a) b

def HolTerm.floatMul (a b : HolTerm) : HolTerm :=
  .app (.app (.const "Float.mul" (.arrow .float (.arrow .float .float))) a) b

def HolTerm.floatDiv (a b : HolTerm) : HolTerm :=
  .app (.app (.const "Float.div" (.arrow .float (.arrow .float .float))) a) b

def HolTerm.floatNeg (a : HolTerm) : HolTerm :=
  .app (.const "Float.neg" (.arrow .float .float)) a

def HolTerm.floatAbs (a : HolTerm) : HolTerm :=
  .app (.const "Float.abs" (.arrow .float .float)) a

def HolTerm.floatSqrt (a : HolTerm) : HolTerm :=
  .app (.const "Float.sqrt" (.arrow .float .float)) a

def HolTerm.floatFromInt (a : HolTerm) : HolTerm :=
  .app (.const "Float.fromInt" (.arrow .int .float)) a

def HolTerm.arrLen (elemTy : HolTy) (arr : HolTerm) : HolTerm :=
  .app (.const "Array.length" (.arrow (.array elemTy) .int)) arr

def HolTerm.arnLen (elemTy : HolTy) (arn : HolTerm) : HolTerm :=
  .app (.const "Arena.len" (.arrow (.arena elemTy) .int)) arn

def HolTerm.strLen (s : HolTerm) : HolTerm :=
  .app (.const "String.length" (.arrow .string .int)) s

def HolTerm.mkAppChain (fn : HolTerm) (args : List HolTerm) : HolTerm :=
  args.foldl (fun acc a => .app acc a) fn

def HolTerm.mkForalls (vars : List (String × HolTy)) (body : HolTerm) : HolTerm :=
  vars.foldr (fun (n, t) acc => .forall n t acc) body

def HolTerm.mkImps (hyps : List HolTerm) (concl : HolTerm) : HolTerm :=
  hyps.foldr (fun h acc => .imp h acc) concl

def HolTerm.render : HolTerm -> String :=
  let rec go (fuel : Nat) (t : HolTerm) : String :=
    match fuel with
    | 0 => "..."
    | fuel' + 1 =>
      match t with
      | .var n _ => n
      | .const n _ => n
      | .boolLit true => "True"
      | .boolLit false => "False"
      | .charLit c => s!"'{c}'"
      | .intLit n => toString n
      | .strLit s => s!"\"{s}\""
      | .floatLit raw _ => raw
      | .app f a => s!"({go fuel' f} {go fuel' a})"
      | .lam v vt b => s!"(\\{v} : {vt.render}. {go fuel' b})"
      | .eq l r => s!"({go fuel' l} = {go fuel' r})"
      | .not p => s!"~({go fuel' p})"
      | .and l r => s!"({go fuel' l} /\\ {go fuel' r})"
      | .or l r => s!"({go fuel' l} \\/ {go fuel' r})"
      | .imp l r => s!"({go fuel' l} -> {go fuel' r})"
      | .ite c t f => s!"(if {go fuel' c} then {go fuel' t} else {go fuel' f})"
      | .forall v vt b => s!"(forall ({v} : {vt.render}). {go fuel' b})"
      | .exists v vt b => s!"(exists ({v} : {vt.render}). {go fuel' b})"
      | .add l r => s!"({go fuel' l} + {go fuel' r})"
      | .sub l r => s!"({go fuel' l} - {go fuel' r})"
      | .mul l r => s!"({go fuel' l} * {go fuel' r})"
      | .ediv l r => s!"({go fuel' l} / {go fuel' r})"
      | .emod l r => s!"({go fuel' l} % {go fuel' r})"
      | .neg a => s!"(-{go fuel' a})"
      | .lt l r => s!"({go fuel' l} < {go fuel' r})"
      | .le l r => s!"({go fuel' l} <= {go fuel' r})"
      | .ctorApp _ cname [] _ => cname
      | .ctorApp _ cname args _ => s!"({cname} {String.intercalate " " (args.map (go fuel'))})"
      | .matchCtor s _ arms _ =>
        let armStrs := arms.map fun (cn, ps, b) =>
          let pStr := if ps.isEmpty then "" else " " ++ String.intercalate " " (ps.map Prod.fst)
          s!"{cn}{pStr} => {go fuel' b}"
        s!"(match {go fuel' s} with {String.intercalate " | " armStrs})"
  go 128

/-! ### Injective Length-Prefixed Canonical Keys (`holTyKeyChecked`, `holTermKeyChecked`) -/

private def encStr (s : String) : String :=
  s!"{s.length}:{s}"

/-- Fail-closed injective canonical string key for `HolTy`. -/
def holTyKeyChecked (fuel : Nat) (t : HolTy) : Except String String :=
  match fuel with
  | 0 => .error "HOL kernel: type key depth exceeded"
  | fuel' + 1 =>
    match t with
    | .bool => .ok "B"
    | .int => .ok "I"
    | .byte => .ok "Y"
    | .float => .ok "F"
    | .char => .ok "C"
    | .string => .ok "S"
    | .unit => .ok "U"
    | .array e => do .ok s!"A({<- holTyKeyChecked fuel' e})"
    | .arena e => do .ok s!"R({<- holTyKeyChecked fuel' e})"
    | .tuple es => do
      let ks <- es.mapM (holTyKeyChecked fuel')
      .ok s!"T{es.length}({String.intercalate "," ks})"
    | .adt n args => do
      let ks <- args.mapM (holTyKeyChecked fuel')
      .ok s!"D({encStr n},{args.length},{String.intercalate "," ks})"
    | .arrow d c => do
      let dk <- holTyKeyChecked fuel' d
      let ck <- holTyKeyChecked fuel' c
      .ok s!"W({dk},{ck})"
    | .tvar n => .ok s!"V({encStr n})"

/-- Fail-closed injective canonical string key for `HolTerm` (used by `HolLin` so distinct
    syntactic classes — `.var` vs `.const` vs `.ctorApp`, different types, or deep terms —
    can NEVER collide). -/
def holTermKeyChecked (fuel : Nat) (t : HolTerm) : Except String String :=
  match fuel with
  | 0 => .error "HOL kernel: term key depth exceeded"
  | fuel' + 1 =>
    match t with
    | .var n ty => do .ok s!"v({encStr n},{<- holTyKeyChecked 128 ty})"
    | .const n ty => do .ok s!"c({encStr n},{<- holTyKeyChecked 128 ty})"
    | .boolLit true => .ok "b(1)"
    | .boolLit false => .ok "b(0)"
    | .charLit c => .ok s!"h({c.toNat})"
    | .intLit n => .ok s!"i({n})"
    | .strLit s => .ok s!"s({encStr s})"
    | .floatLit _ fv =>
      if fv.isNaN || fv.isInf then .error "HOL kernel: non-finite float literal in key"
      else
        -- Normalize `-0.0` and `+0.0` to the same canonical key (IEEE equality `-0.0 == 0.0`).
        let normBits := if fv == 0.0 then (0.0 : Float).toBits else fv.toBits
        .ok s!"f({normBits})"
    | .app f a => do .ok s!"a({<- holTermKeyChecked fuel' f},{<- holTermKeyChecked fuel' a})"
    | .lam v vt b => do
      .ok s!"l({encStr v},{<- holTyKeyChecked 128 vt},{<- holTermKeyChecked fuel' b})"
    | .eq l r => do .ok s!"=({<- holTermKeyChecked fuel' l},{<- holTermKeyChecked fuel' r})"
    | .not p => do .ok s!"~({<- holTermKeyChecked fuel' p})"
    | .and l r => do .ok s!"&({<- holTermKeyChecked fuel' l},{<- holTermKeyChecked fuel' r})"
    | .or l r => do .ok s!"|({<- holTermKeyChecked fuel' l},{<- holTermKeyChecked fuel' r})"
    | .imp l r => do .ok s!">({<- holTermKeyChecked fuel' l},{<- holTermKeyChecked fuel' r})"
    | .ite c x y => do
      .ok s!"?({<- holTermKeyChecked fuel' c},{<- holTermKeyChecked fuel' x},{<- holTermKeyChecked fuel' y})"
    | .forall v vt b => do
      .ok s!"Q({encStr v},{<- holTyKeyChecked 128 vt},{<- holTermKeyChecked fuel' b})"
    | .exists v vt b => do
      .ok s!"E({encStr v},{<- holTyKeyChecked 128 vt},{<- holTermKeyChecked fuel' b})"
    | .add l r => do .ok s!"+({<- holTermKeyChecked fuel' l},{<- holTermKeyChecked fuel' r})"
    | .sub l r => do .ok s!"-({<- holTermKeyChecked fuel' l},{<- holTermKeyChecked fuel' r})"
    | .mul l r => do .ok s!"*({<- holTermKeyChecked fuel' l},{<- holTermKeyChecked fuel' r})"
    | .ediv l r => do .ok s!"/({<- holTermKeyChecked fuel' l},{<- holTermKeyChecked fuel' r})"
    | .emod l r => do .ok s!"%({<- holTermKeyChecked fuel' l},{<- holTermKeyChecked fuel' r})"
    | .neg a => do .ok s!"n({<- holTermKeyChecked fuel' a})"
    | .lt l r => do .ok s!"<({<- holTermKeyChecked fuel' l},{<- holTermKeyChecked fuel' r})"
    | .le l r => do .ok s!"L({<- holTermKeyChecked fuel' l},{<- holTermKeyChecked fuel' r})"
    | .ctorApp adt cn args ty => do
      let aks <- args.mapM (holTermKeyChecked fuel')
      let tyk <- holTyKeyChecked 128 ty
      .ok s!"K({encStr adt},{encStr cn},{tyk},{args.length},{String.intercalate "," aks})"
    | .matchCtor s adt arms rty => do
      let sk <- holTermKeyChecked fuel' s
      let rtk <- holTyKeyChecked 128 rty
      let armKs <- arms.mapM fun (cn, ps, b) => do
        let pks <- ps.mapM fun (pn, pt) => do
          .ok s!"({encStr pn}:{<- holTyKeyChecked 128 pt})"
        let bk <- holTermKeyChecked fuel' b
        .ok s!"({encStr cn},{ps.length},{String.intercalate "," pks},{bk})"
      .ok s!"M({sk},{encStr adt},{rtk},{arms.length},{String.intercalate "," armKs})"

/-! HOL Theory definitions (registered ADTs & pure functional function definitions). -/

structure HolCtorDef where
  name : String
  fieldTys : List HolTy
  deriving Repr, BEq

structure HolAdtDef where
  name : String
  typeParams : List String
  ctors : List HolCtorDef
  deriving Repr, BEq

structure HolFnDef where
  name : String
  params : List (String × HolTy)
  retTy : HolTy
  body : HolTerm
  /-- Optional domain guard for `requires`-guarded recursive (`decreases`) functions:
      `Thm.defUnfold` attaches `precond?[params := args]` as a hypothesis so recursive equations
      can NEVER be unfolded outside their proven terminating domain. -/
  precond? : Option HolTerm := none
  deriving Repr

structure HolTheory where
  adts : List HolAdtDef
  defs : List HolFnDef
  deriving Repr

def HolTheory.empty : HolTheory := { adts := [], defs := [] }

def HolTheory.findAdt (thy : HolTheory) (name : String) : Option HolAdtDef :=
  thy.adts.find? (fun a => a.name == name)

def HolTheory.findDef (thy : HolTheory) (name : String) : Option HolFnDef :=
  thy.defs.find? (fun d => d.name == name)

/-- Fail-closed `HolTy` type-parameter substitution: returns `.error` on fuel exhaustion (`C3-S1-7`). -/
def substHolTyChecked (fuel : Nat) (env : List (String × HolTy)) (t : HolTy) : Except String HolTy :=
  match fuel with
  | 0 => .error "HOL kernel: type substitution depth exceeded"
  | fuel' + 1 =>
    match t with
    | .tvar n => match env.find? (fun (k, _) => k == n) with | some (_, ty) => .ok ty | none => .ok (.tvar n)
    | .array e => do .ok (.array (<- substHolTyChecked fuel' env e))
    | .arena e => do .ok (.arena (<- substHolTyChecked fuel' env e))
    | .tuple es => do .ok (.tuple (<- es.mapM (substHolTyChecked fuel' env)))
    | .adt n args => do .ok (.adt n (<- args.mapM (substHolTyChecked fuel' env)))
    | .arrow a b => do .ok (.arrow (<- substHolTyChecked fuel' env a) (<- substHolTyChecked fuel' env b))
    | other => .ok other

/-- Decide whether `ty` is provably inhabited given known parametrically-inhabited ADT names `inhab`
    (`C3-S1-1`: prevents `adtInduction` + `forallElim` from deriving `[] ⊢ False` on uninhabited ADTs
    such as `data Loop = Mk Loop` or mutual base-less cycles!). -/
def holTyInhabitedUnder (fuel : Nat) (thy : HolTheory) (inhab : List String) (ty : HolTy) : Bool :=
  match fuel with
  | 0 => false
  | fuel' + 1 =>
    match ty with
    | .int | .byte | .float | .bool | .char | .string | .unit | .tvar _ => true
    | .array _ | .arena _ => true
    | .tuple es => es.all (holTyInhabitedUnder fuel' thy inhab)
    | .arrow _ b => holTyInhabitedUnder fuel' thy inhab b
    | .adt name args =>
      inhab.contains name &&
      ((match thy.findAdt name with
        | some ad => ad.ctors.any (fun c => c.fieldTys.isEmpty)
        | none => false) ||
       args.all (holTyInhabitedUnder fuel' thy inhab))

private def hasDupNames (xs : List String) : Bool :=
  let rec go (seen : List String) : List String -> Bool
    | [] => false
    | x :: rest => if seen.contains x then true else go (x :: seen) rest
  go [] xs

/-- Least fixed point of ADT names in `thy` that have at least one well-founded base inhabitant.
    Fails closed (`[]`) if `thy.adts` contains duplicate ADT names (`REG-S1A-1`), so a duplicate
    later entry can never falsely mark a shadowed base-less first entry as inhabited. -/
def inhabitedAdtNames (thy : HolTheory) : List String :=
  if hasDupNames (thy.adts.map (·.name)) then []
  else
    let rec go (steps : Nat) (inhab : List String) : List String :=
      match steps with
      | 0 => inhab
      | s' + 1 =>
        let newly := thy.adts.filterMap fun a =>
          if !inhab.contains a.name &&
             a.ctors.any (fun c => c.fieldTys.all (holTyInhabitedUnder 64 thy inhab)) then
            some a.name
          else none
        if newly.isEmpty then inhab
        else go s' (newly ++ inhab)
    go (thy.adts.length + 1) []

/-- True iff concrete ADT instantiation `adtName adtArgs` is provably inhabited in `thy`. -/
def adtIsInhabited (thy : HolTheory) (adtName : String) (adtArgs : List HolTy) : Bool :=
  let inhab := inhabitedAdtNames thy
  holTyInhabitedUnder 64 thy inhab (.adt adtName adtArgs)

def holDedupStrings (xs : List String) : List String :=
  xs.foldl (fun acc x => if acc.contains x then acc else x :: acc) []

/-- Fail-closed ADT reference collector: returns `none` on fuel exhaustion (never `[]`). -/
def holTyCollectAdts (fuel : Nat) (t : HolTy) : Option (List String) :=
  match fuel with
  | 0 => none
  | fuel' + 1 =>
    match t with
    | .adt n args =>
      args.foldlM (fun acc a => do
        let ds <- holTyCollectAdts fuel' a
        some (acc ++ ds)) [n]
    | .array e | .arena e => holTyCollectAdts fuel' e
    | .tuple es =>
      es.foldlM (fun acc e => do
        let ds <- holTyCollectAdts fuel' e
        some (acc ++ ds)) []
    | .arrow d c => do
      let dd <- holTyCollectAdts fuel' d
      let dc <- holTyCollectAdts fuel' c
      some (dd ++ dc)
    | _ => some []

def holTyMentionsParam (fuel : Nat) (pName : String) (t : HolTy) : Bool :=
  match fuel with
  | 0 => true -- conservative fail-closed
  | fuel' + 1 =>
    match t with
    | .tvar v => v == pName
    | .adt _ args => args.any (holTyMentionsParam fuel' pName)
    | .array e | .arena e => holTyMentionsParam fuel' pName e
    | .tuple es => es.any (holTyMentionsParam fuel' pName)
    | .arrow d c => holTyMentionsParam fuel' pName d || holTyMentionsParam fuel' pName c
    | _ => false

/-- Check strict positivity of `pName` inside `t`, threading a sound positive-memoized cache
    `memo` and a `depCycle` bit (`true` iff any sub-check relied on a `visited` cycle assumption,
    so tentative cycle results are NEVER inserted into `memo`). -/
def holAdtParamCheckTy (cf : Nat) (pName : String)
    (recCheck : List (String × Nat) -> String -> Nat -> Bool × Bool × List (String × Nat))
    (memo : List (String × Nat)) (t : HolTy) : Bool × Bool × List (String × Nat) :=
  match cf with
  | 0 => (false, false, memo)
  | cf' + 1 =>
    match t with
    | .arrow d c =>
      if holTyMentionsParam 64 pName d then (false, false, memo)
      else holAdtParamCheckTy cf' pName recCheck memo c
    | .array e | .arena e => holAdtParamCheckTy cf' pName recCheck memo e
    | .tuple es =>
      es.foldl (fun (ok, dep, m) e =>
        if !ok then (false, dep, m)
        else
          let (ok1, dep1, m1) := holAdtParamCheckTy cf' pName recCheck m e
          (ok1, dep || dep1, m1)) (true, false, memo)
    | .adt cn args =>
      ((List.range args.length).zip args).foldl (fun (ok, dep, m) (i, arg) =>
        if !ok then (false, dep, m)
        else
          let (ok1, dep1, m1) := holAdtParamCheckTy cf' pName recCheck m arg
          if !ok1 then (false, dep || dep1, m1)
          else if !holTyMentionsParam 64 pName arg then (true, dep || dep1, m1)
          else
            let (ok2, dep2, m2) := recCheck m1 cn i
            (ok2, dep || dep1 || dep2, m2)) (true, false, memo)
    | _ => (true, false, memo)

def holAdtParamStrictlyPosMemo (fuel : Nat) (thy : HolTheory) (adtName : String)
    (adtDef : HolAdtDef) (visited : List (String × Nat)) (memo : List (String × Nat))
    (n : String) (idx : Nat) : Bool × Bool × List (String × Nat) :=
  match fuel with
  | 0 => (false, false, memo) -- conservative fail-closed
  | fuel' + 1 =>
    if memo.contains (n, idx) then (true, false, memo)
    else if visited.contains (n, idx) then (true, true, memo)
    else
      let vis' := (n, idx) :: visited
      let def? := if n == adtName then some adtDef else thy.findAdt n
      match def? with
      | none => (false, false, memo)
      | some ad =>
        match ad.typeParams[idx]? with
        | none => (false, false, memo)
        | some pName =>
          let (ok, dep, mFin) :=
            ad.ctors.foldl (fun (ok0, dep0, m0) c =>
              if !ok0 then (false, dep0, m0)
              else
                c.fieldTys.foldl (fun (ok1, dep1, m1) fty =>
                  if !ok1 then (false, dep1, m1)
                  else
                    let (ok2, dep2, m2) :=
                      holAdtParamCheckTy 64 pName
                        (holAdtParamStrictlyPosMemo fuel' thy adtName adtDef vis') m1 fty
                    (ok2, dep1 || dep2, m2)) (true, dep0, m0)) (true, false, memo)
          if ok then
            if !dep || visited.isEmpty then
              (true, false, if mFin.contains (n, idx) then mFin else (n, idx) :: mFin)
            else
              (true, true, mFin)
          else
            (false, false, mFin)

def holAdtParamStrictlyPos (fuel : Nat) (thy : HolTheory) (adtName : String)
    (adtDef : HolAdtDef) (visited : List (String × Nat)) (n : String) (idx : Nat) : Bool :=
  (holAdtParamStrictlyPosMemo fuel thy adtName adtDef visited [] n idx).1

def holAdtDeps (thy : HolTheory) (adtName : String) (adtDef : HolAdtDef) (n : String) :
    Option (List String) :=
  let def? := if n == adtName then some adtDef else thy.findAdt n
  match def? with
  | some ad => do
    let raw <- ad.ctors.foldlM (fun acc c =>
      c.fieldTys.foldlM (fun a f => do
        let ds <- holTyCollectAdts 64 f
        some (a ++ ds)) acc) []
    some (holDedupStrings raw)
  | none => some []

def holAdtReachesDfs (fuel : Nat) (thy : HolTheory) (adtName : String) (adtDef : HolAdtDef)
    (target : String) (visited : List String) (work : List String) : Bool :=
  match fuel with
  | 0 => true -- conservative fail-closed
  | fuel' + 1 =>
    match work with
    | [] => false
    | cur :: rest =>
      if cur == target then true
      else if visited.contains cur then holAdtReachesDfs fuel' thy adtName adtDef target visited rest
      else
        match holAdtDeps thy adtName adtDef cur with
        | none => true -- conservative fail-closed on deep type nesting
        | some deps =>
          let vis' := cur :: visited
          let freshDeps := deps.filter (fun d => !vis'.contains d && !rest.contains d)
          holAdtReachesDfs fuel' thy adtName adtDef target vis' (freshDeps ++ rest)

def holAdtReaches (thy : HolTheory) (adtName : String) (adtDef : HolAdtDef)
    (src target : String) : Bool :=
  holAdtReachesDfs 256 thy adtName adtDef target [] [src]

def holMentionsScc (fuel : Nat) (thy : HolTheory) (adtName : String) (adtDef : HolAdtDef)
    (t : HolTy) : Bool :=
  match fuel with
  | 0 => true -- conservative fail-closed
  | fuel' + 1 =>
    match t with
    | .adt n args =>
      holAdtReaches thy adtName adtDef n adtName ||
        args.any (holMentionsScc fuel' thy adtName adtDef)
    | .array e | .arena e => holMentionsScc fuel' thy adtName adtDef e
    | .tuple es => es.any (holMentionsScc fuel' thy adtName adtDef)
    | .arrow d c =>
      holMentionsScc fuel' thy adtName adtDef d || holMentionsScc fuel' thy adtName adtDef c
    | _ => false

def holCheckPosMemo (fuel : Nat) (thy : HolTheory) (adtName : String) (adtDef : HolAdtDef)
    (memo : List (String × Nat)) (t : HolTy) : Bool × List (String × Nat) :=
  match fuel with
  | 0 => (false, memo) -- conservative fail-closed
  | fuel' + 1 =>
    match t with
    | .arrow dom cod =>
      if holMentionsScc 64 thy adtName adtDef dom then (false, memo)
      else holCheckPosMemo fuel' thy adtName adtDef memo cod
    | .array e | .arena e => holCheckPosMemo fuel' thy adtName adtDef memo e
    | .tuple es =>
      es.foldl (fun (ok, m) e =>
        if !ok then (false, m)
        else holCheckPosMemo fuel' thy adtName adtDef m e) (true, memo)
    | .adt cn args =>
      ((List.range args.length).zip args).foldl (fun (ok, m) (i, arg) =>
        if !ok then (false, m)
        else
          let (ok1, m1) := holCheckPosMemo fuel' thy adtName adtDef m arg
          if !ok1 then (false, m1)
          else if !holMentionsScc 64 thy adtName adtDef arg then (true, m1)
          else
            let (ok2, _, m2) := holAdtParamStrictlyPosMemo 64 thy adtName adtDef [] m1 cn i
            (ok2, m2)) (true, memo)
    | _ => (true, memo)

def holCheckPos (fuel : Nat) (thy : HolTheory) (adtName : String) (adtDef : HolAdtDef)
    (t : HolTy) : Bool :=
  (holCheckPosMemo fuel thy adtName adtDef [] t).1

/-- Check strict positivity of an ADT definition in `thy` across direct self-reference,
    indirect parameterized ADT reference (`Neg a = Mk (a -> Int)`, `Bad = MkBad (Neg Bad)`),
    and mutually recursive ADT cycles (`A = MkA (B -> Bool)`, `B = MkB A`). -/
def adtIsStrictlyPositive (thy : HolTheory) (adtName : String) (adtDef : HolAdtDef) : Bool :=
  let sccPeers := thy.adts.filter (fun ad =>
    ad.name != adtName &&
    holAdtReaches thy adtName adtDef ad.name adtName &&
    holAdtReaches thy adtName adtDef adtName ad.name)
  ((adtDef :: sccPeers).foldl (fun (ok, m) ad =>
    if !ok then (false, m)
    else
      ad.ctors.foldl (fun (ok1, m1) cdef =>
        if !ok1 then (false, m1)
        else
          cdef.fieldTys.foldl (fun (ok2, m2) fty =>
            if !ok2 then (false, m2)
            else holCheckPosMemo 64 thy adtName adtDef m2 fty) (true, m1)) (true, m)) (true, [])).1

/-! ### Fail-Closed Scoped Free Variables & Theory-Aware Typechecking -/

private def mergeFreeVarTypes (a b : List (String × HolTy)) : Except String (List (String × HolTy)) :=
  b.foldlM (fun acc (n, ty) =>
    match acc.find? (fun (k, _) => k == n) with
    | none => .ok (acc ++ [(n, ty)])
    | some (_, ty0) =>
      if ty0 == ty then .ok acc
      else .error s!"HOL kernel: variable `{n}` used with conflicting types `{ty0.render}` and `{ty.render}`") a

/-- Fail-closed scoped free-variable type collector:
    - Returns `.error` on fuel exhaustion (zero silent `[]` fallback).
    - Enforces consistent variable typing across every free occurrence and every binder.
    - Rejects duplicate pattern binder names inside `.matchCtor`. -/
def freeVarTypesChecked (fuel : Nat) (t : HolTerm) : Except String (List (String × HolTy)) :=
  match fuel with
  | 0 => .error "HOL kernel: free-variable analysis depth exceeded"
  | fuel' + 1 =>
    match t with
    | .var n ty => .ok [(n, ty)]
    | .const _ _ | .boolLit _ | .charLit _ | .intLit _ | .strLit _ | .floatLit _ _ => .ok []
    | .app f a | .eq f a | .and f a | .or f a | .imp f a
    | .add f a | .sub f a | .mul f a | .ediv f a | .emod f a | .lt f a | .le f a => do
      let ff <- freeVarTypesChecked fuel' f
      let af <- freeVarTypesChecked fuel' a
      mergeFreeVarTypes ff af
    | .not a | .neg a => freeVarTypesChecked fuel' a
    | .ite c t1 t2 => do
      let cf <- freeVarTypesChecked fuel' c
      let t1f <- freeVarTypesChecked fuel' t1
      let t2f <- freeVarTypesChecked fuel' t2
      let m1 <- mergeFreeVarTypes cf t1f
      mergeFreeVarTypes m1 t2f
    | .lam v vty b | .forall v vty b | .exists v vty b => do
      let bf <- freeVarTypesChecked fuel' b
      match bf.find? (fun (k, _) => k == v) with
      | some (_, ty') =>
        if ty' != vty then
          .error s!"HOL kernel: bound variable `{v} : {vty.render}` used at conflicting type `{ty'.render}`"
        else .ok (bf.filter (fun (k, _) => k != v))
      | none => .ok bf
    | .ctorApp _ _ args _ =>
      args.foldlM (fun acc a => do
        let af <- freeVarTypesChecked fuel' a
        mergeFreeVarTypes acc af) []
    | .matchCtor s _ arms _ => do
      let sf <- freeVarTypesChecked fuel' s
      arms.foldlM (fun acc (cn, ps, b) => do
        let pNames := ps.map Prod.fst
        if hasDupNames pNames then
          .error s!"HOL kernel: duplicate pattern binder in match arm `{cn}`"
        else do
          let bf <- freeVarTypesChecked fuel' b
          let okBinders <- ps.foldlM (fun _ (pn, pty) =>
            match bf.find? (fun (k, _) => k == pn) with
            | some (_, ty') =>
              if ty' != pty then
                .error s!"HOL kernel: match binder `{pn} : {pty.render}` used at conflicting type `{ty'.render}`"
              else .ok ()
            | none => .ok ()) ()
          let _ := okBinders
          let stripped := bf.filter (fun (k, _) => !pNames.contains k)
          mergeFreeVarTypes acc stripped) sf

/-- Fail-closed free variable name collector (delegates to `freeVarTypesChecked`). -/
def freeVarNamesChecked (fuel : Nat) (t : HolTerm) : Except String (List String) := do
  let fvs <- freeVarTypesChecked fuel t
  .ok (fvs.map Prod.fst)

/-- Check that a list of terms share mutually consistent free-variable types. -/
def checkConsistentVarTypes (fuel : Nat) (terms : List HolTerm) :
    Except String (List (String × HolTy)) :=
  terms.foldlM (fun acc t => do
    let fvs <- freeVarTypesChecked fuel t
    mergeFreeVarTypes acc fvs) []

/-- Fail-closed, optionally theory-aware simple typechecker for `HolTerm`.
    Rejects non-finite `.floatLit` (`NaN`/`Inf`), validates `_Tuple`/`_Array` structural constructors,
    and when `thy? = some thy`, validates ADT existence, type-arg arity, constructor signatures,
    match exhaustiveness, and arm binder types. -/
def holTermTyInChecked (fuel : Nat) (thy? : Option HolTheory) (t : HolTerm) :
    Except String HolTy :=
  match fuel with
  | 0 => .error "HOL kernel: typecheck depth exceeded"
  | fuel' + 1 =>
    match t with
    | .var _ ty | .const _ ty => .ok ty
    | .boolLit _ => .ok .bool
    | .charLit _ => .ok .char
    | .intLit _ => .ok .int
    | .strLit _ => .ok .string
    | .floatLit raw fv =>
      if fv.isNaN || fv.isInf then .error s!"HOL kernel: non-finite float literal `{raw}`"
      else .ok .float
    | .app f a => do
      let tf <- holTermTyInChecked fuel' thy? f
      let ta <- holTermTyInChecked fuel' thy? a
      match tf with
      | .arrow dom cod =>
        if dom == ta then .ok cod
        else .error s!"HOL kernel: application type mismatch (`{dom.render}` vs `{ta.render}`)"
      | _ => .error s!"HOL kernel: cannot apply non-function of type `{tf.render}`"
    | .lam _ pty body => do
      let rty <- holTermTyInChecked fuel' thy? body
      .ok (.arrow pty rty)
    | .eq l r => do
      let tl <- holTermTyInChecked fuel' thy? l
      let tr <- holTermTyInChecked fuel' thy? r
      if tl == tr then .ok .bool
      else .error s!"HOL kernel: equality type mismatch (`{tl.render}` vs `{tr.render}`)"
    | .not p => do
      let tp <- holTermTyInChecked fuel' thy? p
      if tp == .bool then .ok .bool else .error "HOL kernel: `not` expects Bool"
    | .and l r | .or l r | .imp l r => do
      let tl <- holTermTyInChecked fuel' thy? l
      let tr <- holTermTyInChecked fuel' thy? r
      if tl == .bool && tr == .bool then .ok .bool
      else .error "HOL kernel: boolean connective expects Bool operands"
    | .ite c t1 t2 => do
      let tc <- holTermTyInChecked fuel' thy? c
      let ty1 <- holTermTyInChecked fuel' thy? t1
      let ty2 <- holTermTyInChecked fuel' thy? t2
      if tc != .bool then .error "HOL kernel: `if` condition must be Bool"
      else if ty1 != ty2 then .error "HOL kernel: `if` branches have mismatched types"
      else .ok ty1
    | .forall _ _ b | .exists _ _ b => do
      let tb <- holTermTyInChecked fuel' thy? b
      if tb == .bool then .ok .bool else .error "HOL kernel: quantifier body must be Bool"
    | .add l r | .sub l r | .mul l r | .ediv l r | .emod l r => do
      let tl <- holTermTyInChecked fuel' thy? l
      let tr <- holTermTyInChecked fuel' thy? r
      if tl == .int && tr == .int then .ok .int
      else .error "HOL kernel: integer arithmetic expects Int operands"
    | .neg a => do
      let ta <- holTermTyInChecked fuel' thy? a
      if ta == .int then .ok .int else .error "HOL kernel: unary `-` expects Int"
    | .lt l r | .le l r => do
      let tl <- holTermTyInChecked fuel' thy? l
      let tr <- holTermTyInChecked fuel' thy? r
      if tl == .int && tr == .int then .ok .bool
      else .error "HOL kernel: integer comparison expects Int operands"
    | .ctorApp adtName cname args ty => do
      let argTys <- args.mapM (holTermTyInChecked fuel' thy?)
      if adtName == "_Tuple" && cname == "_Tuple" then
        if ty == .tuple argTys then .ok ty
        else .error "HOL kernel: `_Tuple` constructor type mismatch"
      else if adtName == "_Array" && cname == "_Array" then
        match ty with
        | .array elemTy =>
          if argTys.all (· == elemTy) then .ok ty
          else .error "HOL kernel: `_Array` element type mismatch"
        | _ => .error "HOL kernel: `_Array` constructor must have Array type"
      else
        match thy? with
        | none => .ok ty
        | some thy =>
          match thy.findAdt adtName with
          | none => .error s!"HOL kernel: unknown ADT `{adtName}` in constructor `{cname}`"
          | some adtDef =>
            match ty with
            | .adt tn targs =>
              if tn != adtName || targs.length != adtDef.typeParams.length then
                .error s!"HOL kernel: ADT `{adtName}` type mismatch on `{cname}`"
              else
                match adtDef.ctors.find? (fun c => c.name == cname) with
                | none => .error s!"HOL kernel: unknown constructor `{cname}` on ADT `{adtName}`"
                | some cdef => do
                  let tyEnv := adtDef.typeParams.zip targs
                  let instFields <- cdef.fieldTys.mapM (substHolTyChecked 64 tyEnv)
                  if argTys.length != instFields.length ||
                     !(argTys.zip instFields).all (fun (a, b) => a == b) then
                    .error s!"HOL kernel: constructor `{cname}` argument types do not match ADT `{adtName}`"
                  else .ok ty
            | _ => .error s!"HOL kernel: constructor `{cname}` result type must be `{adtName}`"
    | .matchCtor scrut adtName arms resTy => do
      let scrutTy <- holTermTyInChecked fuel' thy? scrut
      if arms.isEmpty then
        .error "HOL kernel: empty `matchCtor` expression"
      else if hasDupNames (arms.map (fun (cn, _, _) => cn)) then
        .error s!"HOL kernel: duplicate constructor arm in `matchCtor` on `{adtName}`"
      else do
        for (cn, ps, b) in arms do
          if hasDupNames (ps.map Prod.fst) then
            throw s!"HOL kernel: duplicate binder in `matchCtor` arm `{cn}`"
          let bt <- holTermTyInChecked fuel' thy? b
          if bt != resTy then
            throw s!"HOL kernel: `matchCtor` arm `{cn}` type `{bt.render}` ≠ `{resTy.render}`"
        if adtName == "_Tuple" then
          match scrutTy, arms with
          | .tuple es, [("_Tuple", ps, _)] =>
            if ps.length == es.length && (ps.zip es).all (fun ((_, pt), et) => pt == et) then
              .ok resTy
            else .error "HOL kernel: `_Tuple` match binder types do not match scrutinee"
          | _, _ => .error "HOL kernel: malformed `_Tuple` match expression"
        else
          match thy? with
          | none => .ok resTy
          | some thy =>
            match thy.findAdt adtName with
            | none => .error s!"HOL kernel: unknown ADT `{adtName}` in `matchCtor`"
            | some adtDef =>
              match scrutTy with
              | .adt tn targs =>
                if tn != adtName || targs.length != adtDef.typeParams.length then
                  .error s!"HOL kernel: `matchCtor` scrutinee type does not match ADT `{adtName}`"
                else if hasDupNames (adtDef.ctors.map (·.name)) then
                  .error s!"HOL kernel: ADT `{adtName}` contains duplicate constructor names"
                else if arms.length != adtDef.ctors.length then
                  .error s!"HOL kernel: `matchCtor` on `{adtName}` has {arms.length} arm(s), expected {adtDef.ctors.length}"
                else do
                  let tyEnv := adtDef.typeParams.zip targs
                  for cdef in adtDef.ctors do
                    match arms.find? (fun (cn, _, _) => cn == cdef.name) with
                    | none => throw s!"HOL kernel: non-exhaustive `matchCtor` on `{adtName}` (missing `{cdef.name}`)"
                    | some (_, ps, _) =>
                      let instFields <- cdef.fieldTys.mapM (substHolTyChecked 64 tyEnv)
                      if ps.length != instFields.length ||
                         !(ps.zip instFields).all (fun ((_, pt), ft) => pt == ft) then
                        throw s!"HOL kernel: `matchCtor` arm `{cdef.name}` binder types mismatch ADT `{adtName}`"
                  .ok resTy
              | _ => .error s!"HOL kernel: `matchCtor` scrutinee must have type `{adtName}`"

/-- Combined simple typecheck + scoped variable-type consistency check (fail-closed!). -/
def holTermWellTyped (thy? : Option HolTheory) (t : HolTerm) : Except String HolTy := do
  let ty <- holTermTyInChecked 1024 thy? t
  let _ <- freeVarTypesChecked 1024 t
  .ok ty

/-- Compatibility Option-returning typechecker (matches `holTermTyInChecked fuel none`). -/
def holTermTy? (fuel : Nat) (t : HolTerm) : Option HolTy :=
  match holTermTyInChecked fuel none t with
  | .ok ty => some ty
  | .error _ => none

/-- Convenience helper kept for read-only callers; kernel rules use `freeVarNamesChecked`. -/
def freeVarNames (fuel : Nat) (t : HolTerm) : List String :=
  match freeVarNamesChecked fuel t with
  | .ok xs => xs
  | .error _ => []

private def freshAvoid (base : String) (avoid : List String) : String :=
  let rec go (fuel : Nat) (idx : Nat) : String :=
    match fuel with
    | 0 => s!"{base}_{idx}"
    | fuel' + 1 =>
      let cand := if idx == 0 then base else s!"{base}_{idx}"
      if avoid.contains cand then go fuel' (idx + 1) else cand
  go (avoid.length + 4) 0

/-- Fail-closed capture-avoiding substitution `t[target := repl]`:
    returns `.error` on fuel exhaustion (NEVER silently returns `t`!). -/
def substTermChecked (fuel : Nat) (target : String) (repl : HolTerm) (t : HolTerm) :
    Except String HolTerm :=
  match fuel with
  | 0 => .error "HOL kernel: substitution depth exceeded"
  | fuel' + 1 => do
    let replFvs <- freeVarNamesChecked 1024 repl
    match t with
    | .var n ty => .ok (if n == target then repl else .var n ty)
    | .const _ _ | .boolLit _ | .charLit _ | .intLit _ | .strLit _ | .floatLit _ _ => .ok t
    | .app f a => do .ok (.app (<- substTermChecked fuel' target repl f) (<- substTermChecked fuel' target repl a))
    | .eq l r => do .ok (.eq (<- substTermChecked fuel' target repl l) (<- substTermChecked fuel' target repl r))
    | .not p => do .ok (.not (<- substTermChecked fuel' target repl p))
    | .and l r => do .ok (.and (<- substTermChecked fuel' target repl l) (<- substTermChecked fuel' target repl r))
    | .or l r => do .ok (.or (<- substTermChecked fuel' target repl l) (<- substTermChecked fuel' target repl r))
    | .imp l r => do .ok (.imp (<- substTermChecked fuel' target repl l) (<- substTermChecked fuel' target repl r))
    | .ite c t1 t2 => do
      .ok (.ite (<- substTermChecked fuel' target repl c)
                (<- substTermChecked fuel' target repl t1)
                (<- substTermChecked fuel' target repl t2))
    | .add l r => do .ok (.add (<- substTermChecked fuel' target repl l) (<- substTermChecked fuel' target repl r))
    | .sub l r => do .ok (.sub (<- substTermChecked fuel' target repl l) (<- substTermChecked fuel' target repl r))
    | .mul l r => do .ok (.mul (<- substTermChecked fuel' target repl l) (<- substTermChecked fuel' target repl r))
    | .ediv l r => do .ok (.ediv (<- substTermChecked fuel' target repl l) (<- substTermChecked fuel' target repl r))
    | .emod l r => do .ok (.emod (<- substTermChecked fuel' target repl l) (<- substTermChecked fuel' target repl r))
    | .neg a => do .ok (.neg (<- substTermChecked fuel' target repl a))
    | .lt l r => do .ok (.lt (<- substTermChecked fuel' target repl l) (<- substTermChecked fuel' target repl r))
    | .le l r => do .ok (.le (<- substTermChecked fuel' target repl l) (<- substTermChecked fuel' target repl r))
    | .ctorApp adt cn args ty => do
      let args' <- args.mapM (substTermChecked fuel' target repl)
      .ok (.ctorApp adt cn args' ty)
    | .lam v vty b =>
      if v == target then .ok (.lam v vty b)
      else if replFvs.contains v then do
        let bfvs <- freeVarNamesChecked 1024 b
        let avoid := target :: replFvs ++ bfvs
        let v' := freshAvoid v avoid
        let bRenamed <- substTermChecked fuel' v (.var v' vty) b
        .ok (.lam v' vty (<- substTermChecked fuel' target repl bRenamed))
      else do .ok (.lam v vty (<- substTermChecked fuel' target repl b))
    | .forall v vty b =>
      if v == target then .ok (.forall v vty b)
      else if replFvs.contains v then do
        let bfvs <- freeVarNamesChecked 1024 b
        let avoid := target :: replFvs ++ bfvs
        let v' := freshAvoid v avoid
        let bRenamed <- substTermChecked fuel' v (.var v' vty) b
        .ok (.forall v' vty (<- substTermChecked fuel' target repl bRenamed))
      else do .ok (.forall v vty (<- substTermChecked fuel' target repl b))
    | .exists v vty b =>
      if v == target then .ok (.exists v vty b)
      else if replFvs.contains v then do
        let bfvs <- freeVarNamesChecked 1024 b
        let avoid := target :: replFvs ++ bfvs
        let v' := freshAvoid v avoid
        let bRenamed <- substTermChecked fuel' v (.var v' vty) b
        .ok (.exists v' vty (<- substTermChecked fuel' target repl bRenamed))
      else do .ok (.exists v vty (<- substTermChecked fuel' target repl b))
    | .matchCtor s adt arms rty => do
      let s' <- substTermChecked fuel' target repl s
      let arms' <- arms.mapM fun (cn, ps, b) => do
        let pNames := ps.map Prod.fst
        if pNames.contains target then .ok (cn, ps, b)
        else do
          let bfvs <- freeVarNamesChecked 1024 b
          let baseAvoid := target :: pNames ++ replFvs ++ bfvs
          let (ps', bRenamed, _) <-
            ps.foldlM
              (fun (acc : List (String × HolTy) × HolTerm × List String) (pn, pty) => do
                let (pAcc, curB, avoid) := acc
                if replFvs.contains pn then
                  let fresh := freshAvoid pn avoid
                  let nextB <- substTermChecked fuel' pn (.var fresh pty) curB
                  .ok (pAcc ++ [(fresh, pty)], nextB, fresh :: avoid)
                else
                  .ok (pAcc ++ [(pn, pty)], curB, avoid))
              ([], b, baseAvoid)
          let bFinal <- substTermChecked fuel' target repl bRenamed
          .ok (cn, ps', bFinal)
      .ok (.matchCtor s' adt arms' rty)

/-- Fail-closed genuine simultaneous capture-avoiding substitution via two-stage fresh staging. -/
def substManyChecked (fuel : Nat) (bindings : List (String × HolTerm)) (t : HolTerm) :
    Except String HolTerm := do
  let dedup := bindings.foldl (fun (acc : List (String × HolTerm)) (v, e) =>
    if acc.any (fun (k, _) => k == v) then acc else acc ++ [(v, e)]) []
  let tfvs <- freeVarNamesChecked 1024 t
  let bindingFvs <- dedup.foldlM (fun acc (_, e) => do
    let efvs <- freeVarNamesChecked 1024 e
    .ok (acc ++ efvs)) []
  let baseAvoid := dedup.map Prod.fst ++ tfvs ++ bindingFvs
  let (staged, _) <-
    dedup.foldlM
      (fun (acc : List (String × String × HolTy × HolTerm) × List String) (v, e) => do
        let (items, avoid) := acc
        let tmp := freshAvoid s!"_sub_{v}" avoid
        let ty <- holTermTyInChecked 1024 none e
        .ok (items ++ [(v, tmp, ty, e)], tmp :: avoid))
      ([], baseAvoid)
  let t1 <- staged.foldlM (fun cur (v, tmp, ty, _) => substTermChecked fuel v (.var tmp ty) cur) t
  staged.foldlM (fun cur (_, tmp, _, e) => substTermChecked fuel tmp e cur) t1

/-- Fail-closed alpha-equivalence between two `HolTerm`s (up to bound-variable renaming).
    Compares `.floatLit` by exact finite IEEE value (`-0.0 == 0.0`, rejects `NaN`/`Inf`). -/
def alphaEqChecked (fuel : Nat) (t1 t2 : HolTerm) : Except String Bool :=
  match fuel with
  | 0 => .error "HOL kernel: alpha-equivalence depth exceeded"
  | fuel' + 1 =>
    match t1, t2 with
    | .var n1 ty1, .var n2 ty2 => .ok (n1 == n2 && ty1 == ty2)
    | .const n1 ty1, .const n2 ty2 => .ok (n1 == n2 && ty1 == ty2)
    | .boolLit b1, .boolLit b2 => .ok (b1 == b2)
    | .charLit c1, .charLit c2 => .ok (c1 == c2)
    | .intLit n1, .intLit n2 => .ok (n1 == n2)
    | .strLit s1, .strLit s2 => .ok (s1 == s2)
    | .floatLit _ v1, .floatLit _ v2 =>
      .ok (!(v1.isNaN || v1.isInf || v2.isNaN || v2.isInf) && v1 == v2)
    | .app f1 a1, .app f2 a2 | .eq f1 a1, .eq f2 a2
    | .and f1 a1, .and f2 a2 | .or f1 a1, .or f2 a2 | .imp f1 a1, .imp f2 a2
    | .add f1 a1, .add f2 a2 | .sub f1 a1, .sub f2 a2 | .mul f1 a1, .mul f2 a2
    | .ediv f1 a1, .ediv f2 a2 | .emod f1 a1, .emod f2 a2
    | .lt f1 a1, .lt f2 a2 | .le f1 a1, .le f2 a2 => do
      let b1 <- alphaEqChecked fuel' f1 f2
      if !b1 then .ok false else alphaEqChecked fuel' a1 a2
    | .not a1, .not a2 | .neg a1, .neg a2 => alphaEqChecked fuel' a1 a2
    | .ite c1 x1 y1, .ite c2 x2 y2 => do
      let bc <- alphaEqChecked fuel' c1 c2
      if !bc then .ok false
      else do
        let bx <- alphaEqChecked fuel' x1 x2
        if !bx then .ok false else alphaEqChecked fuel' y1 y2
    | .lam v1 ty1 b1, .lam v2 ty2 b2
    | .forall v1 ty1 b1, .forall v2 ty2 b2
    | .exists v1 ty1 b1, .exists v2 ty2 b2 =>
      if ty1 != ty2 then .ok false
      else if v1 == v2 then alphaEqChecked fuel' b1 b2
      else do
        let f1 <- freeVarNamesChecked 1024 b1
        let f2 <- freeVarNamesChecked 1024 b2
        let avoid := v1 :: v2 :: f1 ++ f2
        let fresh := freshAvoid "_a" avoid
        let r1 <- substTermChecked 1024 v1 (.var fresh ty1) b1
        let r2 <- substTermChecked 1024 v2 (.var fresh ty2) b2
        alphaEqChecked fuel' r1 r2
    | .ctorApp a1 c1 args1 ty1, .ctorApp a2 c2 args2 ty2 =>
      if a1 != a2 || c1 != c2 || ty1 != ty2 || args1.length != args2.length then .ok false
      else
        (args1.zip args2).foldlM (fun acc (x, y) =>
          if !acc then .ok false else alphaEqChecked fuel' x y) true
    | .matchCtor s1 a1 arms1 ty1, .matchCtor s2 a2 arms2 ty2 =>
      if a1 != a2 || ty1 != ty2 || arms1.length != arms2.length then .ok false
      else do
        let bs <- alphaEqChecked fuel' s1 s2
        if !bs then .ok false
        else
          (arms1.zip arms2).foldlM (fun acc ((c1, ps1, b1), (c2, ps2, b2)) =>
            if !acc then .ok false
            else if c1 != c2 || ps1.length != ps2.length then .ok false
            else if !(ps1.zip ps2).all (fun ((_, ty1'), (_, ty2')) => ty1' == ty2') then .ok false
            else if ps1 == ps2 then alphaEqChecked fuel' b1 b2
            else do
              let f1 <- freeVarNamesChecked 1024 b1
              let f2 <- freeVarNamesChecked 1024 b2
              let baseAvoid := ps1.map Prod.fst ++ ps2.map Prod.fst ++ f1 ++ f2
              let (b1', b2', _) <-
                (ps1.zip ps2).foldlM
                  (fun (st : HolTerm × HolTerm × List String) ((n1, ty1'), (n2, _)) => do
                    let (cur1, cur2, avoid) := st
                    let fresh := freshAvoid "_m" avoid
                    let c1' <- substTermChecked 1024 n1 (.var fresh ty1') cur1
                    let c2' <- substTermChecked 1024 n2 (.var fresh ty1') cur2
                    .ok (c1', c2', fresh :: avoid))
                  (b1, b2, baseAvoid)
              alphaEqChecked fuel' b1' b2') true
    | _, _ => .ok false

/-- Fail-safe Bool wrapper (returns `false` on fuel exhaustion — never falsely equates). -/
def alphaEq (fuel : Nat) (t1 t2 : HolTerm) : Bool :=
  match alphaEqChecked fuel t1 t2 with
  | .ok b => b
  | .error _ => false

/-!
## Opaque LCF Theorem Type (`Thm`)

`Thm.mk` is `private` to `Xylem.Core.HolKernel`: no code outside this file can construct a `Thm`
except by calling the verified primitive inference rules below.
-/

structure Thm where
  private mk ::
  hyps : List HolTerm
  concl : HolTerm
  deriving Repr

private def unionHyps (a b : List HolTerm) : List HolTerm :=
  b.foldl (fun acc h => if acc.any (fun x => alphaEq 1024 x h) then acc else acc ++ [h]) a

private def removeHyp (target : HolTerm) (hs : List HolTerm) : List HolTerm :=
  hs.filter (fun h => !(alphaEq 1024 h target))

/-! ### Primitive LCF Inference Rules -/

def Thm.assume (p : HolTerm) : Except String Thm := do
  let ty <- holTermWellTyped none p
  if ty == .bool then .ok (Thm.mk [p] p)
  else .error s!"Thm.assume: term is not Bool: {p.render}"

def Thm.refl (t : HolTerm) : Except String Thm := do
  let _ <- holTermWellTyped none t
  .ok (Thm.mk [] (.eq t t))

/-- Bijectively qualify module-local constant names (`c` in `localConsts` -> `modName.c`) inside
    a `HolTerm`. Preserves types, variables, builtins, and alpha-equivalence. -/
def renameHolConstsChecked (fuel : Nat) (modName : String) (localConsts : List String)
    (t : HolTerm) : Except String HolTerm :=
  match fuel with
  | 0 => .error "HOL kernel: constant qualification depth exceeded"
  | fuel' + 1 =>
    let go := renameHolConstsChecked fuel' modName localConsts
    match t with
    | .var _ _ | .intLit _ | .boolLit _ | .charLit _ | .strLit _ | .floatLit _ _ => .ok t
    | .const n ty =>
      if localConsts.contains n then .ok (.const s!"{modName}.{n}" ty)
      else .ok t
    | .app f a => do .ok (.app (<- go f) (<- go a))
    | .lam v vt b => do .ok (.lam v vt (<- go b))
    | .eq l r => do .ok (.eq (<- go l) (<- go r))
    | .not p => do .ok (.not (<- go p))
    | .and l r => do .ok (.and (<- go l) (<- go r))
    | .or l r => do .ok (.or (<- go l) (<- go r))
    | .imp l r => do .ok (.imp (<- go l) (<- go r))
    | .ite c x y => do .ok (.ite (<- go c) (<- go x) (<- go y))
    | .forall v vt b => do .ok (.forall v vt (<- go b))
    | .exists v vt b => do .ok (.exists v vt (<- go b))
    | .add l r => do .ok (.add (<- go l) (<- go r))
    | .sub l r => do .ok (.sub (<- go l) (<- go r))
    | .mul l r => do .ok (.mul (<- go l) (<- go r))
    | .ediv l r => do .ok (.ediv (<- go l) (<- go r))
    | .emod l r => do .ok (.emod (<- go l) (<- go r))
    | .neg a => do .ok (.neg (<- go a))
    | .lt l r => do .ok (.lt (<- go l) (<- go r))
    | .le l r => do .ok (.le (<- go l) (<- go r))
    | .ctorApp adt cn args ty => do
      let args' <- args.mapM go
      .ok (.ctorApp adt cn args' ty)
    | .matchCtor s adt arms rty => do
      let s' <- go s
      let arms' <- arms.mapM fun (cn, ps, b) => do
        .ok (cn, ps, <- go b)
      .ok (.matchCtor s' adt arms' rty)

/-- LCF-sound module-boundary constant qualification for exporting a closed (zero-hypothesis)
    proved theorem across module boundaries (`c` -> `modName.c` for module-local dot-free
    constants `c`, a pure injective renaming of uninterpreted/defined signature constants). -/
def Thm.qualifyModuleConsts (modName : String) (localConsts : List String) (th : Thm) :
    Except String Thm := do
  if !th.hyps.isEmpty then
    .error "Thm.qualifyModuleConsts: cannot export theorem with undischarged hypotheses"
  else if modName.isEmpty || localConsts.any (fun c => c.contains '.') then
    .error "Thm.qualifyModuleConsts: local constants must be dot-free module-local names"
  else
    let concl' <- renameHolConstsChecked 1024 modName localConsts th.concl
    .ok (Thm.mk [] concl')

def Thm.sym (th : Thm) : Except String Thm :=
  match th.concl with
  | .eq l r => .ok (Thm.mk th.hyps (.eq r l))
  | _ => .error s!"Thm.sym: expected equality theorem, got {th.concl.render}"

def Thm.trans (th1 th2 : Thm) : Except String Thm :=
  match th1.concl, th2.concl with
  | .eq a b1, .eq b2 c => do
    let eqMid <- alphaEqChecked 1024 b1 b2
    if !eqMid then
      .error s!"Thm.trans: middle terms do not match ({b1.render} vs {b2.render})"
    else do
      let hyps := unionHyps th1.hyps th2.hyps
      let _ <- checkConsistentVarTypes 1024 (.eq a c :: hyps)
      .ok (Thm.mk hyps (.eq a c))
  | _, _ => .error "Thm.trans: expected two equality theorems"

def Thm.mp (thImp thArg : Thm) : Except String Thm :=
  match thImp.concl with
  | .imp p q => do
    let eqAnt <- alphaEqChecked 1024 p thArg.concl
    if !eqAnt then
      .error s!"Thm.mp: antecedent `{p.render}` does not match `{thArg.concl.render}`"
    else do
      let hyps := unionHyps thImp.hyps thArg.hyps
      let _ <- checkConsistentVarTypes 1024 (q :: hyps)
      .ok (Thm.mk hyps q)
  | _ => .error s!"Thm.mp: expected implication, got {thImp.concl.render}"

def Thm.impIntro (p : HolTerm) (th : Thm) : Except String Thm := do
  let ty <- holTermWellTyped none p
  if ty != .bool then .error s!"Thm.impIntro: hypothesis is not Bool: {p.render}"
  else do
    let hyps := removeHyp p th.hyps
    let concl := HolTerm.imp p th.concl
    let _ <- checkConsistentVarTypes 1024 (concl :: hyps)
    .ok (Thm.mk hyps concl)

def Thm.eqMp (thEq thP : Thm) : Except String Thm :=
  match thEq.concl with
  | .eq p q => do
    let eqLhs <- alphaEqChecked 1024 p thP.concl
    if !eqLhs then
      .error s!"Thm.eqMp: LHS `{p.render}` does not match `{thP.concl.render}`"
    else do
      let hyps := unionHyps thEq.hyps thP.hyps
      let _ <- checkConsistentVarTypes 1024 (q :: hyps)
      .ok (Thm.mk hyps q)
  | _ => .error "Thm.eqMp: expected equality theorem"

def Thm.truthIntro : Thm :=
  Thm.mk [] (.boolLit true)

def Thm.exFalso (th : Thm) (goal : HolTerm) : Except String Thm := do
  let isFalse <- alphaEqChecked 1024 th.concl (.boolLit false)
  let ty <- holTermWellTyped none goal
  if isFalse && ty == .bool then do
    let _ <- checkConsistentVarTypes 1024 (goal :: th.hyps)
    .ok (Thm.mk th.hyps goal)
  else .error "Thm.exFalso: requires False theorem and Bool goal"

def Thm.conjIntro (th1 th2 : Thm) : Except String Thm := do
  let hyps := unionHyps th1.hyps th2.hyps
  let concl := HolTerm.and th1.concl th2.concl
  let ty <- holTermWellTyped none concl
  if ty != .bool then .error "Thm.conjIntro: conjuncts must have type Bool"
  else do
    let _ <- checkConsistentVarTypes 1024 (concl :: hyps)
    .ok (Thm.mk hyps concl)

def Thm.conjLeft (th : Thm) : Except String Thm :=
  match th.concl with
  | .and l _ => .ok (Thm.mk th.hyps l)
  | _ => .error "Thm.conjLeft: expected conjunction"

def Thm.conjRight (th : Thm) : Except String Thm :=
  match th.concl with
  | .and _ r => .ok (Thm.mk th.hyps r)
  | _ => .error "Thm.conjRight: expected conjunction"

def Thm.disjIntroLeft (th : Thm) (q : HolTerm) : Except String Thm := do
  let ty <- holTermWellTyped none q
  if ty != .bool then .error "Thm.disjIntroLeft: right disjunct is not Bool"
  else do
    let concl := HolTerm.or th.concl q
    let _ <- checkConsistentVarTypes 1024 (concl :: th.hyps)
    .ok (Thm.mk th.hyps concl)

def Thm.disjIntroRight (p : HolTerm) (th : Thm) : Except String Thm := do
  let ty <- holTermWellTyped none p
  if ty != .bool then .error "Thm.disjIntroRight: left disjunct is not Bool"
  else do
    let concl := HolTerm.or p th.concl
    let _ <- checkConsistentVarTypes 1024 (concl :: th.hyps)
    .ok (Thm.mk th.hyps concl)

def Thm.byCases (cond : HolTerm) (thT thF : Thm) : Except String Thm := do
  let ty <- holTermWellTyped none cond
  if ty != .bool then .error "Thm.byCases: split condition is not Bool"
  else do
    let eqConcl <- alphaEqChecked 1024 thT.concl thF.concl
    if !eqConcl then
      .error s!"Thm.byCases: branch conclusions differ (`{thT.concl.render}` vs `{thF.concl.render}`)"
    else do
      let hT := removeHyp cond thT.hyps
      let hF := removeHyp (.not cond) thF.hyps
      let hyps := unionHyps hT hF
      let _ <- checkConsistentVarTypes 1024 (thT.concl :: hyps)
      .ok (Thm.mk hyps thT.concl)

def Thm.forallIntro (v : String) (vty : HolTy) (th : Thm) : Except String Thm := do
  let concl := HolTerm.forall v vty th.concl
  let cty <- holTermWellTyped none concl
  if cty != .bool then .error "Thm.forallIntro: conclusion must have type Bool"
  else do
    let hypFvs <- checkConsistentVarTypes 1024 th.hyps
    if hypFvs.any (fun (k, _) => k == v) then
      .error s!"Thm.forallIntro: variable `{v}` occurs free in active hypotheses"
    else do
      let _ <- checkConsistentVarTypes 1024 (concl :: th.hyps)
      .ok (Thm.mk th.hyps concl)

def Thm.forallElim (arg : HolTerm) (th : Thm) : Except String Thm :=
  match th.concl with
  | .forall v vty body => do
    let aty <- holTermWellTyped none arg
    if aty != vty then
      .error s!"Thm.forallElim: argument `{arg.render}` does not have type `{vty.render}`"
    else do
      let instBody <- substTermChecked 1024 v arg body
      let bty <- holTermWellTyped none instBody
      if bty != .bool then .error "Thm.forallElim: instantiated body is not Bool"
      else do
        let _ <- checkConsistentVarTypes 1024 (instBody :: th.hyps)
        .ok (Thm.mk th.hyps instBody)
  | _ => .error s!"Thm.forallElim: expected universal quantifier, got {th.concl.render}"

def Thm.existsIntro (v : String) (vty : HolTy) (body witness : HolTerm) (th : Thm) :
    Except String Thm := do
  let wty <- holTermWellTyped none witness
  if wty != vty then
    .error s!"Thm.existsIntro: witness `{witness.render}` does not have type `{vty.render}`"
  else do
    let exTerm := HolTerm.exists v vty body
    let exTy <- holTermWellTyped none exTerm
    if exTy != .bool then
      .error "Thm.existsIntro: existential body must have type Bool"
    else do
      let instBody <- substTermChecked 1024 v witness body
      let eqInst <- alphaEqChecked 1024 th.concl instBody
      if !eqInst then
        .error "Thm.existsIntro: theorem conclusion does not match substituted existential body"
      else do
        let _ <- checkConsistentVarTypes 1024 (exTerm :: th.hyps)
        .ok (Thm.mk th.hyps exTerm)

/-- Unfold a registered pure functional definition `fn args = body[params := args]`.
    - Enforces distinct param names, theory-aware body well-typedness, and zero unbound free vars.
    - For `requires`-guarded recursive (`decreases`) functions (`defn.precond? = some pre`),
      attaches `[pre[params := args]]` as a theorem hypothesis so recursive definitions can
      NEVER be unfolded outside their proven terminating domain! -/
def Thm.defUnfold (thy : HolTheory) (fnName : String) (args : List HolTerm) : Except String Thm :=
  match thy.findDef fnName with
  | none => .error s!"Thm.defUnfold: unknown definition `{fnName}`"
  | some defn =>
    let paramNames := defn.params.map Prod.fst
    if hasDupNames paramNames then
      .error s!"Thm.defUnfold: definition `{fnName}` has duplicate parameter names"
    else if args.length != defn.params.length then
      .error s!"Thm.defUnfold: `{fnName}` expects {defn.params.length} arg(s), got {args.length}"
    else do
      let bodyTy <- holTermWellTyped (some thy) defn.body
      if bodyTy != defn.retTy then
        .error s!"Thm.defUnfold: definition `{fnName}` body type does not match return type"
      else do
        let bodyFvs <- freeVarTypesChecked 1024 defn.body
        for (fv, fty) in bodyFvs do
          match defn.params.find? (fun (pn, _) => pn == fv) with
          | none => throw s!"Thm.defUnfold: definition `{fnName}` body has unbound free variable `{fv}`"
          | some (_, pty) =>
            if pty != fty then
              throw s!"Thm.defUnfold: definition `{fnName}` body uses param `{fv}` at wrong type"
        for ((_, pty), a) in defn.params.zip args do
          let aty <- holTermWellTyped (some thy) a
          if aty != pty then
            throw s!"Thm.defUnfold: argument type mismatch unfolding `{fnName}`"
        let fnTy := defn.params.foldr (fun (_, pty) acc => HolTy.arrow pty acc) defn.retTy
        let lhs := HolTerm.mkAppChain (.const fnName fnTy) args
        let bindings := paramNames.zip args
        let rhs <- substManyChecked 1024 bindings defn.body
        let hyps <-
          match defn.precond? with
          | none => .ok []
          | some pre => do
            let preTy <- holTermWellTyped (some thy) pre
            if preTy != .bool then
              .error s!"Thm.defUnfold: precondition of `{fnName}` is not Bool"
            else do
              let preFvs <- freeVarTypesChecked 1024 pre
              for (fv, fty) in preFvs do
                match defn.params.find? (fun (pn, _) => pn == fv) with
                | none => throw s!"Thm.defUnfold: precondition of `{fnName}` has unbound variable `{fv}`"
                | some (_, pty) =>
                  if pty != fty then
                    throw s!"Thm.defUnfold: precondition of `{fnName}` uses param `{fv}` at wrong type"
              let instPre <- substManyChecked 1024 bindings pre
              .ok [instPre]
        let _ <- checkConsistentVarTypes 1024 (.eq lhs rhs :: hyps)
        .ok (Thm.mk hyps (.eq lhs rhs))

/-- Beta reduction `((\v : T. body) arg) = body[v := arg]` (fail-closed scoped typing & subst). -/
def Thm.beta (v : String) (vty : HolTy) (body arg : HolTerm) : Except String Thm := do
  let redex := HolTerm.app (.lam v vty body) arg
  let _ <- holTermWellTyped none redex
  let rhs <- substTermChecked 1024 v arg body
  let _ <- holTermWellTyped none (.eq redex rhs)
  .ok (Thm.mk [] (.eq redex rhs))

/-- `if True then t else f = t` and `if False then t else f = f`. -/
def Thm.iteTrue (t f : HolTerm) : Except String Thm := do
  let lhs := HolTerm.ite (.boolLit true) t f
  let _ <- holTermWellTyped none lhs
  .ok (Thm.mk [] (.eq lhs t))

def Thm.iteFalse (t f : HolTerm) : Except String Thm := do
  let lhs := HolTerm.ite (.boolLit false) t f
  let _ <- holTermWellTyped none lhs
  .ok (Thm.mk [] (.eq lhs f))

/-- Theory-validated pattern-match reduction on a concrete ADT/tuple constructor:
    `(match C a1 .. ak with ... | C x1 .. xk => body) = body[x_i := a_i]`. -/
def Thm.matchReduce (thy : HolTheory) (t : HolTerm) : Except String Thm :=
  match t with
  | .matchCtor (.ctorApp adt1 cname args _) adt2 arms resTy =>
    if adt1 != adt2 then .error "Thm.matchReduce: ADT mismatch"
    else do
      let tTy <- holTermWellTyped (some thy) t
      if tTy != resTy then .error "Thm.matchReduce: ill-typed match expression"
      else
        match arms.find? (fun (cn, _, _) => cn == cname) with
        | none => .error s!"Thm.matchReduce: constructor `{cname}` not found in match arms"
        | some (_, params, body) =>
          let paramNames := params.map Prod.fst
          if hasDupNames paramNames then
            .error s!"Thm.matchReduce: duplicate binder in arm `{cname}`"
          else if params.length != args.length then
            .error s!"Thm.matchReduce: arity mismatch for `{cname}`"
          else do
            for ((_, pty), a) in params.zip args do
              let aty <- holTermWellTyped (some thy) a
              if aty != pty then
                throw s!"Thm.matchReduce: constructor arg type mismatch for `{cname}`"
            let rhs <- substManyChecked 1024 (paramNames.zip args) body
            let _ <- holTermWellTyped (some thy) (.eq t rhs)
            .ok (Thm.mk [] (.eq t rhs))
  | _ => .error "Thm.matchReduce: scrutinee is not a constructor application"

/-- Fail-closed congruence validation for `Thm.rewriteTerm` (zero fuel-0 free-var truncation!). -/
private def isCongruentRewriteChecked (fuel : Nat) (lhs rhs : HolTerm)
    (lhsFvs rhsFvs : List String) (t1 t2 : HolTerm) : Except String Bool :=
  match fuel with
  | 0 => .error "Thm.rewriteTerm: congruence depth exceeded"
  | fuel' + 1 => do
    if <- alphaEqChecked 1024 t1 t2 then .ok true
    else if (<- alphaEqChecked 1024 t1 lhs) && (<- alphaEqChecked 1024 t2 rhs) then .ok true
    else
      match t1, t2 with
      | .app f1 a1, .app f2 a2 | .eq f1 a1, .eq f2 a2
      | .and f1 a1, .and f2 a2 | .or f1 a1, .or f2 a2 | .imp f1 a1, .imp f2 a2
      | .add f1 a1, .add f2 a2 | .sub f1 a1, .sub f2 a2 | .mul f1 a1, .mul f2 a2
      | .ediv f1 a1, .ediv f2 a2 | .emod f1 a1, .emod f2 a2
      | .lt f1 a1, .lt f2 a2 | .le f1 a1, .le f2 a2 => do
        let b1 <- isCongruentRewriteChecked fuel' lhs rhs lhsFvs rhsFvs f1 f2
        if !b1 then .ok false else isCongruentRewriteChecked fuel' lhs rhs lhsFvs rhsFvs a1 a2
      | .not a1, .not a2 | .neg a1, .neg a2 =>
        isCongruentRewriteChecked fuel' lhs rhs lhsFvs rhsFvs a1 a2
      | .ite c1 x1 y1, .ite c2 x2 y2 => do
        let bc <- isCongruentRewriteChecked fuel' lhs rhs lhsFvs rhsFvs c1 c2
        if !bc then .ok false
        else do
          let bx <- isCongruentRewriteChecked fuel' lhs rhs lhsFvs rhsFvs x1 x2
          if !bx then .ok false else isCongruentRewriteChecked fuel' lhs rhs lhsFvs rhsFvs y1 y2
      | .ctorApp adt1 cn1 as1 ty1, .ctorApp adt2 cn2 as2 ty2 =>
        if adt1 != adt2 || cn1 != cn2 || ty1 != ty2 || as1.length != as2.length then .ok false
        else
          (as1.zip as2).foldlM (fun acc (x, y) =>
            if !acc then .ok false else isCongruentRewriteChecked fuel' lhs rhs lhsFvs rhsFvs x y) true
      | .matchCtor s1 adt1 arms1 ty1, .matchCtor s2 adt2 arms2 ty2 =>
        if adt1 != adt2 || ty1 != ty2 || arms1.length != arms2.length then .ok false
        else do
          let bs <- isCongruentRewriteChecked fuel' lhs rhs lhsFvs rhsFvs s1 s2
          if !bs then .ok false
          else
            (arms1.zip arms2).foldlM (fun acc ((c1, ps1, b1), (c2, ps2, b2)) => do
              if !acc then .ok false
              else if c1 != c2 || ps1 != ps2 then .ok false
              else if <- alphaEqChecked 1024 b1 b2 then .ok true
              else
                let pNames := ps1.map Prod.fst
                let noCapture := pNames.all (fun p => !lhsFvs.contains p && !rhsFvs.contains p)
                if !noCapture then .ok false
                else isCongruentRewriteChecked fuel' lhs rhs lhsFvs rhsFvs b1 b2) true
      | .lam v1 ty1 b1, .lam v2 ty2 b2
      | .forall v1 ty1 b1, .forall v2 ty2 b2
      | .exists v1 ty1 b1, .exists v2 ty2 b2 => do
        if v1 != v2 || ty1 != ty2 then .ok false
        else if <- alphaEqChecked 1024 b1 b2 then .ok true
        else
          let noCapture := !lhsFvs.contains v1 && !rhsFvs.contains v1
          if !noCapture then .ok false
          else isCongruentRewriteChecked fuel' lhs rhs lhsFvs rhsFvs b1 b2
      | _, _ => .ok false

/-- Congruence substitution: given `Γ ⊢ lhs = rhs`, if `replaced` is a valid capture-free
    congruent rewrite of `target`, produce `Γ ⊢ target = replaced`. -/
def Thm.rewriteTerm (thEq : Thm) (target replaced : HolTerm) : Except String Thm :=
  match thEq.concl with
  | .eq lhs rhs => do
    let ty1 <- holTermWellTyped none target
    let ty2 <- holTermWellTyped none replaced
    if ty1 != ty2 then
      .error "Thm.rewriteTerm: target and replacement types do not match"
    else do
      let lhsFvs <- freeVarNamesChecked 1024 lhs
      let rhsFvs <- freeVarNamesChecked 1024 rhs
      let okCong <- isCongruentRewriteChecked 1024 lhs rhs lhsFvs rhsFvs target replaced
      if !okCong then
        .error "Thm.rewriteTerm: replacement is not a valid congruent rewrite"
      else do
        let _ <- checkConsistentVarTypes 1024 (.eq target replaced :: thEq.hyps)
        .ok (Thm.mk thEq.hyps (.eq target replaced))
  | _ => .error "Thm.rewriteTerm: expected equality theorem"

/-- Structural induction over any strictly-positive registered ADT in `HolTheory`.
    Each branch `(ctorName, argVars, th)` must prove `goal[var := C argVars]` using only
    outer hypotheses plus inductive hypotheses `goal[var := arg_i]` for recursive fields
    of type `adtTy`, with `argVars` distinct and fresh w.r.t. BOTH `outerHyps` AND
    `freeVars(goal) \ {varName}`! -/
def Thm.adtInduction (thy : HolTheory) (adtName : String) (adtArgs : List HolTy)
    (varName : String) (goal : HolTerm) (outerHyps : List HolTerm)
    (branches : List (String × List (String × HolTy) × Thm)) : Except String Thm :=
  if hasDupNames (thy.adts.map (·.name)) then
    .error "Thm.adtInduction: theory contains duplicate ADT names"
  else
  match thy.findAdt adtName with
  | none => .error s!"Thm.adtInduction: unknown ADT `{adtName}`"
  | some adtDef =>
    let adtTy := HolTy.adt adtName adtArgs
    if hasDupNames (adtDef.ctors.map (·.name)) then
      .error s!"Thm.adtInduction: ADT `{adtName}` contains duplicate constructor names"
    else if !adtIsStrictlyPositive thy adtName adtDef then
      .error s!"Thm.adtInduction: ADT `{adtName}` is not strictly positive"
    else if !adtIsInhabited thy adtName adtArgs then
      .error s!"Thm.adtInduction: ADT `{adtName}` is not provably inhabited"
    else if adtArgs.length != adtDef.typeParams.length then
      .error s!"Thm.adtInduction: ADT `{adtName}` expects {adtDef.typeParams.length} type arg(s), got {adtArgs.length}"
    else if hasDupNames (branches.map (fun (cn, _, _) => cn)) then
      .error s!"Thm.adtInduction: duplicate branch constructor in induction on `{adtName}`"
    else do
      let gTy <- holTermWellTyped (some thy) goal
      if gTy != .bool then
        .error "Thm.adtInduction: induction goal must have type Bool"
      else do
        for oh in outerHyps do
          let ohTy <- holTermWellTyped (some thy) oh
          if ohTy != .bool then
            throw s!"Thm.adtInduction: outer hypothesis `{oh.render}` must have type Bool"
        let goalFvTypes <- freeVarTypesChecked 1024 goal
        match goalFvTypes.find? (fun (k, _) => k == varName) with
        | some (_, vt) =>
          if vt != adtTy then
            throw s!"Thm.adtInduction: induction variable `{varName}` has type `{vt.render}` in goal, expected `{adtTy.render}`"
        | none => pure ()
        let outerFvTypes <- checkConsistentVarTypes 1024 outerHyps
        if outerFvTypes.any (fun (k, _) => k == varName) then
          throw s!"Thm.adtInduction: induction variable `{varName}` occurs free in outer hypotheses"
        let goalOtherFvs := (goalFvTypes.map Prod.fst).filter (· != varName)
        let outerFvNames := outerFvTypes.map Prod.fst
        let tyEnv := adtDef.typeParams.zip adtArgs
        for cdef in adtDef.ctors do
          match branches.find? (fun (cn, _, _) => cn == cdef.name) with
          | none => throw s!"Thm.adtInduction: missing induction branch for constructor `{cdef.name}`"
          | some (_, argVars, brThm) =>
            let instFieldTys <- cdef.fieldTys.mapM (substHolTyChecked 64 tyEnv)
            let argNames := argVars.map Prod.fst
            if argVars.length != instFieldTys.length then
              throw s!"Thm.adtInduction: branch `{cdef.name}` expects {instFieldTys.length} field(s), got {argVars.length}"
            else if hasDupNames argNames then
              throw s!"Thm.adtInduction: branch `{cdef.name}` has duplicate constructor variable name"
            else if !(argVars.zip instFieldTys).all (fun ((_, vt), ft) => vt == ft) then
              throw s!"Thm.adtInduction: branch `{cdef.name}` field types do not match constructor signature"
            else if argNames.any (fun an => outerFvNames.contains an) then
              throw s!"Thm.adtInduction: constructor variable in branch `{cdef.name}` clashes with outer hypotheses"
            else if argNames.any (fun an => goalOtherFvs.contains an) then
              throw s!"Thm.adtInduction: constructor variable in branch `{cdef.name}` clashes with free variable in induction goal"
            else do
              let ctorTerm := HolTerm.ctorApp adtName cdef.name (argVars.map (fun (n, t) => .var n t)) adtTy
              let expectedConcl <- substTermChecked 1024 varName ctorTerm goal
              let eqConcl <- alphaEqChecked 1024 brThm.concl expectedConcl
              if !eqConcl then
                throw s!"Thm.adtInduction: branch `{cdef.name}` proved `{brThm.concl.render}`, expected `{expectedConcl.render}`"
              else do
                let indHyps <- argVars.foldlM (fun acc (an, aty) =>
                  if aty == adtTy then do
                    let ih <- substTermChecked 1024 varName (.var an aty) goal
                    .ok (acc ++ [ih])
                  else .ok acc) []
                let allowedHyps := unionHyps outerHyps indHyps
                let allAllowed <- brThm.hyps.foldlM (fun ok h =>
                  if !ok then .ok false
                  else allowedHyps.foldlM (fun found a =>
                    if found then .ok true else alphaEqChecked 1024 h a) false) true
                if !allAllowed then
                  throw s!"Thm.adtInduction: branch `{cdef.name}` uses undischarged extra hypothesis"
        if branches.length != adtDef.ctors.length then
          throw s!"Thm.adtInduction: induction on `{adtName}` has {branches.length} branch(es), expected {adtDef.ctors.length}"
        let concl := HolTerm.forall varName adtTy goal
        let _ <- checkConsistentVarTypes 1024 (concl :: outerHyps)
        .ok (Thm.mk outerHyps concl)

/-!
### Sound Linear-Integer, Interval, Disequality, Equality, & Finite-Float Decision Rule (`Thm.arithDecide`)
-/

structure HolLin where
  const : Int
  terms : List (String × Int) -- keyed by injective `holTermKeyChecked` of atomic int subterms
  deriving Repr, BEq

def holLinAddCoeff (k : String) (c : Int) : List (String × Int) -> List (String × Int)
  | [] => if c == 0 then [] else [(k, c)]
  | (n, cur) :: rest =>
    if n == k then
      let nc := cur + c
      if nc == 0 then rest else (k, nc) :: rest
    else (n, cur) :: holLinAddCoeff k c rest

def holLinAdd (a b : HolLin) : HolLin :=
  { const := a.const + b.const
  , terms := b.terms.foldl (fun acc (k, c) => holLinAddCoeff k c acc) a.terms }

def holLinNeg (a : HolLin) : HolLin :=
  { const := -a.const, terms := a.terms.map (fun (k, c) => (k, -c)) }

def holLinSub (a b : HolLin) : HolLin :=
  holLinAdd a (holLinNeg b)

def holLinScale (k : Int) (a : HolLin) : HolLin :=
  if k == 0 then { const := 0, terms := [] }
  else { const := k * a.const, terms := a.terms.map (fun (n, c) => (n, k * c)) }

def holLinIsConst (a : HolLin) : Option Int :=
  if a.terms.isEmpty then some a.const else none

/-- Fail-closed conversion of a `HolTerm` of type `Int` into a normalized `HolLin`,
    keying every opaque int subterm by injective `holTermKeyChecked` (zero `render` collisions!). -/
def termToHolLinChecked (fuel : Nat) (t : HolTerm) : Except String HolLin :=
  match fuel with
  | 0 => .error "HOL kernel: linear arithmetic term depth exceeded"
  | fuel' + 1 =>
    match t with
    | .intLit n => .ok { const := n, terms := [] }
    | .neg a => do .ok (holLinNeg (<- termToHolLinChecked fuel' a))
    | .add a b => do .ok (holLinAdd (<- termToHolLinChecked fuel' a) (<- termToHolLinChecked fuel' b))
    | .sub a b => do .ok (holLinSub (<- termToHolLinChecked fuel' a) (<- termToHolLinChecked fuel' b))
    | .mul a b => do
      let la <- termToHolLinChecked fuel' a
      let lb <- termToHolLinChecked fuel' b
      match holLinIsConst la, holLinIsConst lb with
      | some ca, some cb => .ok { const := ca * cb, terms := [] }
      | some ca, none => .ok (holLinScale ca lb)
      | none, some cb => .ok (holLinScale cb la)
      | none, none => do .ok { const := 0, terms := [(<- holTermKeyChecked 1024 t, 1)] }
    | .ediv a b => do
      let la <- termToHolLinChecked fuel' a
      let lb <- termToHolLinChecked fuel' b
      match holLinIsConst la, holLinIsConst lb with
      | some ca, some cb =>
        if cb != 0 then .ok { const := ca / cb, terms := [] }
        else do .ok { const := 0, terms := [(<- holTermKeyChecked 1024 t, 1)] }
      | _, _ => do .ok { const := 0, terms := [(<- holTermKeyChecked 1024 t, 1)] }
    | .emod a b => do
      let la <- termToHolLinChecked fuel' a
      let lb <- termToHolLinChecked fuel' b
      match holLinIsConst la, holLinIsConst lb with
      | some ca, some cb =>
        if cb != 0 then .ok { const := ca % cb, terms := [] }
        else do .ok { const := 0, terms := [(<- holTermKeyChecked 1024 t, 1)] }
      | _, _ => do .ok { const := 0, terms := [(<- holTermKeyChecked 1024 t, 1)] }
    | other => do .ok { const := 0, terms := [(<- holTermKeyChecked 1024 other, 1)] }

/-- Collect non-negative length atoms (`Array.length`, `Arena.len`, `String.length`) with exact
    head-type verification and injective `holTermKeyChecked` keying. -/
private def collectNonNegAtomsChecked (fuel : Nat) (t : HolTerm) : Except String (List HolLin) :=
  match fuel with
  | 0 => .error "HOL kernel: non-neg atom scan depth exceeded"
  | fuel' + 1 =>
    match t with
    | .app (.const fn headTy) arg => do
      let isValidLen :=
        match fn, headTy with
        | "Array.length", .arrow (.array _) .int => true
        | "Arena.len", .arrow (.arena _) .int => true
        | "String.length", .arrow .string .int => true
        | _, _ => false
      let here <-
        if isValidLen then do
          let k <- holTermKeyChecked 1024 t
          .ok [{ const := 0, terms := [(k, -1)] }]
        else .ok []
      let sub <- collectNonNegAtomsChecked fuel' arg
      .ok (here ++ sub)
    | .app f a | .eq f a | .and f a | .or f a | .imp f a
    | .add f a | .sub f a | .mul f a | .ediv f a | .emod f a | .lt f a | .le f a => do
      .ok ((<- collectNonNegAtomsChecked fuel' f) ++ (<- collectNonNegAtomsChecked fuel' a))
    | .not a | .neg a => collectNonNegAtomsChecked fuel' a
    | .ite c t1 t2 => do
      .ok ((<- collectNonNegAtomsChecked fuel' c)
           ++ (<- collectNonNegAtomsChecked fuel' t1)
           ++ (<- collectNonNegAtomsChecked fuel' t2))
    | .ctorApp _ _ args _ =>
      args.foldlM (fun acc a => do .ok (acc ++ (<- collectNonNegAtomsChecked fuel' a))) []
    | _ => .ok []

/-- Collect non-linear multiplication terms `a * b` so bounded intervals on `a` and `b`
    soundly bound `a * b`. -/
private def collectMulTerms (fuel : Nat) (t : HolTerm) : List (HolTerm × HolTerm × HolTerm) :=
  match fuel with
  | 0 => []
  | fuel' + 1 =>
    match t with
    | .mul a b =>
      (t, a, b) :: collectMulTerms fuel' a ++ collectMulTerms fuel' b
    | .app f a | .eq f a | .and f a | .or f a | .imp f a
    | .add f a | .sub f a | .ediv f a | .emod f a | .lt f a | .le f a =>
      collectMulTerms fuel' f ++ collectMulTerms fuel' a
    | .not a | .neg a => collectMulTerms fuel' a
    | .ite c t1 t2 =>
      collectMulTerms fuel' c ++ collectMulTerms fuel' t1 ++ collectMulTerms fuel' t2
    | _ => []

private structure ArithFacts where
  leZeros : List HolLin
  neqZeros : List HolLin
  posAtoms : List HolTerm
  negAtoms : List HolTerm
  eqPairs : List (HolTerm × HolTerm)
  neqPairs : List (HolTerm × HolTerm)
  contradiction : Bool := false

private def ArithFacts.empty : ArithFacts :=
  { leZeros := [], neqZeros := [], posAtoms := [], negAtoms := [], eqPairs := [], neqPairs := [] }

private def addLeZero (e : HolLin) (f : ArithFacts) : ArithFacts :=
  match holLinIsConst e with
  | some c => if c > 0 then { f with contradiction := true } else f
  | none =>
    if f.leZeros.contains e then f else { f with leZeros := e :: f.leZeros }

private def addNeqZero (e : HolLin) (f : ArithFacts) : ArithFacts :=
  match holLinIsConst e with
  | some c => if c == 0 then { f with contradiction := true } else f
  | none =>
    if f.neqZeros.contains e then f else { f with neqZeros := e :: f.neqZeros }

/-- Find the first binder-free `.ite c t1 t2` inside an atomic formula `t`. -/
def splitIteInTerm? (fuel : Nat) (t : HolTerm) : Option (HolTerm × HolTerm × HolTerm) :=
  match fuel with
  | 0 => none
  | fuel' + 1 =>
    let split2 (a b : HolTerm) (mk : HolTerm -> HolTerm -> HolTerm) :
        Option (HolTerm × HolTerm × HolTerm) :=
      match splitIteInTerm? fuel' a with
      | some (c, a1, a2) => some (c, mk a1 b, mk a2 b)
      | none =>
        match splitIteInTerm? fuel' b with
        | some (c, b1, b2) => some (c, mk a b1, mk a b2)
        | none => none
    match t with
    | .ite c t1 t2 => some (c, t1, t2)
    | .not a => (splitIteInTerm? fuel' a).map fun (c, a1, a2) => (c, .not a1, .not a2)
    | .neg a => (splitIteInTerm? fuel' a).map fun (c, a1, a2) => (c, .neg a1, .neg a2)
    | .eq a b => split2 a b HolTerm.eq
    | .lt a b => split2 a b HolTerm.lt
    | .le a b => split2 a b HolTerm.le
    | .add a b => split2 a b HolTerm.add
    | .sub a b => split2 a b HolTerm.sub
    | .mul a b => split2 a b HolTerm.mul
    | .ediv a b => split2 a b HolTerm.ediv
    | .emod a b => split2 a b HolTerm.emod
    | .app f a => split2 f a HolTerm.app
    | _ => none

/-- Sound integer disequality tightening: `e <= 0 /\ (e != 0 \/ -e != 0) ==> e + 1 <= 0`. -/
def tightenHolLin (les : List HolLin) (neqs : List HolLin) : List HolLin :=
  les.foldl (fun acc e =>
    let hitsNeq := neqs.any (fun d => d == e || d == holLinNeg e)
    if hitsNeq then
      let tight := holLinAdd e { const := 1, terms := [] }
      if acc.contains tight then acc else tight :: acc
    else acc) les

/-- True iff `les` contains an explicit constant contradiction `c <= 0` with `c > 0`. -/
def hasConstClash (les : List HolLin) : Bool :=
  les.any fun e =>
    match holLinIsConst e with
    | some c => c > 0
    | none => false

/-- Extract sound single-variable integer interval bounds `[lo, hi]` for `key` from `les`. -/
def getHolLinBounds (les : List HolLin) (key : String) : Option Int × Option Int :=
  les.foldl (fun (lo?, hi?) e =>
    match e.terms with
    | [(k, c)] =>
      if k != key then (lo?, hi?)
      else if c > 0 then
        let u := (-e.const) / c
        let hi' := match hi? with | some h => some (min h u) | none => some u
        (lo?, hi')
      else if c < 0 then
        let d := -c
        let l := (e.const + d - 1) / d
        let lo' := match lo? with | some lo => some (max lo l) | none => some l
        (lo', hi?)
      else (lo?, hi?)
    | _ => (lo?, hi?)) (none, none)

/-- One step of sound Fourier–Motzkin elimination on variable `v` over `les` (bounded output cap). -/
def fmElimVar (v : String) (les : List HolLin) : List HolLin :=
  let pos := les.filter (fun e => match e.terms.find? (·.1 == v) with | some (_, c) => c > 0 | none => false)
  let neg := les.filter (fun e => match e.terms.find? (·.1 == v) with | some (_, c) => c < 0 | none => false)
  let rest := les.filter (fun e => !(e.terms.any (·.1 == v)))
  pos.foldl (fun acc ep =>
    match ep.terms.find? (·.1 == v) with
    | some (_, cp) =>
      neg.foldl (fun acc2 en =>
        if acc2.length >= 64 then acc2
        else
          match en.terms.find? (·.1 == v) with
          | some (_, cn) =>
            if cp > 0 && cn < 0 then
              let comb := holLinAdd (holLinScale (-cn) ep) (holLinScale cp en)
              if acc2.contains comb then acc2 else comb :: acc2
            else acc2
          | none => acc2) acc
    | none => acc) rest

/-- Iterative Fourier–Motzkin + disequality-tightening refutation loop. -/
def fmLoop (neqs : List HolLin) : List String -> List HolLin -> Bool
  | [], cur => hasConstClash cur
  | v :: vrest, cur =>
    if hasConstClash cur then true
    else
      let tightenedCur := tightenHolLin cur neqs
      if hasConstClash tightenedCur then true
      else fmLoop neqs vrest (fmElimVar v tightenedCur)

/-- Check whether `arg` is provably within `i64` range (hence `Float.fromInt arg` is finite). -/
private def argProvablyInI64 (les : List HolLin) (arg : HolTerm) : Bool :=
  match termToHolLinChecked 64 arg with
  | .error _ => false
  | .ok la =>
    match holLinIsConst la with
    | some c => inI64Range c
    | none =>
      match la.terms with
      | [(k, 1)] =>
        if la.const == 0 then
          match getHolLinBounds les k with
          | (some lo, some hi) => i64Min <= lo && hi <= i64Max
          | _ => false
        else false
      | _ => false

/-- Extract conjunctive literals from a list of assumed formulas into `ArithFacts`,
    splitting disjunctions via a bounded branch search (`branchFuel`).
    Strictly fail-closed: any key/term/fuel error returns `false` (cannot refute). -/
private def refuteFormulaList (branchFuel : Nat) (todo : List HolTerm) (facts : ArithFacts) : Bool :=
  if facts.contradiction then true
  else
    match todo with
    | [] =>
      let propClash :=
        facts.posAtoms.any (fun p => facts.negAtoms.any (fun n => alphaEq 1024 p n))
        || facts.neqPairs.any (fun (a, b) => alphaEq 1024 a b)
        || facts.neqPairs.any (fun (a, b) =>
            facts.eqPairs.any (fun (x, y) =>
              (alphaEq 1024 a x && alphaEq 1024 b y) || (alphaEq 1024 a y && alphaEq 1024 b x)))
      if propClash then true
      else
        let les1 := tightenHolLin (tightenHolLin facts.leZeros facts.neqZeros) facts.neqZeros
        if hasConstClash les1 then true
        else
          -- Check `Float.isFinite` rules (`Float.fromInt` requires provable `inI64`!)
          let floatContradicted := facts.negAtoms.any fun na =>
            match na with
            | .app (.const "Float.isFinite" _) arg =>
              match arg with
              | .floatLit _ fv => !(fv.isNaN || fv.isInf)
              | .app (.const "Float.fromInt" _) iArg => argProvablyInI64 les1 iArg
              | .app (.const "Float.neg" _) inner | .app (.const "Float.abs" _) inner =>
                facts.posAtoms.any (fun p => alphaEq 1024 p (.isFinite inner))
              | .app (.const "Float.sqrt" _) inner =>
                facts.posAtoms.any (fun p => alphaEq 1024 p (.isFinite inner)) &&
                facts.posAtoms.any (fun p =>
                  alphaEq 1024 p (.floatLe (.floatLit "0.0" 0.0) inner)
                  || alphaEq 1024 p (.floatLt (.floatLit "0.0" 0.0) inner))
              | _ => false
            | _ => false
          if floatContradicted then true
          else
            let mulTerms := (facts.posAtoms ++ facts.negAtoms).foldl (fun acc t => acc ++ collectMulTerms 64 t) []
            let lesWithMul := mulTerms.foldl (fun acc (mt, a, b) =>
              match termToHolLinChecked 64 a, termToHolLinChecked 64 b, holTermKeyChecked 1024 mt with
              | .ok la, .ok lb, .ok k =>
                match la.terms, lb.terms with
                | [(ka, 1)], [(kb, 1)] =>
                  if la.const == 0 && lb.const == 0 then
                    let (loA?, hiA?) := getHolLinBounds acc ka
                    let (loB?, hiB?) := getHolLinBounds acc kb
                    match loA?, hiA?, loB?, hiB? with
                    | some loA, some hiA, some loB, some hiB =>
                      let p1 := loA * loB
                      let p2 := loA * hiB
                      let p3 := hiA * loB
                      let p4 := hiA * hiB
                      let mn := min (min p1 p2) (min p3 p4)
                      let mx := max (max p1 p2) (max p3 p4)
                      { const := mn, terms := [(k, -1)] } :: { const := -mx, terms := [(k, 1)] } :: acc
                    | _, _, _, _ => acc
                  else acc
                | _, _ => acc
              | _, _, _ => acc) les1
            let allVars := lesWithMul.foldl (fun acc e =>
              e.terms.foldl (fun a (k, _) => if a.contains k then a else k :: a) acc) []
            fmLoop facts.neqZeros allVars lesWithMul
    | cur :: rest =>
      match branchFuel with
      | 0 => false
      | bf' + 1 =>
        let facts0 :=
          match collectNonNegAtomsChecked 128 cur with
          | .ok nonNegs => nonNegs.foldl (fun f e => addLeZero e f) facts
          | .error _ => facts
        match splitIteInTerm? 64 cur with
        | some (c, onT, onF) =>
          refuteFormulaList bf' (c :: onT :: rest) facts0
          && refuteFormulaList bf' (.not c :: onF :: rest) facts0
        | none =>
        match cur with
        | .boolLit true => refuteFormulaList bf' rest facts0
        | .boolLit false => true
        | .not (.boolLit true) => true
        | .not (.boolLit false) => refuteFormulaList bf' rest facts0
        | .not (.not p) => refuteFormulaList bf' (p :: rest) facts0
        | .and p q => refuteFormulaList bf' (p :: q :: rest) facts0
        | .not (.or p q) => refuteFormulaList bf' (.not p :: .not q :: rest) facts0
        | .not (.imp p q) => refuteFormulaList bf' (p :: .not q :: rest) facts0
        | .or p q =>
          refuteFormulaList bf' (p :: rest) facts0 && refuteFormulaList bf' (q :: rest) facts0
        | .imp p q =>
          refuteFormulaList bf' (.not p :: rest) facts0 && refuteFormulaList bf' (q :: rest) facts0
        | .not (.and p q) =>
          refuteFormulaList bf' (.not p :: rest) facts0 && refuteFormulaList bf' (.not q :: rest) facts0
        | .lt a b =>
          match termToHolLinChecked 64 a, termToHolLinChecked 64 b with
          | .ok la, .ok lb =>
            let diff := holLinAdd (holLinSub la lb) { const := 1, terms := [] }
            refuteFormulaList bf' rest (addLeZero diff { facts0 with posAtoms := cur :: facts0.posAtoms })
          | _, _ => refuteFormulaList bf' rest { facts0 with posAtoms := cur :: facts0.posAtoms }
        | .le a b =>
          match termToHolLinChecked 64 a, termToHolLinChecked 64 b with
          | .ok la, .ok lb =>
            let diff := holLinSub la lb
            refuteFormulaList bf' rest (addLeZero diff { facts0 with posAtoms := cur :: facts0.posAtoms })
          | _, _ => refuteFormulaList bf' rest { facts0 with posAtoms := cur :: facts0.posAtoms }
        | .not (.lt a b) =>
          match termToHolLinChecked 64 a, termToHolLinChecked 64 b with
          | .ok la, .ok lb =>
            let diff := holLinSub lb la
            refuteFormulaList bf' rest (addLeZero diff { facts0 with negAtoms := .lt a b :: facts0.negAtoms })
          | _, _ => refuteFormulaList bf' rest { facts0 with negAtoms := .lt a b :: facts0.negAtoms }
        | .not (.le a b) =>
          match termToHolLinChecked 64 a, termToHolLinChecked 64 b with
          | .ok la, .ok lb =>
            let diff := holLinAdd (holLinSub lb la) { const := 1, terms := [] }
            refuteFormulaList bf' rest (addLeZero diff { facts0 with negAtoms := .le a b :: facts0.negAtoms })
          | _, _ => refuteFormulaList bf' rest { facts0 with negAtoms := .le a b :: facts0.negAtoms }
        | .eq (.charLit c1) (.charLit c2) =>
          if c1 == c2 then refuteFormulaList bf' rest facts0 else true
        | .eq (.strLit s1) (.strLit s2) =>
          if s1 == s2 then refuteFormulaList bf' rest facts0 else true
        | .eq a b =>
          if holTermTy? 1024 a == some .int then
            match termToHolLinChecked 64 a, termToHolLinChecked 64 b with
            | .ok la, .ok lb =>
              let diff := holLinSub la lb
              let f1 := addLeZero diff (addLeZero (holLinNeg diff) facts0)
              refuteFormulaList bf' rest { f1 with posAtoms := cur :: f1.posAtoms, eqPairs := (a, b) :: f1.eqPairs }
            | _, _ =>
              refuteFormulaList bf' rest { facts0 with posAtoms := cur :: facts0.posAtoms, eqPairs := (a, b) :: facts0.eqPairs }
          else if holTermTy? 1024 a == some .bool then
            match b with
            | .boolLit true => refuteFormulaList bf' (a :: rest) { facts0 with eqPairs := (a, b) :: facts0.eqPairs }
            | .boolLit false => refuteFormulaList bf' (.not a :: rest) { facts0 with eqPairs := (a, b) :: facts0.eqPairs }
            | _ => refuteFormulaList bf' rest { facts0 with posAtoms := cur :: facts0.posAtoms, eqPairs := (a, b) :: facts0.eqPairs }
          else
            refuteFormulaList bf' rest { facts0 with posAtoms := cur :: facts0.posAtoms, eqPairs := (a, b) :: facts0.eqPairs }
        | .not (.eq (.charLit c1) (.charLit c2)) =>
          if c1 == c2 then true else refuteFormulaList bf' rest facts0
        | .not (.eq (.strLit s1) (.strLit s2)) =>
          if s1 == s2 then true else refuteFormulaList bf' rest facts0
        | .not (.eq a b) =>
          if holTermTy? 1024 a == some .int then
            match termToHolLinChecked 64 a, termToHolLinChecked 64 b with
            | .ok la, .ok lb =>
              let diff := holLinSub la lb
              let f1 := addNeqZero diff facts0
              refuteFormulaList bf' rest { f1 with negAtoms := .eq a b :: f1.negAtoms, neqPairs := (a, b) :: f1.neqPairs }
            | _, _ =>
              refuteFormulaList bf' rest { facts0 with negAtoms := .eq a b :: facts0.negAtoms, neqPairs := (a, b) :: facts0.neqPairs }
          else if holTermTy? 1024 a == some .bool then
            match b with
            | .boolLit true => refuteFormulaList bf' (.not a :: rest) { facts0 with neqPairs := (a, b) :: facts0.neqPairs }
            | .boolLit false => refuteFormulaList bf' (a :: rest) { facts0 with neqPairs := (a, b) :: facts0.neqPairs }
            | _ => refuteFormulaList bf' rest { facts0 with negAtoms := .eq a b :: facts0.negAtoms, neqPairs := (a, b) :: facts0.neqPairs }
          else
            refuteFormulaList bf' rest { facts0 with negAtoms := .eq a b :: facts0.negAtoms, neqPairs := (a, b) :: facts0.neqPairs }
        | .not p =>
          refuteFormulaList bf' rest { facts0 with negAtoms := p :: facts0.negAtoms }
        | .ite c t1 t2 =>
          refuteFormulaList bf' (c :: t1 :: rest) facts0
          && refuteFormulaList bf' (.not c :: t2 :: rest) facts0
        | other =>
          refuteFormulaList bf' rest { facts0 with posAtoms := other :: facts0.posAtoms }

/-- Sound LCF decision rule for propositional + linear integer + interval + disequality +
    finite-Float + length non-negativity goals: proves `hyps ⊢ goal` via refutation of `hyps ∧ ¬goal`. -/
def Thm.arithDecide (hyps : List HolTerm) (goal : HolTerm) : Except String Thm := do
  let gTy <- holTermWellTyped none goal
  if gTy != .bool then
    .error s!"Thm.arithDecide: goal is not Bool: {goal.render}"
  else do
    for h in hyps do
      let hTy <- holTermWellTyped none h
      if hTy != .bool then
        throw "Thm.arithDecide: hypothesis is not Bool"
    let _ <- checkConsistentVarTypes 1024 (goal :: hyps)
    if refuteFormulaList 64 (hyps ++ [.not goal]) ArithFacts.empty then
      .ok (Thm.mk hyps goal)
    else
      .error s!"arith failed to discharge goal: {goal.render}"

/-!
### Derived LCF Tactics (built strictly ON TOP of the primitive rules above — NEVER call `Thm.mk`!)
-/

/-- Discharge any extra hypotheses in `th` (e.g. from unfolding a `requires`-guarded recursive
    definition) using `curHyps` via `Thm.arithDecide` + `Thm.impIntro` + `Thm.mp`. -/
def dischargeExtraHyps (curHyps : List HolTerm) (th : Thm) : Except String Thm :=
  th.hyps.foldlM (fun curTh h =>
    if curHyps.any (fun ch => alphaEq 1024 ch h) then .ok curTh
    else do
      let thH <- Thm.arithDecide curHyps h
      let thImp <- Thm.impIntro h curTh
      Thm.mp thImp thH) th

/-- Unfold all top-level calls to `fnNames` inside `t`, returning `(t', Thm : Γ ⊢ t = t')`. -/
def unfoldTermWithProof (fuel : Nat) (thy : HolTheory) (fnNames : List String) (t : HolTerm) :
    Except String (HolTerm × Thm) :=
  match fuel with
  | 0 => do
    let th <- Thm.refl t
    return (t, th)
  | fuel' + 1 =>
    let rec collectAppSpine (cur : HolTerm) (acc : List HolTerm) : HolTerm × List HolTerm :=
      match cur with
      | .app f a => collectAppSpine f (a :: acc)
      | head => (head, acc)
    let (head, args) := collectAppSpine t []
    match head with
    | .const fn _ =>
      if fnNames.contains fn then
        match thy.findDef fn with
        | some defn =>
          if args.length == defn.params.length then do
            let th0 <- Thm.refl t
            let (tArgs, thArgs, args') <-
              (List.range args.length).foldlM
                (fun (acc : HolTerm × Thm × List HolTerm) idx =>
                  let (curT, curTh, curArgs) := acc
                  match curArgs[idx]? with
                  | none => pure acc
                  | some a => do
                    let (a', thA) <- unfoldTermWithProof fuel' thy fnNames a
                    let nextArgs := curArgs.set idx a'
                    let nextT := HolTerm.mkAppChain head nextArgs
                    let thStep <- Thm.rewriteTerm thA curT nextT
                    let thComb <- Thm.trans curTh thStep
                    pure (nextT, thComb, nextArgs))
                (t, th0, args)
            let thDef <- Thm.defUnfold thy fn args'
            let thAll <- Thm.trans thArgs thDef
            match thDef.concl with
            | .eq _ rhs => return (rhs, thAll)
            | _ => return (tArgs, thArgs)
          else do let th <- Thm.refl t; return (t, th)
        | none => do let th <- Thm.refl t; return (t, th)
      else do
        let th0 <- Thm.refl t
        let (tArgs, thArgs, _) <-
          (List.range args.length).foldlM
            (fun (acc : HolTerm × Thm × List HolTerm) idx =>
              let (curT, curTh, curArgs) := acc
              match curArgs[idx]? with
              | none => pure acc
              | some a => do
                let (a', thA) <- unfoldTermWithProof fuel' thy fnNames a
                let nextArgs := curArgs.set idx a'
                let nextT := HolTerm.mkAppChain head nextArgs
                let thStep <- Thm.rewriteTerm thA curT nextT
                let thComb <- Thm.trans curTh thStep
                pure (nextT, thComb, nextArgs))
            (t, th0, args)
        return (tArgs, thArgs)
    | _ =>
      let rewriteSub (tCur : HolTerm) (sub : HolTerm) (rebuild : HolTerm -> HolTerm) :
          Except String (HolTerm × Thm) := do
        let (sub', thSub) <- unfoldTermWithProof fuel' thy fnNames sub
        let tNext := rebuild sub'
        let thEq <- Thm.rewriteTerm thSub tCur tNext
        return (tNext, thEq)
      match t with
      | .eq l r => do
        let (t1, th1) <- rewriteSub t l (fun x => .eq x r)
        match t1 with
        | .eq l' _ =>
          let (t2, th2) <- rewriteSub t1 r (fun y => .eq l' y)
          let thAll <- Thm.trans th1 th2
          return (t2, thAll)
        | _ => return (t1, th1)
      | .and l r => do
        let (t1, th1) <- rewriteSub t l (fun x => .and x r)
        match t1 with
        | .and l' _ =>
          let (t2, th2) <- rewriteSub t1 r (fun y => .and l' y)
          let thAll <- Thm.trans th1 th2
          return (t2, thAll)
        | _ => return (t1, th1)
      | .or l r => do
        let (t1, th1) <- rewriteSub t l (fun x => .or x r)
        match t1 with
        | .or l' _ =>
          let (t2, th2) <- rewriteSub t1 r (fun y => .or l' y)
          let thAll <- Thm.trans th1 th2
          return (t2, thAll)
        | _ => return (t1, th1)
      | .imp l r => do
        let (t1, th1) <- rewriteSub t l (fun x => .imp x r)
        match t1 with
        | .imp l' _ =>
          let (t2, th2) <- rewriteSub t1 r (fun y => .imp l' y)
          let thAll <- Thm.trans th1 th2
          return (t2, thAll)
        | _ => return (t1, th1)
      | .add l r => do
        let (t1, th1) <- rewriteSub t l (fun x => .add x r)
        match t1 with
        | .add l' _ =>
          let (t2, th2) <- rewriteSub t1 r (fun y => .add l' y)
          let thAll <- Thm.trans th1 th2
          return (t2, thAll)
        | _ => return (t1, th1)
      | .sub l r => do
        let (t1, th1) <- rewriteSub t l (fun x => .sub x r)
        match t1 with
        | .sub l' _ =>
          let (t2, th2) <- rewriteSub t1 r (fun y => .sub l' y)
          let thAll <- Thm.trans th1 th2
          return (t2, thAll)
        | _ => return (t1, th1)
      | .mul l r => do
        let (t1, th1) <- rewriteSub t l (fun x => .mul x r)
        match t1 with
        | .mul l' _ =>
          let (t2, th2) <- rewriteSub t1 r (fun y => .mul l' y)
          let thAll <- Thm.trans th1 th2
          return (t2, thAll)
        | _ => return (t1, th1)
      | .ediv l r => do
        let (t1, th1) <- rewriteSub t l (fun x => .ediv x r)
        match t1 with
        | .ediv l' _ =>
          let (t2, th2) <- rewriteSub t1 r (fun y => .ediv l' y)
          let thAll <- Thm.trans th1 th2
          return (t2, thAll)
        | _ => return (t1, th1)
      | .emod l r => do
        let (t1, th1) <- rewriteSub t l (fun x => .emod x r)
        match t1 with
        | .emod l' _ =>
          let (t2, th2) <- rewriteSub t1 r (fun y => .emod l' y)
          let thAll <- Thm.trans th1 th2
          return (t2, thAll)
        | _ => return (t1, th1)
      | .app l r => do
        let (t1, th1) <- rewriteSub t l (fun x => .app x r)
        match t1 with
        | .app l' _ =>
          let (t2, th2) <- rewriteSub t1 r (fun y => .app l' y)
          let thAll <- Thm.trans th1 th2
          return (t2, thAll)
        | _ => return (t1, th1)
      | .lt l r => do
        let (t1, th1) <- rewriteSub t l (fun x => .lt x r)
        match t1 with
        | .lt l' _ =>
          let (t2, th2) <- rewriteSub t1 r (fun y => .lt l' y)
          let thAll <- Thm.trans th1 th2
          return (t2, thAll)
        | _ => return (t1, th1)
      | .le l r => do
        let (t1, th1) <- rewriteSub t l (fun x => .le x r)
        match t1 with
        | .le l' _ =>
          let (t2, th2) <- rewriteSub t1 r (fun y => .le l' y)
          let thAll <- Thm.trans th1 th2
          return (t2, thAll)
        | _ => return (t1, th1)
      | .not p => rewriteSub t p HolTerm.not
      | .neg p => rewriteSub t p HolTerm.neg
      | .ite c a b => do
        let (t1, th1) <- rewriteSub t c (fun x => .ite x a b)
        match t1 with
        | .ite c' _ _ =>
          let (t2, th2) <- rewriteSub t1 a (fun x => .ite c' x b)
          match t2 with
          | .ite c'' a' _ =>
            let (t3, th3) <- rewriteSub t2 b (fun x => .ite c'' a' x)
            let th12 <- Thm.trans th1 th2
            let thAll <- Thm.trans th12 th3
            return (t3, thAll)
          | _ => return (t2, th2)
        | _ => return (t1, th1)
      | .matchCtor s adt arms ty =>
        rewriteSub t s (fun x => .matchCtor x adt arms ty)
      | .ctorApp adt cn cargs ty => do
        let th0 <- Thm.refl t
        let (finT, finTh, _) <-
          (List.range cargs.length).foldlM
            (fun (acc : HolTerm × Thm × List HolTerm) idx =>
              let (curT, curTh, curArgs) := acc
              match curArgs[idx]? with
              | none => pure acc
              | some a => do
                let (a', thA) <- unfoldTermWithProof fuel' thy fnNames a
                let nextArgs := curArgs.set idx a'
                let nextT := HolTerm.ctorApp adt cn nextArgs ty
                let thStep <- Thm.rewriteTerm thA curT nextT
                let thComb <- Thm.trans curTh thStep
                pure (nextT, thComb, nextArgs))
            (t, th0, cargs)
        return (finT, finTh)
      | _ => do
        let th <- Thm.refl t
        return (t, th)

/-- Reduce `matchCtor` on concrete constructors (reducing scrutinees first!), `ite` on
    `True`/`False` (reducing conditions first!), and beta redexes, producing a verified
    equality proof `[] ⊢ t = t'`. -/
def reduceTermWithProof (fuel : Nat) (thy : HolTheory) (t : HolTerm) :
    Except String (HolTerm × Thm) :=
  match fuel with
  | 0 => do let th <- Thm.refl t; return (t, th)
  | fuel' + 1 =>
    let redBin (l r : HolTerm) (mk : HolTerm -> HolTerm -> HolTerm) : Except String (HolTerm × Thm) := do
      let (l', thL) <- reduceTermWithProof fuel' thy l
      let t1 := mk l' r
      let th1 <- Thm.rewriteTerm thL t t1
      let (r', thR) <- reduceTermWithProof fuel' thy r
      let t2 := mk l' r'
      let th2 <- Thm.rewriteTerm thR t1 t2
      let thAll <- Thm.trans th1 th2
      return (t2, thAll)
    let redUn (a : HolTerm) (mk : HolTerm -> HolTerm) : Except String (HolTerm × Thm) := do
      let (a', thA) <- reduceTermWithProof fuel' thy a
      let t1 := mk a'
      let th1 <- Thm.rewriteTerm thA t t1
      return (t1, th1)
    match t with
    | .matchCtor s adt arms ty => do
      let (s', thS) <- reduceTermWithProof fuel' thy s
      let t1 := HolTerm.matchCtor s' adt arms ty
      let th1 <- Thm.rewriteTerm thS t t1
      match s' with
      | .ctorApp _ _ _ _ => do
        let thM <- Thm.matchReduce thy t1
        let th1M <- Thm.trans th1 thM
        match thM.concl with
        | .eq _ rhs =>
          let (rhs', th2) <- reduceTermWithProof fuel' thy rhs
          let thAll <- Thm.trans th1M th2
          return (rhs', thAll)
        | _ => return (t1, th1M)
      | _ => return (t1, th1)
    | .ite c onT onF => do
      let (c', thC) <- reduceTermWithProof fuel' thy c
      let t1 := HolTerm.ite c' onT onF
      let th1 <- Thm.rewriteTerm thC t t1
      match c' with
      | .boolLit true => do
        let thI <- Thm.iteTrue onT onF
        let th1I <- Thm.trans th1 thI
        let (onT', th2) <- reduceTermWithProof fuel' thy onT
        let thAll <- Thm.trans th1I th2
        return (onT', thAll)
      | .boolLit false => do
        let thI <- Thm.iteFalse onT onF
        let th1I <- Thm.trans th1 thI
        let (onF', th2) <- reduceTermWithProof fuel' thy onF
        let thAll <- Thm.trans th1I th2
        return (onF', thAll)
      | _ => do
        let (onT', thT) <- reduceTermWithProof fuel' thy onT
        let t2 := HolTerm.ite c' onT' onF
        let th2 <- Thm.rewriteTerm thT t1 t2
        let (onF', thF) <- reduceTermWithProof fuel' thy onF
        let t3 := HolTerm.ite c' onT' onF'
        let th3 <- Thm.rewriteTerm thF t2 t3
        let th12 <- Thm.trans th1 th2
        let thAll <- Thm.trans th12 th3
        return (t3, thAll)
    | .app f a => do
      let (f', thF) <- reduceTermWithProof fuel' thy f
      let t1 := HolTerm.app f' a
      let th1 <- Thm.rewriteTerm thF t t1
      let (a', thA) <- reduceTermWithProof fuel' thy a
      let t2 := HolTerm.app f' a'
      let th2 <- Thm.rewriteTerm thA t1 t2
      let th12 <- Thm.trans th1 th2
      match f' with
      | .lam v vty b => do
        let thB <- Thm.beta v vty b a'
        let th12B <- Thm.trans th12 thB
        match thB.concl with
        | .eq _ rhs =>
          let (rhs', th3) <- reduceTermWithProof fuel' thy rhs
          let thAll <- Thm.trans th12B th3
          return (rhs', thAll)
        | _ => return (t2, th12B)
      | _ => return (t2, th12)
    | .eq l r => redBin l r HolTerm.eq
    | .and l r => redBin l r HolTerm.and
    | .or l r => redBin l r HolTerm.or
    | .imp l r => redBin l r HolTerm.imp
    | .add l r => redBin l r HolTerm.add
    | .sub l r => redBin l r HolTerm.sub
    | .mul l r => redBin l r HolTerm.mul
    | .ediv l r => redBin l r HolTerm.ediv
    | .emod l r => redBin l r HolTerm.emod
    | .lt l r => redBin l r HolTerm.lt
    | .le l r => redBin l r HolTerm.le
    | .not a => redUn a HolTerm.not
    | .neg a => redUn a HolTerm.neg
    | .ctorApp adt cn cargs ty => do
      let th0 <- Thm.refl t
      let (finT, finTh, _) <-
        (List.range cargs.length).foldlM
          (fun (acc : HolTerm × Thm × List HolTerm) idx =>
            let (curT, curTh, curArgs) := acc
            match curArgs[idx]? with
            | none => pure acc
            | some a => do
              let (a', thA) <- reduceTermWithProof fuel' thy a
              let nextArgs := curArgs.set idx a'
              let nextT := HolTerm.ctorApp adt cn nextArgs ty
              let thStep <- Thm.rewriteTerm thA curT nextT
              let thComb <- Thm.trans curTh thStep
              pure (nextT, thComb, nextArgs))
          (t, th0, cargs)
      return (finT, finTh)
    | _ => do
      let th <- Thm.refl t
      return (t, th)

/-- Derived LCF `arith` tactic: peels leading `forall`s (with capture-avoiding fresh rename) and
    `imp`s via `Thm.forallIntro` / `Thm.impIntro`, then closes the quantifier-free body with
    `Thm.arithDecide`. -/
def tacticArith (hyps : List HolTerm) (goal : HolTerm) : Except String Thm :=
  let rec solve (fuel : Nat) (curHyps : List HolTerm) (curGoal : HolTerm) : Except String Thm :=
    match fuel with
    | 0 => .error "tacticArith fuel exhausted"
    | fuel' + 1 =>
      match curGoal with
      | .forall v vty body => do
        let hypFvs <- curHyps.foldlM (fun acc h => do .ok (acc ++ (<- freeVarNamesChecked 1024 h))) []
        let (v', body') <-
          if hypFvs.contains v then do
            let bfvs <- freeVarNamesChecked 1024 body
            let fresh := freshAvoid v (hypFvs ++ bfvs)
            let b' <- substTermChecked 1024 v (.var fresh vty) body
            .ok (fresh, b')
          else .ok (v, body)
        let thBody <- solve fuel' curHyps body'
        Thm.forallIntro v' vty thBody
      | .imp p q => do
        let thQ <- solve fuel' (curHyps ++ [p]) q
        Thm.impIntro p thQ
      | _ => Thm.arithDecide curHyps curGoal
  solve 64 hyps goal

/-- Derived LCF simplifier: unfolds `fnNames`, reduces `match`/`ite`/`beta`, rewrites with
    equality hypotheses in `hyps`, discharges guarded unfold preconditions via `curHyps`,
    and finishes with `refl` or `arithDecide`. -/
def tacticSimp (thy : HolTheory) (fnNames : List String) (hyps : List HolTerm) (goal : HolTerm) :
    Except String Thm := do
  let rec solve (fuel : Nat) (curHyps : List HolTerm) (curGoal : HolTerm) : Except String Thm :=
    match fuel with
    | 0 => .error "tacticSimp fuel exhausted"
    | fuel' + 1 =>
      match curGoal with
      | .forall v vty body => do
        let hypFvs <- curHyps.foldlM (fun acc h => do .ok (acc ++ (<- freeVarNamesChecked 1024 h))) []
        let (v', body') <-
          if hypFvs.contains v then do
            let bfvs <- freeVarNamesChecked 1024 body
            let fresh := freshAvoid v (hypFvs ++ bfvs)
            let b' <- substTermChecked 1024 v (.var fresh vty) body
            .ok (fresh, b')
          else .ok (v, body)
        let thBody <- solve fuel' curHyps body'
        Thm.forallIntro v' vty thBody
      | .imp p q => do
        let thQ <- solve fuel' (curHyps ++ [p]) q
        Thm.impIntro p thQ
      | _ => do
        let rec unfoldRounds (rounds : Nat) (cur : HolTerm) (thAcc : Thm) : Except String (HolTerm × Thm) :=
          match rounds with
          | 0 => .ok (cur, thAcc)
          | r' + 1 => do
            let (u1, thU) <- unfoldTermWithProof 32 thy fnNames cur
            let (u2, thR) <- reduceTermWithProof 32 thy u1
            let thStep <- Thm.trans thU thR
            let thNext <- Thm.trans thAcc thStep
            if alphaEq 1024 u2 cur then .ok (u2, thNext)
            else unfoldRounds r' u2 thNext
        let thInit <- Thm.refl curGoal
        let (g2, thEq12) <- unfoldRounds (if fnNames.isEmpty then 1 else 6) curGoal thInit
        let (g3, thEqAll) <-
          curHyps.foldlM (fun (acc : HolTerm × Thm) h =>
            match h with
            | .eq lhs rhs =>
              let rec rwTerm (rf : Nat) (tm : HolTerm) : HolTerm :=
                match rf with
                | 0 => tm
                | rf' + 1 =>
                  if alphaEq 1024 tm lhs then rhs
                  else
                    match tm with
                    | .eq a b => .eq (rwTerm rf' a) (rwTerm rf' b)
                    | .and a b => .and (rwTerm rf' a) (rwTerm rf' b)
                    | .or a b => .or (rwTerm rf' a) (rwTerm rf' b)
                    | .imp a b => .imp (rwTerm rf' a) (rwTerm rf' b)
                    | .not a => .not (rwTerm rf' a)
                    | .neg a => .neg (rwTerm rf' a)
                    | .app f a => .app (rwTerm rf' f) (rwTerm rf' a)
                    | .add a b => .add (rwTerm rf' a) (rwTerm rf' b)
                    | .sub a b => .sub (rwTerm rf' a) (rwTerm rf' b)
                    | .mul a b => .mul (rwTerm rf' a) (rwTerm rf' b)
                    | .ediv a b => .ediv (rwTerm rf' a) (rwTerm rf' b)
                    | .emod a b => .emod (rwTerm rf' a) (rwTerm rf' b)
                    | .lt a b => .lt (rwTerm rf' a) (rwTerm rf' b)
                    | .le a b => .le (rwTerm rf' a) (rwTerm rf' b)
                    | .ite c a b => .ite (rwTerm rf' c) (rwTerm rf' a) (rwTerm rf' b)
                    | .matchCtor s adt arms ty => .matchCtor (rwTerm rf' s) adt arms ty
                    | .ctorApp adt cn as ty => .ctorApp adt cn (as.map (rwTerm rf')) ty
                    | other => other
              let nextG := rwTerm 32 acc.1
              if alphaEq 1024 nextG acc.1 then pure acc
              else do
                let thH <- Thm.assume h
                let thRw <- Thm.rewriteTerm thH acc.1 nextG
                let thComb <- Thm.trans acc.2 thRw
                pure (nextG, thComb)
            | _ => pure acc) (g2, thEq12)
        let (g4, thRed2) <- reduceTermWithProof 32 thy g3
        let thFwd <- Thm.trans thEqAll thRed2
        let thBack <- Thm.sym thFwd
        let thG4 <-
          match g4 with
          | .eq l r =>
            if alphaEq 1024 l r then Thm.refl l
            else Thm.arithDecide curHyps g4
          | _ =>
            match curHyps.find? (fun h => alphaEq 1024 h g4) with
            | some h => Thm.assume h
            | none => Thm.arithDecide curHyps g4
        let thRaw <- Thm.eqMp thBack thG4
        dischargeExtraHyps curHyps thRaw
  solve 64 hyps goal

/-- Derived LCF `auto` tactic: tries `tacticSimp`, then peels quantifiers/implications (with
    capture-avoiding rename) and splits conjunctions. -/
def tacticAuto (thy : HolTheory) (fnNames : List String) (hyps : List HolTerm) (goal : HolTerm) :
    Except String Thm :=
  match tacticSimp thy fnNames hyps goal with
  | .ok th => .ok th
  | .error err1 =>
    let rec splitSolve (fuel : Nat) (curHyps : List HolTerm) (curGoal : HolTerm) : Except String Thm :=
      match fuel with
      | 0 => .error err1
      | fuel' + 1 =>
        match curGoal with
        | .forall v vty body => do
          let hypFvs <- curHyps.foldlM (fun acc h => do .ok (acc ++ (<- freeVarNamesChecked 1024 h))) []
          let (v', body') <-
            if hypFvs.contains v then do
              let bfvs <- freeVarNamesChecked 1024 body
              let fresh := freshAvoid v (hypFvs ++ bfvs)
              let b' <- substTermChecked 1024 v (.var fresh vty) body
              .ok (fresh, b')
            else .ok (v, body)
          let thB <- splitSolve fuel' curHyps body'
          Thm.forallIntro v' vty thB
        | .imp p q => do
          let thQ <- splitSolve fuel' (curHyps ++ [p]) q
          Thm.impIntro p thQ
        | .and p q => do
          let thP <- splitSolve fuel' curHyps p
          let thQ <- splitSolve fuel' curHyps q
          Thm.conjIntro thP thQ
        | _ =>
          match tacticSimp thy fnNames curHyps curGoal with
          | .ok th => .ok th
          | .error e => .error e
    splitSolve 32 hyps goal

end Xylem.Core
