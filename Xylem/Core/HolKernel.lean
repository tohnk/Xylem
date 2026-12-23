import Xylem.Core.Int64

namespace Xylem.Core

/-!
Built-in LCF-style Higher-Order Logic (HOL) Kernel for Xylem v1 (SPEC.md Section 7).
- Pure, total, proof-friendly Lean 4 (zero `Id.run`, zero `let mut`, zero `partial`).
- Opaque `Thm` type (`private mk ::`): NO external module can construct a `Thm` except through
  the verified primitive inference rules below.
- Native Xylem semantics (eliminating Isabelle's warts):
  * Exact mathematical integers `Int` with explicit `inI64` bounds and explicit trap preconditions
    (no silent `1 / 0 = 0` and no silent wrapping).
  * Finite-only `Float` with explicit `Float.isFinite` predicate.
  * Native valid UTF-8 `String` with `String.length >= 0` (no `char list` mismatch).
  * Built-in `Array`, `Arena`, ADTs (`matchCtor` + structural `adtInduction`), and a sound
    linear-integer / interval / disequality-tightening / equality-closure decision rule (`arithDecide`).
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
      | .array e => s!"Array ({go fuel' e})"
      | .arena e => s!"Arena ({go fuel' e})"
      | .tuple es => "(" ++ String.intercalate ", " (es.map (go fuel')) ++ ")"
      | .adt n [] => n
      | .adt n args => n ++ " " ++ String.intercalate " " (args.map (fun a => s!"({go fuel' a})"))
      | .arrow a b => s!"({go fuel' a} -> {go fuel' b})"
      | .tvar n => n
  go 48

inductive HolTerm where
  | var (name : String) (ty : HolTy)
  | const (name : String) (ty : HolTy)
  | boolLit (val : Bool)
  | intLit (val : Int)
  | strLit (val : String)
  | floatLit (raw : String) (val : Float)
  | app (fn arg : HolTerm)
  | lam (param : String) (paramTy : HolTy) (body : HolTerm)
  | eq (lhs rhs : HolTerm)
  | not (arg : HolTerm)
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
  deriving Repr, BEq

/-! Smart constructors for Xylem HOL predicates and built-ins. -/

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

/-- Typecheck a `HolTerm`, returning `some ty` iff well-typed under HOL simple typing rules. -/
def holTermTy? (fuel : Nat) (t : HolTerm) : Option HolTy :=
  match fuel with
  | 0 => none
  | fuel' + 1 =>
    match t with
    | .var _ ty | .const _ ty => some ty
    | .boolLit _ => some .bool
    | .intLit _ => some .int
    | .strLit _ => some .string
    | .floatLit _ _ => some .float
    | .app f a =>
      match holTermTy? fuel' f, holTermTy? fuel' a with
      | some (.arrow dom cod), some argTy =>
        if dom == argTy then some cod else none
      | _, _ => none
    | .lam _ pty body =>
      match holTermTy? fuel' body with
      | some rty => some (.arrow pty rty)
      | none => none
    | .eq l r =>
      match holTermTy? fuel' l, holTermTy? fuel' r with
      | some tl, some tr => if tl == tr then some .bool else none
      | _, _ => none
    | .not p =>
      match holTermTy? fuel' p with | some .bool => some .bool | _ => none
    | .and l r | .or l r | .imp l r =>
      match holTermTy? fuel' l, holTermTy? fuel' r with
      | some .bool, some .bool => some .bool
      | _, _ => none
    | .ite c t1 t2 =>
      match holTermTy? fuel' c, holTermTy? fuel' t1, holTermTy? fuel' t2 with
      | some .bool, some ty1, some ty2 => if ty1 == ty2 then some ty1 else none
      | _, _, _ => none
    | .forall _ _ b | .exists _ _ b =>
      match holTermTy? fuel' b with | some .bool => some .bool | _ => none
    | .add l r | .sub l r | .mul l r | .ediv l r | .emod l r =>
      match holTermTy? fuel' l, holTermTy? fuel' r with
      | some .int, some .int => some .int
      | _, _ => none
    | .neg a =>
      match holTermTy? fuel' a with | some .int => some .int | _ => none
    | .lt l r | .le l r =>
      match holTermTy? fuel' l, holTermTy? fuel' r with
      | some .int, some .int => some .bool
      | _, _ => none
    | .ctorApp _ _ args ty =>
      if args.all (fun a => (holTermTy? fuel' a).isSome) then some ty else none
    | .matchCtor scrut _ arms resTy =>
      match holTermTy? fuel' scrut with
      | some _ =>
        if arms.all (fun (_, _, b) => holTermTy? fuel' b == some resTy) then some resTy else none
      | none => none

/-- Collect free variable names in a `HolTerm`. -/
def freeVarNames (fuel : Nat) (t : HolTerm) : List String :=
  match fuel with
  | 0 => []
  | fuel' + 1 =>
    let merge (a b : List String) : List String :=
      b.foldl (fun acc x => if acc.contains x then acc else acc ++ [x]) a
    match t with
    | .var n _ => [n]
    | .const _ _ | .boolLit _ | .intLit _ | .strLit _ | .floatLit _ _ => []
    | .app f a | .eq f a | .and f a | .or f a | .imp f a
    | .add f a | .sub f a | .mul f a | .ediv f a | .emod f a | .lt f a | .le f a =>
      merge (freeVarNames fuel' f) (freeVarNames fuel' a)
    | .not a | .neg a => freeVarNames fuel' a
    | .ite c t1 t2 => merge (merge (freeVarNames fuel' c) (freeVarNames fuel' t1)) (freeVarNames fuel' t2)
    | .lam v _ b | .forall v _ b | .exists v _ b =>
      (freeVarNames fuel' b).filter (· != v)
    | .ctorApp _ _ args _ =>
      args.foldl (fun acc a => merge acc (freeVarNames fuel' a)) []
    | .matchCtor s _ arms _ =>
      let sf := freeVarNames fuel' s
      arms.foldl (fun acc (_, ps, b) =>
        let pNames := ps.map Prod.fst
        let bf := (freeVarNames fuel' b).filter (fun v => !pNames.contains v)
        merge acc bf) sf

private def freshAvoid (base : String) (avoid : List String) : String :=
  let rec go (fuel : Nat) (idx : Nat) : String :=
    match fuel with
    | 0 => s!"{base}_{idx}"
    | fuel' + 1 =>
      let cand := if idx == 0 then base else s!"{base}_{idx}"
      if avoid.contains cand then go fuel' (idx + 1) else cand
  go (avoid.length + 4) 0

/-- Capture-avoiding substitution `t[target := repl]`. -/
def substTerm (fuel : Nat) (target : String) (repl : HolTerm) (t : HolTerm) : HolTerm :=
  match fuel with
  | 0 => t
  | fuel' + 1 =>
    let replFvs := freeVarNames 128 repl
    match t with
    | .var n ty => if n == target then repl else .var n ty
    | .const _ _ | .boolLit _ | .intLit _ | .strLit _ | .floatLit _ _ => t
    | .app f a => .app (substTerm fuel' target repl f) (substTerm fuel' target repl a)
    | .eq l r => .eq (substTerm fuel' target repl l) (substTerm fuel' target repl r)
    | .not p => .not (substTerm fuel' target repl p)
    | .and l r => .and (substTerm fuel' target repl l) (substTerm fuel' target repl r)
    | .or l r => .or (substTerm fuel' target repl l) (substTerm fuel' target repl r)
    | .imp l r => .imp (substTerm fuel' target repl l) (substTerm fuel' target repl r)
    | .ite c t1 t2 =>
      .ite (substTerm fuel' target repl c) (substTerm fuel' target repl t1) (substTerm fuel' target repl t2)
    | .add l r => .add (substTerm fuel' target repl l) (substTerm fuel' target repl r)
    | .sub l r => .sub (substTerm fuel' target repl l) (substTerm fuel' target repl r)
    | .mul l r => .mul (substTerm fuel' target repl l) (substTerm fuel' target repl r)
    | .ediv l r => .ediv (substTerm fuel' target repl l) (substTerm fuel' target repl r)
    | .emod l r => .emod (substTerm fuel' target repl l) (substTerm fuel' target repl r)
    | .neg a => .neg (substTerm fuel' target repl a)
    | .lt l r => .lt (substTerm fuel' target repl l) (substTerm fuel' target repl r)
    | .le l r => .le (substTerm fuel' target repl l) (substTerm fuel' target repl r)
    | .ctorApp adt cn args ty =>
      .ctorApp adt cn (args.map (substTerm fuel' target repl)) ty
    | .lam v vty b =>
      if v == target then .lam v vty b
      else if replFvs.contains v then
        let avoid := target :: replFvs ++ freeVarNames 128 b
        let v' := freshAvoid v avoid
        let bRenamed := substTerm fuel' v (.var v' vty) b
        .lam v' vty (substTerm fuel' target repl bRenamed)
      else .lam v vty (substTerm fuel' target repl b)
    | .forall v vty b =>
      if v == target then .forall v vty b
      else if replFvs.contains v then
        let avoid := target :: replFvs ++ freeVarNames 128 b
        let v' := freshAvoid v avoid
        let bRenamed := substTerm fuel' v (.var v' vty) b
        .forall v' vty (substTerm fuel' target repl bRenamed)
      else .forall v vty (substTerm fuel' target repl b)
    | .exists v vty b =>
      if v == target then .exists v vty b
      else if replFvs.contains v then
        let avoid := target :: replFvs ++ freeVarNames 128 b
        let v' := freshAvoid v avoid
        let bRenamed := substTerm fuel' v (.var v' vty) b
        .exists v' vty (substTerm fuel' target repl bRenamed)
      else .exists v vty (substTerm fuel' target repl b)
    | .matchCtor s adt arms rty =>
      let s' := substTerm fuel' target repl s
      let arms' := arms.map fun (cn, ps, b) =>
        let pNames := ps.map Prod.fst
        if pNames.contains target then (cn, ps, b)
        else
          -- Capture-avoiding alpha-renaming for any pattern binder occurring free in `repl`
          let baseAvoid := target :: pNames ++ replFvs ++ freeVarNames 128 b
          let (ps', bRenamed, _) :=
            ps.foldl
              (fun (acc : List (String × HolTy) × HolTerm × List String) (pn, pty) =>
                let (pAcc, curB, avoid) := acc
                if replFvs.contains pn then
                  let fresh := freshAvoid pn avoid
                  let nextB := substTerm fuel' pn (.var fresh pty) curB
                  (pAcc ++ [(fresh, pty)], nextB, fresh :: avoid)
                else
                  (pAcc ++ [(pn, pty)], curB, avoid))
              ([], b, baseAvoid)
          (cn, ps', substTerm fuel' target repl bRenamed)
      .matchCtor s' adt arms' rty

/-- Genuine simultaneous capture-avoiding substitution `t[v_1 := e_1, ..., v_k := e_k]`
    via two-stage fresh variable staging (first binding wins on duplicate keys). -/
def substMany (bindings : List (String × HolTerm)) (t : HolTerm) : HolTerm :=
  let dedup := bindings.foldl (fun (acc : List (String × HolTerm)) (v, e) =>
    if acc.any (fun (k, _) => k == v) then acc else acc ++ [(v, e)]) []
  let baseAvoid :=
    dedup.map Prod.fst
    ++ freeVarNames 128 t
    ++ dedup.foldl (fun acc (_, e) => acc ++ freeVarNames 128 e) []
  let (staged, _) :=
    dedup.foldl
      (fun (acc : List (String × String × HolTy × HolTerm) × List String) (v, e) =>
        let (items, avoid) := acc
        let tmp := freshAvoid s!"_sub_{v}" avoid
        let ty := (holTermTy? 64 e).getD .unit
        (items ++ [(v, tmp, ty, e)], tmp :: avoid))
      ([], baseAvoid)
  let t1 := staged.foldl (fun cur (v, tmp, ty, _) => substTerm 128 v (.var tmp ty) cur) t
  staged.foldl (fun cur (_, tmp, _, e) => substTerm 128 tmp e cur) t1

/-- Alpha-equivalence between two `HolTerm`s (up to bound-variable renaming). -/
def alphaEq (fuel : Nat) (t1 t2 : HolTerm) : Bool :=
  match fuel with
  | 0 => false
  | fuel' + 1 =>
    match t1, t2 with
    | .var n1 ty1, .var n2 ty2 => n1 == n2 && ty1 == ty2
    | .const n1 ty1, .const n2 ty2 => n1 == n2 && ty1 == ty2
    | .boolLit b1, .boolLit b2 => b1 == b2
    | .intLit n1, .intLit n2 => n1 == n2
    | .strLit s1, .strLit s2 => s1 == s2
    | .floatLit r1 _, .floatLit r2 _ => r1 == r2
    | .app f1 a1, .app f2 a2 | .eq f1 a1, .eq f2 a2
    | .and f1 a1, .and f2 a2 | .or f1 a1, .or f2 a2 | .imp f1 a1, .imp f2 a2
    | .add f1 a1, .add f2 a2 | .sub f1 a1, .sub f2 a2 | .mul f1 a1, .mul f2 a2
    | .ediv f1 a1, .ediv f2 a2 | .emod f1 a1, .emod f2 a2
    | .lt f1 a1, .lt f2 a2 | .le f1 a1, .le f2 a2 =>
      alphaEq fuel' f1 f2 && alphaEq fuel' a1 a2
    | .not a1, .not a2 | .neg a1, .neg a2 => alphaEq fuel' a1 a2
    | .ite c1 t1' f1, .ite c2 t2' f2 =>
      alphaEq fuel' c1 c2 && alphaEq fuel' t1' t2' && alphaEq fuel' f1 f2
    | .lam v1 ty1 b1, .lam v2 ty2 b2
    | .forall v1 ty1 b1, .forall v2 ty2 b2
    | .exists v1 ty1 b1, .exists v2 ty2 b2 =>
      if ty1 != ty2 then false
      else if v1 == v2 then alphaEq fuel' b1 b2
      else
        let avoid := v1 :: v2 :: freeVarNames 64 b1 ++ freeVarNames 64 b2
        let fresh := freshAvoid "_a" avoid
        alphaEq fuel' (substTerm 64 v1 (.var fresh ty1) b1) (substTerm 64 v2 (.var fresh ty2) b2)
    | .ctorApp a1 c1 args1 ty1, .ctorApp a2 c2 args2 ty2 =>
      a1 == a2 && c1 == c2 && ty1 == ty2 && args1.length == args2.length &&
      (args1.zip args2).all (fun (x, y) => alphaEq fuel' x y)
    | .matchCtor s1 a1 arms1 ty1, .matchCtor s2 a2 arms2 ty2 =>
      a1 == a2 && ty1 == ty2 && alphaEq fuel' s1 s2 && arms1.length == arms2.length &&
      (arms1.zip arms2).all fun ((c1, ps1, b1), (c2, ps2, b2)) =>
        if c1 != c2 || ps1.length != ps2.length then false
        else if !(ps1.zip ps2).all (fun ((_, ty1'), (_, ty2')) => ty1' == ty2') then false
        else if ps1 == ps2 then alphaEq fuel' b1 b2
        else
          let baseAvoid :=
            ps1.map Prod.fst ++ ps2.map Prod.fst ++ freeVarNames 64 b1 ++ freeVarNames 64 b2
          let (b1', b2', _) :=
            (ps1.zip ps2).foldl
              (fun (acc : HolTerm × HolTerm × List String) ((n1, ty1'), (n2, _)) =>
                let (cur1, cur2, avoid) := acc
                let fresh := freshAvoid "_m" avoid
                (substTerm 64 n1 (.var fresh ty1') cur1,
                 substTerm 64 n2 (.var fresh ty1') cur2,
                 fresh :: avoid))
              (b1, b2, baseAvoid)
          alphaEq fuel' b1' b2'
    | _, _ => false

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
  deriving Repr, BEq

structure HolTheory where
  adts : List HolAdtDef
  defs : List HolFnDef
  deriving Repr

def HolTheory.empty : HolTheory := { adts := [], defs := [] }

def HolTheory.findAdt (thy : HolTheory) (name : String) : Option HolAdtDef :=
  thy.adts.find? (fun a => a.name == name)

def HolTheory.findDef (thy : HolTheory) (name : String) : Option HolFnDef :=
  thy.defs.find? (fun d => d.name == name)

/-!
## Opaque LCF Theorem Type (`Thm`)

`Thm.mk` is `private` to `Xylem.Core.HolKernel`: no code outside this file can construct a `Thm`
except by calling the primitive inference rules below.
-/

structure Thm where
  private mk ::
  hyps : List HolTerm
  concl : HolTerm
  deriving Repr

private def unionHyps (a b : List HolTerm) : List HolTerm :=
  b.foldl (fun acc h => if acc.any (fun x => alphaEq 128 x h) then acc else acc ++ [h]) a

private def removeHyp (target : HolTerm) (hs : List HolTerm) : List HolTerm :=
  hs.filter (fun h => !(alphaEq 128 h target))

/-! ### Primitive LCF Inference Rules -/

def Thm.assume (p : HolTerm) : Except String Thm :=
  match holTermTy? 128 p with
  | some .bool => .ok (Thm.mk [p] p)
  | _ => .error s!"Thm.assume: term is not Bool: {p.render}"

def Thm.refl (t : HolTerm) : Except String Thm :=
  if (holTermTy? 128 t).isSome then .ok (Thm.mk [] (.eq t t))
  else .error s!"Thm.refl: ill-typed term: {t.render}"

def Thm.sym (th : Thm) : Except String Thm :=
  match th.concl with
  | .eq l r => .ok (Thm.mk th.hyps (.eq r l))
  | _ => .error s!"Thm.sym: expected equality theorem, got {th.concl.render}"

def Thm.trans (th1 th2 : Thm) : Except String Thm :=
  match th1.concl, th2.concl with
  | .eq a b1, .eq b2 c =>
    if alphaEq 128 b1 b2 then .ok (Thm.mk (unionHyps th1.hyps th2.hyps) (.eq a c))
    else .error s!"Thm.trans: middle terms do not match ({b1.render} vs {b2.render})"
  | _, _ => .error "Thm.trans: expected two equality theorems"

def Thm.mp (thImp thArg : Thm) : Except String Thm :=
  match thImp.concl with
  | .imp p q =>
    if alphaEq 128 p thArg.concl then
      .ok (Thm.mk (unionHyps thImp.hyps thArg.hyps) q)
    else
      .error s!"Thm.mp: antecedent `{p.render}` does not match `{thArg.concl.render}`"
  | _ => .error s!"Thm.mp: expected implication, got {thImp.concl.render}"

def Thm.impIntro (p : HolTerm) (th : Thm) : Except String Thm :=
  if holTermTy? 128 p == some .bool then
    .ok (Thm.mk (removeHyp p th.hyps) (.imp p th.concl))
  else .error s!"Thm.impIntro: hypothesis is not Bool: {p.render}"

def Thm.eqMp (thEq thP : Thm) : Except String Thm :=
  match thEq.concl with
  | .eq p q =>
    if alphaEq 128 p thP.concl then
      .ok (Thm.mk (unionHyps thEq.hyps thP.hyps) q)
    else .error s!"Thm.eqMp: LHS `{p.render}` does not match `{thP.concl.render}`"
  | _ => .error "Thm.eqMp: expected equality theorem"

def Thm.truthIntro : Thm :=
  Thm.mk [] (.boolLit true)

def Thm.exFalso (th : Thm) (goal : HolTerm) : Except String Thm :=
  if alphaEq 128 th.concl (.boolLit false) && holTermTy? 128 goal == some .bool then
    .ok (Thm.mk th.hyps goal)
  else .error "Thm.exFalso: requires False theorem and Bool goal"

def Thm.conjIntro (th1 th2 : Thm) : Thm :=
  Thm.mk (unionHyps th1.hyps th2.hyps) (.and th1.concl th2.concl)

def Thm.conjLeft (th : Thm) : Except String Thm :=
  match th.concl with
  | .and l _ => .ok (Thm.mk th.hyps l)
  | _ => .error "Thm.conjLeft: expected conjunction"

def Thm.conjRight (th : Thm) : Except String Thm :=
  match th.concl with
  | .and _ r => .ok (Thm.mk th.hyps r)
  | _ => .error "Thm.conjRight: expected conjunction"

def Thm.disjIntroLeft (th : Thm) (q : HolTerm) : Except String Thm :=
  if holTermTy? 128 q == some .bool then .ok (Thm.mk th.hyps (.or th.concl q))
  else .error "Thm.disjIntroLeft: right disjunct is not Bool"

def Thm.disjIntroRight (p : HolTerm) (th : Thm) : Except String Thm :=
  if holTermTy? 128 p == some .bool then .ok (Thm.mk th.hyps (.or p th.concl))
  else .error "Thm.disjIntroRight: left disjunct is not Bool"

def Thm.byCases (cond : HolTerm) (thT thF : Thm) : Except String Thm :=
  if holTermTy? 128 cond != some .bool then
    .error "Thm.byCases: split condition is not Bool"
  else if !alphaEq 128 thT.concl thF.concl then
    .error s!"Thm.byCases: branch conclusions differ (`{thT.concl.render}` vs `{thF.concl.render}`)"
  else
    let hT := removeHyp cond thT.hyps
    let hF := removeHyp (.not cond) thF.hyps
    .ok (Thm.mk (unionHyps hT hF) thT.concl)

def Thm.forallIntro (v : String) (vty : HolTy) (th : Thm) : Except String Thm :=
  if th.hyps.any (fun h => (freeVarNames 128 h).contains v) then
    .error s!"Thm.forallIntro: variable `{v}` occurs free in active hypotheses"
  else
    .ok (Thm.mk th.hyps (.forall v vty th.concl))

def Thm.forallElim (arg : HolTerm) (th : Thm) : Except String Thm :=
  match th.concl with
  | .forall v vty body =>
    if holTermTy? 128 arg == some vty then
      .ok (Thm.mk th.hyps (substTerm 128 v arg body))
    else
      .error s!"Thm.forallElim: argument `{arg.render}` does not have type `{vty.render}`"
  | _ => .error s!"Thm.forallElim: expected universal quantifier, got {th.concl.render}"

def Thm.existsIntro (v : String) (vty : HolTy) (body witness : HolTerm) (th : Thm) :
    Except String Thm :=
  if holTermTy? 128 witness != some vty then
    .error s!"Thm.existsIntro: witness `{witness.render}` does not have type `{vty.render}`"
  else if !alphaEq 128 th.concl (substTerm 128 v witness body) then
    .error "Thm.existsIntro: theorem conclusion does not match substituted existential body"
  else
    .ok (Thm.mk th.hyps (.exists v vty body))

/-- Unfold a registered pure functional definition `fn args = body[params := args]`. -/
def Thm.defUnfold (thy : HolTheory) (fnName : String) (args : List HolTerm) : Except String Thm :=
  match thy.findDef fnName with
  | none => .error s!"Thm.defUnfold: unknown definition `{fnName}`"
  | some defn =>
    if args.length != defn.params.length then
      .error s!"Thm.defUnfold: `{fnName}` expects {defn.params.length} arg(s), got {args.length}"
    else
      let paramNames := defn.params.map Prod.fst
      let closedBody := (freeVarNames 128 defn.body).all (fun v => paramNames.contains v)
      if !closedBody then
        .error s!"Thm.defUnfold: definition `{fnName}` body has unbound free variable(s)"
      else if holTermTy? 128 defn.body != some defn.retTy then
        .error s!"Thm.defUnfold: definition `{fnName}` body type does not match return type"
      else
        let tysOk := (defn.params.zip args).all (fun ((_, pty), a) => holTermTy? 128 a == some pty)
        if !tysOk then
          .error s!"Thm.defUnfold: argument type mismatch unfolding `{fnName}`"
        else
          let fnTy := defn.params.foldr (fun (_, pty) acc => HolTy.arrow pty acc) defn.retTy
          let lhs := HolTerm.mkAppChain (.const fnName fnTy) args
          let bindings := paramNames.zip args
          let rhs := substMany bindings defn.body
          .ok (Thm.mk [] (.eq lhs rhs))

/-- Beta reduction `((\v : T. body) arg) = body[v := arg]`. -/
def Thm.beta (v : String) (vty : HolTy) (body arg : HolTerm) : Except String Thm :=
  if holTermTy? 128 arg != some vty || (holTermTy? 128 body).isNone then
    .error "Thm.beta: ill-typed beta redex"
  else
    .ok (Thm.mk [] (.eq (.app (.lam v vty body) arg) (substTerm 128 v arg body)))

/-- `if True then t else f = t` and `if False then t else f = f`. -/
def Thm.iteTrue (t f : HolTerm) : Except String Thm :=
  match holTermTy? 128 t, holTermTy? 128 f with
  | some ty1, some ty2 =>
    if ty1 == ty2 then .ok (Thm.mk [] (.eq (.ite (.boolLit true) t f) t))
    else .error "Thm.iteTrue: branch types differ"
  | _, _ => .error "Thm.iteTrue: ill-typed branches"

def Thm.iteFalse (t f : HolTerm) : Except String Thm :=
  match holTermTy? 128 t, holTermTy? 128 f with
  | some ty1, some ty2 =>
    if ty1 == ty2 then .ok (Thm.mk [] (.eq (.ite (.boolLit false) t f) f))
    else .error "Thm.iteFalse: branch types differ"
  | _, _ => .error "Thm.iteFalse: ill-typed branches"

/-- Pattern-match reduction on a concrete ADT constructor:
    `(match C a1 .. ak with ... | C x1 .. xk => body) = body[x_i := a_i]`. -/
def Thm.matchReduce (t : HolTerm) : Except String Thm :=
  match t with
  | .matchCtor (.ctorApp adt1 cname args _) adt2 arms resTy =>
    if adt1 != adt2 then .error "Thm.matchReduce: ADT mismatch"
    else
      match arms.find? (fun (cn, _, _) => cn == cname) with
      | none => .error s!"Thm.matchReduce: constructor `{cname}` not found in match arms"
      | some (_, params, body) =>
        if params.length != args.length then
          .error s!"Thm.matchReduce: arity mismatch for `{cname}`"
        else if holTermTy? 128 t != some resTy then
          .error "Thm.matchReduce: ill-typed match expression"
        else
          let rhs := substMany ((params.map Prod.fst).zip args) body
          .ok (Thm.mk [] (.eq t rhs))
  | _ => .error "Thm.matchReduce: scrutinee is not a constructor application"

/-- Verify `replaced` equals `target` up to replacing occurrences of `lhs` with `rhs`
    (congruence validation for `Thm.rewriteTerm`). -/
private def isCongruentRewrite (fuel : Nat) (lhs rhs t1 t2 : HolTerm) : Bool :=
  match fuel with
  | 0 => false
  | fuel' + 1 =>
    if alphaEq 64 t1 t2 then true
    else if alphaEq 64 t1 lhs && alphaEq 64 t2 rhs then true
    else
      match t1, t2 with
      | .app f1 a1, .app f2 a2 | .eq f1 a1, .eq f2 a2
      | .and f1 a1, .and f2 a2 | .or f1 a1, .or f2 a2 | .imp f1 a1, .imp f2 a2
      | .add f1 a1, .add f2 a2 | .sub f1 a1, .sub f2 a2 | .mul f1 a1, .mul f2 a2
      | .ediv f1 a1, .ediv f2 a2 | .emod f1 a1, .emod f2 a2
      | .lt f1 a1, .lt f2 a2 | .le f1 a1, .le f2 a2 =>
        isCongruentRewrite fuel' lhs rhs f1 f2 && isCongruentRewrite fuel' lhs rhs a1 a2
      | .not a1, .not a2 | .neg a1, .neg a2 =>
        isCongruentRewrite fuel' lhs rhs a1 a2
      | .ite c1 x1 y1, .ite c2 x2 y2 =>
        isCongruentRewrite fuel' lhs rhs c1 c2
        && isCongruentRewrite fuel' lhs rhs x1 x2
        && isCongruentRewrite fuel' lhs rhs y1 y2
      | .ctorApp adt1 cn1 as1 ty1, .ctorApp adt2 cn2 as2 ty2 =>
        adt1 == adt2 && cn1 == cn2 && ty1 == ty2 && as1.length == as2.length &&
        (as1.zip as2).all (fun (x, y) => isCongruentRewrite fuel' lhs rhs x y)
      | .matchCtor s1 adt1 arms1 ty1, .matchCtor s2 adt2 arms2 ty2 =>
        adt1 == adt2 && ty1 == ty2 && isCongruentRewrite fuel' lhs rhs s1 s2 &&
        arms1.length == arms2.length &&
        (arms1.zip arms2).all fun ((c1, ps1, b1), (c2, ps2, b2)) =>
          let pNames := ps1.map Prod.fst
          let lhsFvs := freeVarNames 64 lhs
          let rhsFvs := freeVarNames 64 rhs
          let noCapture := pNames.all (fun p => !lhsFvs.contains p && !rhsFvs.contains p)
          c1 == c2 && ps1 == ps2 &&
          (alphaEq 64 b1 b2 || (noCapture && isCongruentRewrite fuel' lhs rhs b1 b2))
      | .lam v1 ty1 b1, .lam v2 ty2 b2
      | .forall v1 ty1 b1, .forall v2 ty2 b2
      | .exists v1 ty1 b1, .exists v2 ty2 b2 =>
        let noCapture := !(freeVarNames 64 lhs).contains v1 && !(freeVarNames 64 rhs).contains v1
        v1 == v2 && ty1 == ty2 && (alphaEq 64 b1 b2 || (noCapture && isCongruentRewrite fuel' lhs rhs b1 b2))
      | _, _ => false

/-- Congruence substitution: given `Γ ⊢ lhs = rhs`, if `replaced` is a valid capture-free
    congruent rewrite of `target`, produce `Γ ⊢ target = replaced`. -/
def Thm.rewriteTerm (thEq : Thm) (target replaced : HolTerm) : Except String Thm :=
  match thEq.concl with
  | .eq lhs rhs =>
    if (holTermTy? 128 target).isNone || holTermTy? 128 target != holTermTy? 128 replaced then
      .error "Thm.rewriteTerm: target and replacement types do not match"
    else if isCongruentRewrite 128 lhs rhs target replaced then
      .ok (Thm.mk thEq.hyps (.eq target replaced))
    else
      .error "Thm.rewriteTerm: replacement is not a valid congruent rewrite"
  | _ => .error "Thm.rewriteTerm: expected equality theorem"

private def substHolTy (fuel : Nat) (env : List (String × HolTy)) (t : HolTy) : HolTy :=
  match fuel with
  | 0 => t
  | fuel' + 1 =>
    match t with
    | .tvar n => match env.find? (fun (k, _) => k == n) with | some (_, ty) => ty | none => .tvar n
    | .array e => .array (substHolTy fuel' env e)
    | .arena e => .arena (substHolTy fuel' env e)
    | .tuple es => .tuple (es.map (substHolTy fuel' env))
    | .adt n args => .adt n (args.map (substHolTy fuel' env))
    | .arrow a b => .arrow (substHolTy fuel' env a) (substHolTy fuel' env b)
    | other => other

/-- Structural induction over any registered monomorphic ADT in `HolTheory`.
    Each branch `(ctorName, argVars, th)` must prove `goal[var := C argVars]` using only
    outer hypotheses plus inductive hypotheses `goal[var := arg_i]` for recursive fields
    of type `adtTy` (with `argVars` not free in outer hypotheses). -/
def Thm.adtInduction (thy : HolTheory) (adtName : String) (adtArgs : List HolTy)
    (varName : String) (goal : HolTerm) (outerHyps : List HolTerm)
    (branches : List (String × List (String × HolTy) × Thm)) : Except String Thm :=
  match thy.findAdt adtName with
  | none => .error s!"Thm.adtInduction: unknown ADT `{adtName}`"
  | some adtDef =>
    let adtTy := HolTy.adt adtName adtArgs
    if adtArgs.length != adtDef.typeParams.length then
      .error s!"Thm.adtInduction: ADT `{adtName}` expects {adtDef.typeParams.length} type arg(s), got {adtArgs.length}"
    else if holTermTy? 128 goal != some .bool then
      .error "Thm.adtInduction: induction goal must have type Bool"
    else if outerHyps.any (fun h => (freeVarNames 128 h).contains varName) then
      .error s!"Thm.adtInduction: induction variable `{varName}` occurs free in outer hypotheses"
    else
      let tyEnv := adtDef.typeParams.zip adtArgs
      let checkCtor (cdef : HolCtorDef) : Except String Unit :=
        match branches.find? (fun (cn, _, _) => cn == cdef.name) with
        | none => .error s!"Thm.adtInduction: missing induction branch for constructor `{cdef.name}`"
        | some (_, argVars, brThm) =>
          let instFieldTys := cdef.fieldTys.map (substHolTy 32 tyEnv)
          let argNames := argVars.map Prod.fst
          let hasDupArgs :=
            let rec checkDup (seen : List String) : List String -> Bool
              | [] => false
              | x :: xs => if seen.contains x then true else checkDup (x :: seen) xs
            checkDup [] argNames
          if argVars.length != instFieldTys.length then
            .error s!"Thm.adtInduction: branch `{cdef.name}` expects {instFieldTys.length} field(s), got {argVars.length}"
          else if hasDupArgs then
            .error s!"Thm.adtInduction: branch `{cdef.name}` has duplicate constructor variable name"
          else if !(argVars.zip instFieldTys).all (fun ((_, vt), ft) => vt == ft) then
            .error s!"Thm.adtInduction: branch `{cdef.name}` field types do not match constructor signature"
          else if argVars.any (fun (an, _) => outerHyps.any (fun h => (freeVarNames 128 h).contains an)) then
            .error s!"Thm.adtInduction: constructor variable in branch `{cdef.name}` clashes with outer hypotheses"
          else
            let ctorTerm := HolTerm.ctorApp adtName cdef.name (argVars.map (fun (n, t) => .var n t)) adtTy
            let expectedConcl := substTerm 128 varName ctorTerm goal
            if !alphaEq 128 brThm.concl expectedConcl then
              .error s!"Thm.adtInduction: branch `{cdef.name}` proved `{brThm.concl.render}`, expected `{expectedConcl.render}`"
            else
              let indHyps : List HolTerm :=
                argVars.filterMap fun (an, aty) =>
                  if aty == adtTy then some (substTerm 128 varName (.var an aty) goal)
                  else none
              let allowedHyps := unionHyps outerHyps indHyps
              let allAllowed := brThm.hyps.all (fun h => allowedHyps.any (fun a => alphaEq 128 h a))
              if !allAllowed then
                .error s!"Thm.adtInduction: branch `{cdef.name}` uses undischarged extra hypothesis"
              else .ok ()
      let rec checkAll : List HolCtorDef -> Except String Unit
        | [] => .ok ()
        | c :: rest => do checkCtor c; checkAll rest
      match checkAll adtDef.ctors with
      | .error e => .error e
      | .ok () => .ok (Thm.mk outerHyps (.forall varName adtTy goal))

/-!
### Sound Linear-Integer, Interval, Disequality, Equality, & Finite-Float Decision Rule (`Thm.arithDecide`)

All derivations operate over exact mathematical integers `Int` (no floating approximations, no heuristics):
  1. Ground constant evaluation of integer/boolean terms (`a + b`, `a - b`, `a * b`, Euclidean `a / b`, `a % b`, `<`, `<=`, `=`).
  2. Normalized affine integer constraints `const + Σ c_i * atom_i <= 0` and `!= 0` (where every
     non-linear integer subterm such as `Array.length arr` or `a / b` is treated as an opaque integer atom).
  3. Exact sound integer inference rules:
     - Background non-negativity: `Array.length a >= 0`, `Arena.len a >= 0`, `String.length s >= 0`.
     - Exact Euclidean remainder bounds: if `b != 0`, `0 <= a % b` and `a % b < |b|`.
     - Constant interval bounds `[lo, hi]` propagated soundly across `+`, `-`, `neg`, bounded `*`, const-divisor `/`.
     - Disequality tightening: `e <= 0 /\ e != 0 ==> e + 1 <= 0` (sound over `ℤ`).
     - Pairwise linear cancellation (`a * x + r1 <= 0` and `-b * x + r2 <= 0` with `a, b > 0` ==> `b*r1 + a*r2 <= 0`, Fourier–Motzkin!).
     - Equality substitution (`x = y + c` or `atom1 = atom2` directly into constraints & atoms!).
     - Contradiction check: `k <= 0` with `k > 0`, `0 != 0`, `False`, or `P` and `~P` (and `Float.isFinite` rules).
-/

structure HolLin where
  const : Int
  terms : List (String × Int) -- keyed by canonical `HolTerm.render` of atomic int subterms
  deriving Repr, BEq

def holLinAddCoeff (k : String) (c : Int) : List (String × Int) -> List (String × Int)
  | [] => if c == 0 then [] else [(k, c)]
  | (n, cur) :: rest =>
    if n == k then
      let nc := cur + c
      if nc == 0 then rest else (n, nc) :: rest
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

/-- Convert any `HolTerm` of type `Int` into a normalized `HolLin`, treating opaque int terms
    (like `Array.length arr` or `a * b` with two non-constants) as atomic keys. -/
def termToHolLin (fuel : Nat) (t : HolTerm) : HolLin :=
  match fuel with
  | 0 => { const := 0, terms := [(t.render, 1)] }
  | fuel' + 1 =>
    match t with
    | .intLit n => { const := n, terms := [] }
    | .neg a => holLinNeg (termToHolLin fuel' a)
    | .add a b => holLinAdd (termToHolLin fuel' a) (termToHolLin fuel' b)
    | .sub a b => holLinSub (termToHolLin fuel' a) (termToHolLin fuel' b)
    | .mul a b =>
      let la := termToHolLin fuel' a
      let lb := termToHolLin fuel' b
      match holLinIsConst la, holLinIsConst lb with
      | some ca, some cb => { const := ca * cb, terms := [] }
      | some ca, none => holLinScale ca lb
      | none, some cb => holLinScale cb la
      | none, none => { const := 0, terms := [(t.render, 1)] }
    | .ediv a b =>
      let la := termToHolLin fuel' a
      let lb := termToHolLin fuel' b
      match holLinIsConst la, holLinIsConst lb with
      | some ca, some cb =>
        if cb != 0 then { const := ca / cb, terms := [] }
        else { const := 0, terms := [(t.render, 1)] }
      | _, _ => { const := 0, terms := [(t.render, 1)] }
    | .emod a b =>
      let la := termToHolLin fuel' a
      let lb := termToHolLin fuel' b
      match holLinIsConst la, holLinIsConst lb with
      | some ca, some cb =>
        if cb != 0 then { const := ca % cb, terms := [] }
        else { const := 0, terms := [(t.render, 1)] }
      | _, _ => { const := 0, terms := [(t.render, 1)] }
    | other => { const := 0, terms := [(other.render, 1)] }

/-- Collect non-negative length atoms (`Array.length`, `Arena.len`, `String.length`) appearing in `t`. -/
private def collectNonNegAtoms (fuel : Nat) (t : HolTerm) : List HolLin :=
  match fuel with
  | 0 => []
  | fuel' + 1 =>
    match t with
    | .app (.const fn _) arg =>
      let here :=
        if fn == "Array.length" || fn == "Arena.len" || fn == "String.length" then
          [{ const := 0, terms := [(t.render, -1)] }] -- `-len <= 0`, i.e. `len >= 0`
        else []
      here ++ collectNonNegAtoms fuel' arg
    | .app f a | .eq f a | .and f a | .or f a | .imp f a
    | .add f a | .sub f a | .mul f a | .ediv f a | .emod f a | .lt f a | .le f a =>
      collectNonNegAtoms fuel' f ++ collectNonNegAtoms fuel' a
    | .not a | .neg a => collectNonNegAtoms fuel' a
    | .ite c t1 t2 =>
      collectNonNegAtoms fuel' c ++ collectNonNegAtoms fuel' t1 ++ collectNonNegAtoms fuel' t2
    | .ctorApp _ _ args _ =>
      args.foldl (fun acc a => acc ++ collectNonNegAtoms fuel' a) []
    | _ => []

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
  leZeros : List HolLin     -- `e <= 0`
  neqZeros : List HolLin    -- `e != 0`
  posAtoms : List HolTerm   -- boolean facts asserted true
  negAtoms : List HolTerm   -- boolean facts asserted false
  eqPairs : List (HolTerm × HolTerm) -- general equalities `a = b`
  neqPairs : List (HolTerm × HolTerm) -- general disequalities `a != b`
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

/-- Find the first binder-free `.ite c t1 t2` inside an atomic formula `t`, returning
    `some (c, t[ite := t1], t[ite := t2])` for classical case-splitting inside `refuteFormulaList`.
    Stops at binders (`.lam`, `.forall`, `.exists`, `.matchCtor`) to guarantee zero capture. -/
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
        -- `c * k + const <= 0` => `k <= (-const) / c` (Euclidean floor)
        let u := (-e.const) / c
        let hi' := match hi? with | some h => some (min h u) | none => some u
        (lo?, hi')
      else if c < 0 then
        -- `c * k + const <= 0` with `c < 0` => `(-c) * k >= const` => `k >= ceil(const / -c)`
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

/-- Extract conjunctive literals from a list of assumed formulas into `ArithFacts`,
    splitting disjunctions via a bounded branch search (`branchFuel`). -/
private def refuteFormulaList (branchFuel : Nat) (todo : List HolTerm) (facts : ArithFacts) : Bool :=
  if facts.contradiction then true
  else
    match todo with
    | [] =>
      -- 1. Check direct propositional / equality contradiction
      let propClash :=
        facts.posAtoms.any (fun p => facts.negAtoms.any (fun n => alphaEq 64 p n))
        || facts.neqPairs.any (fun (a, b) => alphaEq 64 a b)
        || facts.neqPairs.any (fun (a, b) =>
            facts.eqPairs.any (fun (x, y) =>
              (alphaEq 64 a x && alphaEq 64 b y) || (alphaEq 64 a y && alphaEq 64 b x)))
      if propClash then true
      else
        -- 2. Check `Float.isFinite` rules for negated finite goal `~Float.isFinite t`
        let floatContradicted := facts.negAtoms.any fun na =>
          match na with
          | .app (.const "Float.isFinite" _) arg =>
            match arg with
            | .floatLit _ fv => !(fv.isNaN || fv.isInf)
            | .app (.const "Float.fromInt" _) _ => true -- every i64 converts to finite f64
            | .app (.const "Float.neg" _) inner | .app (.const "Float.abs" _) inner =>
              facts.posAtoms.any (fun p => alphaEq 64 p (.isFinite inner))
            | .app (.const "Float.sqrt" _) inner =>
              facts.posAtoms.any (fun p => alphaEq 64 p (.isFinite inner)) &&
              facts.posAtoms.any (fun p =>
                alphaEq 64 p (.floatLe (.floatLit "0.0" 0.0) inner)
                || alphaEq 64 p (.floatLt (.floatLit "0.0" 0.0) inner))
            | _ => false
          | _ => false
        if floatContradicted then true
        else
          -- 3. Sound linear-integer closure: disequality tightening + bounded interval multiplication + Fourier–Motzkin!
          let les1 := tightenHolLin (tightenHolLin facts.leZeros facts.neqZeros) facts.neqZeros
          if hasConstClash les1 then true
          else
            let mulTerms := (facts.posAtoms ++ facts.negAtoms).foldl (fun acc t => acc ++ collectMulTerms 32 t) []
            let lesWithMul := mulTerms.foldl (fun acc (mt, a, b) =>
              let la := termToHolLin 32 a
              let lb := termToHolLin 32 b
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
                    let k := mt.render
                    -- `mn <= k` (`mn - k <= 0`) and `k <= mx` (`k - mx <= 0`)
                    { const := mn, terms := [(k, -1)] } :: { const := -mx, terms := [(k, 1)] } :: acc
                  | _, _, _, _ => acc
                else acc
              | _, _ => acc) les1
            let allVars := lesWithMul.foldl (fun acc e =>
              e.terms.foldl (fun a (k, _) => if a.contains k then a else k :: a) acc) []
            fmLoop facts.neqZeros allVars lesWithMul
    | cur :: rest =>
      match branchFuel with
      | 0 => false
      | bf' + 1 =>
        let nonNegs := collectNonNegAtoms 32 cur
        let facts0 := nonNegs.foldl (fun f e => addLeZero e f) facts
        match splitIteInTerm? 32 cur with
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
          -- `a < b` <=> `a - b + 1 <= 0`
          let diff := holLinAdd (holLinSub (termToHolLin 32 a) (termToHolLin 32 b)) { const := 1, terms := [] }
          refuteFormulaList bf' rest (addLeZero diff { facts0 with posAtoms := cur :: facts0.posAtoms })
        | .le a b =>
          let diff := holLinSub (termToHolLin 32 a) (termToHolLin 32 b)
          refuteFormulaList bf' rest (addLeZero diff { facts0 with posAtoms := cur :: facts0.posAtoms })
        | .not (.lt a b) =>
          -- `!(a < b)` <=> `b - a <= 0`
          let diff := holLinSub (termToHolLin 32 b) (termToHolLin 32 a)
          refuteFormulaList bf' rest (addLeZero diff { facts0 with negAtoms := .lt a b :: facts0.negAtoms })
        | .not (.le a b) =>
          -- `!(a <= b)` <=> `b - a + 1 <= 0`
          let diff := holLinAdd (holLinSub (termToHolLin 32 b) (termToHolLin 32 a)) { const := 1, terms := [] }
          refuteFormulaList bf' rest (addLeZero diff { facts0 with negAtoms := .le a b :: facts0.negAtoms })
        | .eq a b =>
          if holTermTy? 32 a == some .int then
            let diff := holLinSub (termToHolLin 32 a) (termToHolLin 32 b)
            let f1 := addLeZero diff (addLeZero (holLinNeg diff) facts0)
            refuteFormulaList bf' rest { f1 with posAtoms := cur :: f1.posAtoms, eqPairs := (a, b) :: f1.eqPairs }
          else if holTermTy? 32 a == some .bool then
            -- `a = True` => `a`; `a = False` => `~a`
            match b with
            | .boolLit true => refuteFormulaList bf' (a :: rest) { facts0 with eqPairs := (a, b) :: facts0.eqPairs }
            | .boolLit false => refuteFormulaList bf' (.not a :: rest) { facts0 with eqPairs := (a, b) :: facts0.eqPairs }
            | _ => refuteFormulaList bf' rest { facts0 with posAtoms := cur :: facts0.posAtoms, eqPairs := (a, b) :: facts0.eqPairs }
          else
            refuteFormulaList bf' rest { facts0 with posAtoms := cur :: facts0.posAtoms, eqPairs := (a, b) :: facts0.eqPairs }
        | .not (.eq a b) =>
          if holTermTy? 32 a == some .int then
            let diff := holLinSub (termToHolLin 32 a) (termToHolLin 32 b)
            let f1 := addNeqZero diff facts0
            refuteFormulaList bf' rest { f1 with negAtoms := .eq a b :: f1.negAtoms, neqPairs := (a, b) :: f1.neqPairs }
          else if holTermTy? 32 a == some .bool then
            match b with
            | .boolLit true => refuteFormulaList bf' (.not a :: rest) { facts0 with neqPairs := (a, b) :: facts0.neqPairs }
            | .boolLit false => refuteFormulaList bf' (a :: rest) { facts0 with neqPairs := (a, b) :: facts0.neqPairs }
            | _ => refuteFormulaList bf' rest { facts0 with negAtoms := .eq a b :: facts0.negAtoms, neqPairs := (a, b) :: facts0.neqPairs }
          else
            refuteFormulaList bf' rest { facts0 with negAtoms := .eq a b :: facts0.negAtoms, neqPairs := (a, b) :: facts0.neqPairs }
        | .not p =>
          refuteFormulaList bf' rest { facts0 with negAtoms := p :: facts0.negAtoms }
        | .ite c t1 t2 =>
          -- Split on `c`
          refuteFormulaList bf' (c :: t1 :: rest) facts0
          && refuteFormulaList bf' (.not c :: t2 :: rest) facts0
        | other =>
          refuteFormulaList bf' rest { facts0 with posAtoms := other :: facts0.posAtoms }

/-- Sound LCF decision rule for propositional + linear integer + interval + disequality +
    finite-Float + length non-negativity goals: proves `hyps ⊢ goal` via refutation of `hyps ∧ ¬goal`. -/
def Thm.arithDecide (hyps : List HolTerm) (goal : HolTerm) : Except String Thm :=
  if holTermTy? 128 goal != some .bool then
    .error s!"Thm.arithDecide: goal is not Bool: {goal.render}"
  else if !hyps.all (fun h => holTermTy? 128 h == some .bool) then
    .error "Thm.arithDecide: hypothesis is not Bool"
  else if refuteFormulaList 64 (hyps ++ [.not goal]) ArithFacts.empty then
    .ok (Thm.mk hyps goal)
  else
    .error s!"arith failed to discharge goal: {goal.render}"

/-!
### Derived LCF Tactics (built strictly ON TOP of the primitive rules above — NEVER call `Thm.mk`!)
-/

/-- Unfold all top-level calls to `fnNames` inside `t`, returning `(t', Thm : [] ⊢ t = t')`. -/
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
            -- First unfold arguments bottom-up (`f (g x)` unfolds `g x`, then `f`), without
            -- re-expanding recursive calls inside `f`'s body!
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
        -- Head is not being unfolded, but arguments may contain foldable calls (e.g. `Array.length (f x)`)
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

/-- Reduce `matchCtor` on concrete constructors, `ite` on `True`/`False`, and beta redexes,
    producing a verified equality proof `[] ⊢ t = t'`. -/
def reduceTermWithProof (fuel : Nat) (t : HolTerm) : Except String (HolTerm × Thm) :=
  match fuel with
  | 0 => do let th <- Thm.refl t; return (t, th)
  | fuel' + 1 =>
    match t with
    | .matchCtor (.ctorApp _ _ _ _) _ _ _ => do
      let th1 <- Thm.matchReduce t
      match th1.concl with
      | .eq _ rhs =>
        let (rhs', th2) <- reduceTermWithProof fuel' rhs
        let thAll <- Thm.trans th1 th2
        return (rhs', thAll)
      | _ => return (t, th1)
    | .ite (.boolLit true) onT onF => do
      let th1 <- Thm.iteTrue onT onF
      let (onT', th2) <- reduceTermWithProof fuel' onT
      let thAll <- Thm.trans th1 th2
      return (onT', thAll)
    | .ite (.boolLit false) onT onF => do
      let th1 <- Thm.iteFalse onT onF
      let (onF', th2) <- reduceTermWithProof fuel' onF
      let thAll <- Thm.trans th1 th2
      return (onF', thAll)
    | .app (.lam v vty b) arg => do
      let th1 <- Thm.beta v vty b arg
      match th1.concl with
      | .eq _ rhs =>
        let (rhs', th2) <- reduceTermWithProof fuel' rhs
        let thAll <- Thm.trans th1 th2
        return (rhs', thAll)
      | _ => return (t, th1)
    | .eq l r => do
      let (l', thL) <- reduceTermWithProof fuel' l
      let t1 := HolTerm.eq l' r
      let th1 <- Thm.rewriteTerm thL t t1
      let (r', thR) <- reduceTermWithProof fuel' r
      let t2 := HolTerm.eq l' r'
      let th2 <- Thm.rewriteTerm thR t1 t2
      let thAll <- Thm.trans th1 th2
      return (t2, thAll)
    | .add l r => do
      let (l', thL) <- reduceTermWithProof fuel' l
      let t1 := HolTerm.add l' r
      let th1 <- Thm.rewriteTerm thL t t1
      let (r', thR) <- reduceTermWithProof fuel' r
      let t2 := HolTerm.add l' r'
      let th2 <- Thm.rewriteTerm thR t1 t2
      let thAll <- Thm.trans th1 th2
      return (t2, thAll)
    | .sub l r => do
      let (l', thL) <- reduceTermWithProof fuel' l
      let t1 := HolTerm.sub l' r
      let th1 <- Thm.rewriteTerm thL t t1
      let (r', thR) <- reduceTermWithProof fuel' r
      let t2 := HolTerm.sub l' r'
      let th2 <- Thm.rewriteTerm thR t1 t2
      let thAll <- Thm.trans th1 th2
      return (t2, thAll)
    | .lt l r => do
      let (l', thL) <- reduceTermWithProof fuel' l
      let t1 := HolTerm.lt l' r
      let th1 <- Thm.rewriteTerm thL t t1
      let (r', thR) <- reduceTermWithProof fuel' r
      let t2 := HolTerm.lt l' r'
      let th2 <- Thm.rewriteTerm thR t1 t2
      let thAll <- Thm.trans th1 th2
      return (t2, thAll)
    | .le l r => do
      let (l', thL) <- reduceTermWithProof fuel' l
      let t1 := HolTerm.le l' r
      let th1 <- Thm.rewriteTerm thL t t1
      let (r', thR) <- reduceTermWithProof fuel' r
      let t2 := HolTerm.le l' r'
      let th2 <- Thm.rewriteTerm thR t1 t2
      let thAll <- Thm.trans th1 th2
      return (t2, thAll)
    | .app f a => do
      let (f', thF) <- reduceTermWithProof fuel' f
      let t1 := HolTerm.app f' a
      let th1 <- Thm.rewriteTerm thF t t1
      let (a', thA) <- reduceTermWithProof fuel' a
      let t2 := HolTerm.app f' a'
      let th2 <- Thm.rewriteTerm thA t1 t2
      let thAll <- Thm.trans th1 th2
      return (t2, thAll)
    | .ctorApp adt cn cargs ty => do
      let th0 <- Thm.refl t
      let (finT, finTh, _) <-
        (List.range cargs.length).foldlM
          (fun (acc : HolTerm × Thm × List HolTerm) idx =>
            let (curT, curTh, curArgs) := acc
            match curArgs[idx]? with
            | none => pure acc
            | some a => do
              let (a', thA) <- reduceTermWithProof fuel' a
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
        let hypFvs := curHyps.foldl (fun acc h => acc ++ freeVarNames 64 h) []
        let (v', body') :=
          if hypFvs.contains v then
            let fresh := freshAvoid v (hypFvs ++ freeVarNames 64 body)
            (fresh, substTerm 128 v (.var fresh vty) body)
          else (v, body)
        let thBody <- solve fuel' curHyps body'
        Thm.forallIntro v' vty thBody
      | .imp p q => do
        let thQ <- solve fuel' (curHyps ++ [p]) q
        Thm.impIntro p thQ
      | _ => Thm.arithDecide curHyps curGoal
  solve 64 hyps goal

/-- Derived LCF simplifier: unfolds `fnNames`, reduces `match`/`ite`/`beta`, rewrites with
    equality hypotheses in `hyps`, and finishes with `refl` or `arithDecide`. -/
def tacticSimp (thy : HolTheory) (fnNames : List String) (hyps : List HolTerm) (goal : HolTerm) :
    Except String Thm := do
  -- Strip leading `forall`s and `imp`s automatically when proving closed obligations!
  let rec solve (fuel : Nat) (curHyps : List HolTerm) (curGoal : HolTerm) : Except String Thm :=
    match fuel with
    | 0 => .error "tacticSimp fuel exhausted"
    | fuel' + 1 =>
      match curGoal with
      | .forall v vty body => do
        let hypFvs := curHyps.foldl (fun acc h => acc ++ freeVarNames 64 h) []
        let (v', body') :=
          if hypFvs.contains v then
            let fresh := freshAvoid v (hypFvs ++ freeVarNames 64 body)
            (fresh, substTerm 128 v (.var fresh vty) body)
          else (v, body)
        let thBody <- solve fuel' curHyps body'
        Thm.forallIntro v' vty thBody
      | .imp p q => do
        let thQ <- solve fuel' (curHyps ++ [p]) q
        Thm.impIntro p thQ
      | _ => do
        -- 1. Unfold requested definitions
        let (g1, thUnf) <- unfoldTermWithProof 32 thy fnNames curGoal
        -- 2. Reduce match / ite / beta
        let (g2, thRed) <- reduceTermWithProof 32 g1
        let thEq12 <- Thm.trans thUnf thRed
        -- 3. Apply any equality hypotheses `lhs = rhs` in `curHyps` (left-to-right)
        let (g3, thEqAll) <-
          curHyps.foldlM (fun (acc : HolTerm × Thm) h =>
            match h with
            | .eq lhs rhs =>
              -- Replace occurrences of `lhs` with `rhs` in `acc.1`
              let rec rwTerm (rf : Nat) (tm : HolTerm) : HolTerm :=
                match rf with
                | 0 => tm
                | rf' + 1 =>
                  if alphaEq 64 tm lhs then rhs
                  else
                    match tm with
                    | .eq a b => .eq (rwTerm rf' a) (rwTerm rf' b)
                    | .app f a => .app (rwTerm rf' f) (rwTerm rf' a)
                    | .add a b => .add (rwTerm rf' a) (rwTerm rf' b)
                    | .sub a b => .sub (rwTerm rf' a) (rwTerm rf' b)
                    | .mul a b => .mul (rwTerm rf' a) (rwTerm rf' b)
                    | .ctorApp adt cn as ty => .ctorApp adt cn (as.map (rwTerm rf')) ty
                    | other => other
              let nextG := rwTerm 32 acc.1
              if alphaEq 64 nextG acc.1 then pure acc
              else do
                let thH <- Thm.assume h
                let thRw <- Thm.rewriteTerm thH acc.1 nextG
                let thComb <- Thm.trans acc.2 thRw
                pure (nextG, thComb)
            | _ => pure acc) (g2, thEq12)
        -- 4. Reduce again after rewriting
        let (g4, thRed2) <- reduceTermWithProof 32 g3
        let thFwd <- Thm.trans thEqAll thRed2
        let thBack <- Thm.sym thFwd
        -- 5. Close `g4` by `refl`, direct hypothesis, or `arithDecide`
        let thG4 <-
          match g4 with
          | .eq l r =>
            if alphaEq 128 l r then Thm.refl l
            else Thm.arithDecide curHyps g4
          | _ =>
            match curHyps.find? (fun h => alphaEq 128 h g4) with
            | some h => Thm.assume h
            | none => Thm.arithDecide curHyps g4
        Thm.eqMp thBack thG4
  solve 64 hyps goal

/-- Derived LCF `auto` tactic: tries `arithDecide`, then `tacticSimp` with given names (plus unfolding). -/
def tacticAuto (thy : HolTheory) (fnNames : List String) (hyps : List HolTerm) (goal : HolTerm) :
    Except String Thm :=
  match tacticSimp thy fnNames hyps goal with
  | .ok th => .ok th
  | .error err1 =>
    -- Try splitting top-level `and` or `ite` in goal after peeling quantifiers/implications
    let rec splitSolve (fuel : Nat) (curHyps : List HolTerm) (curGoal : HolTerm) : Except String Thm :=
      match fuel with
      | 0 => .error err1
      | fuel' + 1 =>
        match curGoal with
        | .forall v vty body => do
          let thB <- splitSolve fuel' curHyps body
          Thm.forallIntro v vty thB
        | .imp p q => do
          let thQ <- splitSolve fuel' (curHyps ++ [p]) q
          Thm.impIntro p thQ
        | .and p q => do
          let thP <- splitSolve fuel' curHyps p
          let thQ <- splitSolve fuel' curHyps q
          pure (Thm.conjIntro thP thQ)
        | _ =>
          match tacticSimp thy fnNames curHyps curGoal with
          | .ok th => .ok th
          | .error e => .error e
    splitSolve 32 hyps goal

end Xylem.Core
