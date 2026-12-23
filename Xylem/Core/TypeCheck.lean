import Xylem.Core.Ast
import Xylem.Core.Maranget

namespace Xylem.Core

/-!
Rank-1 Hindley–Milner typechecker for Xylem v1 (Milestone 2).
Supports:
  - Built-in prelude (`Int`, `Byte`, `Float`, `Bool`, `Char`, `Unit`, `Ordering`, `Maybe`, `Result`)
  - Built-in module ops (`Float.*`, `Byte.*`, `Char.*`, `Int.*`, `Bool.*`, `Unit.*`)
  - User `data` ADTs (including generic & recursive ADTs, auto-unboxed single-field wrappers)
  - User nominal `record` types (punning, field access, nested Elm-style updates, `..` patterns)
  - Tuples, explicit lambdas `\x y -> ...`, higher-order calls with NO implicit partial application
  - Rank-1 polymorphism (`∀ tvars. Eq(eqVars) => ty`) with recorded per-call instantiations
  - `deriving (Eq)` (compiler-tracked `Eq` constraint) and `deriving (Ord)` (`Type.compare`)
  - Maranget pattern-match exhaustiveness & redundancy checking + strict irrefutability on `let`/params
  - Hard unused-binding errors (`_`/`_name` to ignore) & `_?` compile-time typed holes
-/

structure TypeError where
  span : Span
  message : String
  deriving Repr, BEq

inductive InferTy where
  | tVar (id : Nat)
  | int
  | byte
  | float
  | bool
  | char
  | unit
  | tuple (elems : List InferTy)
  | con (name : String) (args : List InferTy)
  | fn (params : List InferTy) (ret : InferTy)
  deriving Repr, BEq

abbrev Subst := List (Nat × InferTy)

def lookupSubst (id : Nat) : Subst -> Option InferTy
  | [] => none
  | (k, v) :: rest => if k == id then some v else lookupSubst id rest

def applySubstLoop (fuel : Nat) (s : Subst) (t : InferTy) : InferTy :=
  match fuel with
  | 0 => t
  | fuel' + 1 =>
    match t with
    | .tVar id =>
      match lookupSubst id s with
      | some t' => applySubstLoop fuel' s t'
      | none => .tVar id
    | .int => .int
    | .byte => .byte
    | .float => .float
    | .bool => .bool
    | .char => .char
    | .unit => .unit
    | .tuple es => .tuple (es.map (applySubstLoop fuel' s))
    | .con n args => .con n (args.map (applySubstLoop fuel' s))
    | .fn ps ret => .fn (ps.map (applySubstLoop fuel' s)) (applySubstLoop fuel' s ret)

def applySubst (s : Subst) (t : InferTy) : InferTy :=
  applySubstLoop (s.length + 32) s t

def InferTy.render : InferTy -> String :=
  let rec go (fuel : Nat) (t : InferTy) : String :=
    match fuel with
    | 0 => "..."
    | fuel' + 1 =>
      match t with
      | .tVar id => s!"?t{id}"
      | .int => "Int"
      | .byte => "Byte"
      | .float => "Float"
      | .bool => "Bool"
      | .char => "Char"
      | .unit => "Unit"
      | .tuple es => "(" ++ String.intercalate ", " (es.map (go fuel')) ++ ")"
      | .con n [] => n
      | .con n args =>
        let rendered := args.map fun a =>
          let s := go fuel' a
          match a with
          | .con _ (_ :: _) | .fn _ _ => s!"({s})"
          | _ => s
        n ++ " " ++ String.intercalate " " rendered
      | .fn ps ret =>
        let pStrs := ps.map fun p =>
          let s := go fuel' p
          match p with
          | .fn _ _ => s!"({s})"
          | _ => s
        String.intercalate " -> " (pStrs ++ [go fuel' ret])
  go 64

private def freeVarsLoop (fuel : Nat) (s : Subst) (t : InferTy) (acc : List Nat) : List Nat :=
  match fuel with
  | 0 => acc
  | fuel' + 1 =>
    match applySubst s t with
    | .tVar id => if acc.contains id then acc else id :: acc
    | .int | .byte | .float | .bool | .char | .unit => acc
    | .tuple es => es.foldl (fun a e => freeVarsLoop fuel' s e a) acc
    | .con _ args => args.foldl (fun a e => freeVarsLoop fuel' s e a) acc
    | .fn ps ret =>
      let acc' := ps.foldl (fun a p => freeVarsLoop fuel' s p a) acc
      freeVarsLoop fuel' s ret acc'

def freeVars (s : Subst) (t : InferTy) : List Nat :=
  (freeVarsLoop 64 s t []).reverse

private def occursInLoop (fuel : Nat) (id : Nat) (s : Subst) (t : InferTy) : Bool :=
  match fuel with
  | 0 => true
  | fuel' + 1 =>
    match applySubst s t with
    | .tVar id' => id == id'
    | .int | .byte | .float | .bool | .char | .unit => false
    | .tuple es => es.any (occursInLoop fuel' id s)
    | .con _ args => args.any (occursInLoop fuel' id s)
    | .fn ps ret => ps.any (occursInLoop fuel' id s) || occursInLoop fuel' id s ret

private def unifyLoop (fuel : Nat) (rigidVars : List Nat) (sp : Span) (t1 t2 : InferTy) (s : Subst) :
    Except TypeError Subst := do
  match fuel with
  | 0 => throw { span := sp, message := "type unification depth limit exceeded" }
  | fuel' + 1 =>
    let a := applySubst s t1
    let b := applySubst s t2
    match a, b with
    | .int, .int | .byte, .byte | .float, .float | .bool, .bool | .char, .char | .unit, .unit =>
      return s
    | .tVar i, .tVar j =>
      if i == j then return s
      else if rigidVars.contains i && rigidVars.contains j then
        throw { span := sp, message := s!"type mismatch: distinct rigid type parameters `?t{i}` and `?t{j}` cannot be unified" }
      else if rigidVars.contains i then
        return (j, .tVar i) :: s
      else
        return (i, .tVar j) :: s
    | .tVar i, other =>
      if rigidVars.contains i then
        throw { span := sp, message := s!"type mismatch: rigid type parameter `?t{i}` cannot be unified with `{other.render}`" }
      if occursInLoop (s.length + 32) i s other then
        throw { span := sp, message := s!"infinite type: `{a.render}` occurs in `{other.render}`" }
      return (i, other) :: s
    | other, .tVar j =>
      if rigidVars.contains j then
        throw { span := sp, message := s!"type mismatch: expected `{other.render}`, got rigid type parameter `?t{j}`" }
      if occursInLoop (s.length + 32) j s other then
        throw { span := sp, message := s!"infinite type: `{b.render}` occurs in `{other.render}`" }
      return (j, other) :: s
    | .tuple es1, .tuple es2 =>
      if es1.length != es2.length then
        throw { span := sp, message := s!"tuple arity mismatch: expected `{a.render}`, got `{b.render}`" }
      let mut cur := s
      for (x, y) in es1.zip es2 do
        cur <- unifyLoop fuel' rigidVars sp x y cur
      return cur
    | .con n1 args1, .con n2 args2 =>
      if n1 != n2 || args1.length != args2.length then
        throw { span := sp, message := s!"type mismatch: expected `{a.render}`, got `{b.render}`" }
      let mut cur := s
      for (x, y) in args1.zip args2 do
        cur <- unifyLoop fuel' rigidVars sp x y cur
      return cur
    | .fn ps1 r1, .fn ps2 r2 =>
      if ps1.length != ps2.length then
        throw { span := sp, message := s!"function arity mismatch: expected `{a.render}` ({ps1.length} arg(s)), got `{b.render}` ({ps2.length} arg(s)); Xylem has no implicit partial application" }
      let mut cur := s
      for (x, y) in ps1.zip ps2 do
        cur <- unifyLoop fuel' rigidVars sp x y cur
      unifyLoop fuel' rigidVars sp r1 r2 cur
    | _, _ =>
      throw { span := sp, message := s!"type mismatch: expected `{a.render}`, got `{b.render}`" }

def unify (rigidVars : List Nat) (sp : Span) (t1 t2 : InferTy) (s : Subst) : Except TypeError Subst :=
  unifyLoop 128 rigidVars sp t1 t2 s

/-- Type-level info for an ADT constructor. -/
structure CtorInfo where
  name : String
  tag : Nat
  typeName : String
  typeParams : List Nat -- canonical var ids `0 .. k-1`
  fieldTys : List InferTy
  deriving Repr

/-- Type-level info for an ADT declaration. -/
structure AdtInfo where
  name : String
  typeParams : List Nat
  ctors : List CtorInfo
  hasEq : Bool
  hasOrd : Bool
  isBuiltin : Bool
  deriving Repr

/-- Type-level info for a nominal record declaration. -/
structure RecordInfo where
  name : String
  typeParams : List Nat
  fields : List (String × InferTy)
  hasEq : Bool
  hasOrd : Bool
  deriving Repr

/-- Polymorphic rank-1 type scheme (`∀ quantVars. Eq(eqVars) => ty`). -/
structure Scheme where
  quantVars : List Nat
  eqVars : List Nat
  ty : InferTy
  deriving Repr

/-- Built-in qualified operations supported in Milestone 2. -/
inductive BuiltinOp where
  | floatAdd | floatSub | floatMul | floatDiv | floatNeg | floatAbs | floatSqrt
  | floatLt | floatLe | floatGt | floatGe | floatCompare | floatFromInt
  | byteFromInt | byteToInt | byteAdd | byteSub | byteCompare
  | charFromInt | charToInt | charCompare
  | intQuot | intRem | intCompare
  | boolCompare | unitCompare
  deriving Repr, BEq, DecidableEq

/-- Resolved record-update path step: `(recordTypeName, recordTyArgs, fieldName, fieldIdx, fieldTy)`. -/
structure ResolvedFieldStep where
  recName : String
  recArgs : List InferTy
  fieldName : String
  fieldIdx : Nat
  fieldTy : InferTy
  deriving Repr

/-! Typed AST produced by Milestone 2 TypeCheck and consumed by Mono + Lower. -/
mutual
  inductive TExpr where
    | intLit (val : Int) (span : Span)
    | floatLit (val : Float) (span : Span)
    | boolLit (val : Bool) (span : Span)
    | charLit (val : Char) (span : Span)
    | unitLit (span : Span)
    | localVar (name : String) (ty : InferTy) (span : Span)
    | topRef (fnName : String) (instArgs : List InferTy) (ty : InferTy) (span : Span)
    | builtinRef (op : BuiltinOp) (ty : InferTy) (span : Span)
    | derivedCompareRef (typeName : String) (instArgs : List InferTy) (ty : InferTy) (span : Span)
    | ctorVal (ctorName : String) (typeName : String) (instArgs : List InferTy) (args : List TExpr) (ty : InferTy) (span : Span)
    | tupleLit (elems : List TExpr) (ty : InferTy) (span : Span)
    | recordLit (typeName : String) (instArgs : List InferTy) (fields : List (String × TExpr)) (ty : InferTy) (span : Span)
    | fieldAccess (target : TExpr) (recName : String) (recArgs : List InferTy) (fieldName : String) (fieldIdx : Nat) (ty : InferTy) (span : Span)
    | recordUpdate (base : TExpr) (recName : String) (recArgs : List InferTy) (updates : List (List ResolvedFieldStep × TExpr)) (ty : InferTy) (span : Span)
    | lambda (params : List (TPat × InferTy)) (body : TExpr) (ty : InferTy) (span : Span)
    | call (callee : TExpr) (args : List TExpr) (retTy : InferTy) (span : Span)
    | unary (op : UnOp) (arg : TExpr) (ty : InferTy) (span : Span)
    | binary (op : BinOp) (lhs : TExpr) (rhs : TExpr) (operandTy : InferTy) (resTy : InferTy) (span : Span)
    | letIn (binds : List TLetBind) (body : TExpr) (ty : InferTy) (span : Span)
    | caseOf (scrut : TExpr) (scrutTy : InferTy) (arms : List TCaseArm) (ty : InferTy) (span : Span)
    | caseGuards (guards : List TGuardBranch) (ty : InferTy) (span : Span)
    deriving Repr

  inductive TPat where
    | wild (ty : InferTy) (span : Span)
    | var (name : String) (ty : InferTy) (span : Span)
    | boolLit (val : Bool) (span : Span)
    | intLit (val : Int) (span : Span)
    | charLit (val : Char) (span : Span)
    | unitLit (span : Span)
    | tuple (elems : List TPat) (ty : InferTy) (span : Span)
    | ctor (ctorName : String) (typeName : String) (instArgs : List InferTy) (args : List TPat) (ty : InferTy) (span : Span)
    | record (typeName : String) (instArgs : List InferTy) (fields : List (String × Nat × TPat)) (ty : InferTy) (span : Span)
    deriving Repr

  structure TLetBind where
    pat : TPat
    patTy : InferTy
    rhs : TExpr
    deriving Repr

  structure TGuardBranch where
    cond : Option TExpr
    body : TExpr
    deriving Repr

  structure TCaseArm where
    pat : TPat
    guards : List TGuardBranch
    body : Option TExpr
    deriving Repr
end

structure TFn where
  name : String
  quantVars : List Nat
  eqVars : List Nat
  params : List (TPat × InferTy)
  retTy : InferTy
  body : TExpr
  span : Span
  deriving Repr

structure TModule where
  layer : Layer
  name : String
  exports : List String
  adts : List AdtInfo
  records : List RecordInfo
  functions : List TFn
  subst : Subst
  deriving Repr

private def isIgnoredName (name : String) : Bool :=
  name.startsWith "_"

/-- Single-pass simultaneous substitution of type variables (used for scheme/ctor/record instantiation;
    must NOT iterate into replacement terms when fresh var IDs overlap with canonical param IDs `0, 1, ...`). -/
private def substVars (mapping : List (Nat × InferTy)) (t : InferTy) : InferTy :=
  let rec go (fuel : Nat) (ty : InferTy) : InferTy :=
    match fuel with
    | 0 => ty
    | fuel' + 1 =>
      match ty with
      | .tVar id =>
        match mapping.find? (fun (k, _) => k == id) with
        | some (_, v) => v
        | none => .tVar id
      | .int => .int
      | .byte => .byte
      | .float => .float
      | .bool => .bool
      | .char => .char
      | .unit => .unit
      | .tuple es => .tuple (es.map (go fuel'))
      | .con n args => .con n (args.map (go fuel'))
      | .fn ps ret => .fn (ps.map (go fuel')) (go fuel' ret)
  go 64 t

private structure TypeEnv where
  adts : List AdtInfo
  records : List RecordInfo

private def TypeEnv.findAdt (env : TypeEnv) (name : String) : Option AdtInfo :=
  env.adts.find? (fun a => a.name == name)

private def TypeEnv.findRecord (env : TypeEnv) (name : String) : Option RecordInfo :=
  env.records.find? (fun r => r.name == name)

private def TypeEnv.findCtor (env : TypeEnv) (ctorName : String) : Option CtorInfo :=
  env.adts.findSome? (fun a => a.ctors.find? (fun c => c.name == ctorName))

private def preludeTypeEnv : TypeEnv :=
  let ordering : AdtInfo :=
    { name := "Ordering"
    , typeParams := []
    , ctors :=
      [ { name := "LT", tag := 0, typeName := "Ordering", typeParams := [], fieldTys := [] }
      , { name := "EQ", tag := 1, typeName := "Ordering", typeParams := [], fieldTys := [] }
      , { name := "GT", tag := 2, typeName := "Ordering", typeParams := [], fieldTys := [] }
      ]
    , hasEq := true
    , hasOrd := true
    , isBuiltin := true
    }
  let maybe : AdtInfo :=
    { name := "Maybe"
    , typeParams := [0]
    , ctors :=
      [ { name := "Nothing", tag := 0, typeName := "Maybe", typeParams := [0], fieldTys := [] }
      , { name := "Just", tag := 1, typeName := "Maybe", typeParams := [0], fieldTys := [.tVar 0] }
      ]
    , hasEq := true
    , hasOrd := false
    , isBuiltin := true
    }
  let result : AdtInfo :=
    { name := "Result"
    , typeParams := [0, 1]
    , ctors :=
      [ { name := "Err", tag := 0, typeName := "Result", typeParams := [0, 1], fieldTys := [.tVar 0] }
      , { name := "Ok", tag := 1, typeName := "Result", typeParams := [0, 1], fieldTys := [.tVar 1] }
      ]
    , hasEq := true
    , hasOrd := false
    , isBuiltin := true
    }
  { adts := [ordering, maybe, result], records := [] }

private def lookupBuiltin? (modName member : String) : Option (BuiltinOp × InferTy) :=
  let ordTy := InferTy.con "Ordering" []
  let maybeByte := InferTy.con "Maybe" [.byte]
  let maybeChar := InferTy.con "Maybe" [.char]
  match modName, member with
  | "Float", "add" => some (.floatAdd, .fn [.float, .float] .float)
  | "Float", "sub" => some (.floatSub, .fn [.float, .float] .float)
  | "Float", "mul" => some (.floatMul, .fn [.float, .float] .float)
  | "Float", "div" => some (.floatDiv, .fn [.float, .float] .float)
  | "Float", "neg" => some (.floatNeg, .fn [.float] .float)
  | "Float", "abs" => some (.floatAbs, .fn [.float] .float)
  | "Float", "sqrt" => some (.floatSqrt, .fn [.float] .float)
  | "Float", "lt" => some (.floatLt, .fn [.float, .float] .bool)
  | "Float", "le" => some (.floatLe, .fn [.float, .float] .bool)
  | "Float", "gt" => some (.floatGt, .fn [.float, .float] .bool)
  | "Float", "ge" => some (.floatGe, .fn [.float, .float] .bool)
  | "Float", "compare" => some (.floatCompare, .fn [.float, .float] ordTy)
  | "Float", "fromInt" => some (.floatFromInt, .fn [.int] .float)
  | "Byte", "fromInt" => some (.byteFromInt, .fn [.int] maybeByte)
  | "Byte", "toInt" => some (.byteToInt, .fn [.byte] .int)
  | "Byte", "add" => some (.byteAdd, .fn [.byte, .byte] .byte)
  | "Byte", "sub" => some (.byteSub, .fn [.byte, .byte] .byte)
  | "Byte", "compare" => some (.byteCompare, .fn [.byte, .byte] ordTy)
  | "Char", "fromInt" => some (.charFromInt, .fn [.int] maybeChar)
  | "Char", "toInt" => some (.charToInt, .fn [.char] .int)
  | "Char", "compare" => some (.charCompare, .fn [.char, .char] ordTy)
  | "Int", "quot" => some (.intQuot, .fn [.int, .int] .int)
  | "Int", "rem" => some (.intRem, .fn [.int, .int] .int)
  | "Int", "compare" => some (.intCompare, .fn [.int, .int] ordTy)
  | "Bool", "compare" => some (.boolCompare, .fn [.bool, .bool] ordTy)
  | "Unit", "compare" => some (.unitCompare, .fn [.unit, .unit] ordTy)
  | _, _ => none

private def parseTyExprToInfer (tenv : TypeEnv) (tvMap : List (String × Nat))
    (t : TyExpr) : Except TypeError InferTy :=
  let rec go (fuel : Nat) (te : TyExpr) : Except TypeError InferTy := do
    match fuel with
    | 0 => throw { span := te.span, message := "type expression nesting too deep" }
    | fuel' + 1 =>
      match te with
      | .unit _ => return .unit
      | .paren inner _ => go fuel' inner
      | .var name sp =>
        match tvMap.find? (fun (n, _) => n == name) with
        | some (_, id) => return .tVar id
        | none => throw { span := sp, message := s!"unbound type variable `{name}`" }
      | .tuple es _ =>
        let mut out : List InferTy := []
        for e in es do
          out := out ++ [<- go fuel' e]
        return .tuple out
      | .con "Int" [] _ => return .int
      | .con "Byte" [] _ => return .byte
      | .con "Float" [] _ => return .float
      | .con "Bool" [] _ => return .bool
      | .con "Char" [] _ => return .char
      | .con "Unit" [] _ => return .unit
      | .con name args sp =>
        let expectedArity? : Option Nat :=
          match tenv.findAdt name with
          | some a => some a.typeParams.length
          | none =>
            match tenv.findRecord name with
            | some r => some r.typeParams.length
            | none => none
        match expectedArity? with
        | none =>
          throw { span := sp, message := s!"unknown type `{name}`" }
        | some expectedAr =>
          if args.length != expectedAr then
            throw { span := sp, message := s!"type `{name}` expects {expectedAr} type argument(s), got {args.length}" }
          let mut cargs : List InferTy := []
          for a in args do
            cargs := cargs ++ [<- go fuel' a]
          return .con name cargs
      | .arrow a b _ =>
        -- Collect unparenthesized arrow chain `A -> B -> C` as `fn [A, B] C`
        let rec collectChain (f : Nat) (cur : TyExpr) : Except TypeError (List InferTy × InferTy) := do
          match f with
          | 0 => throw { span := cur.span, message := "arrow chain too deep" }
          | f' + 1 =>
            match cur with
            | .arrow lhs rhs _ =>
              let tl <- go fuel' lhs
              let (ps, r) <- collectChain f' rhs
              return (tl :: ps, r)
            | other =>
              let tr <- go fuel' other
              return ([], tr)
        let ta <- go fuel' a
        let (restPs, ret) <- collectChain 64 b
        return .fn (ta :: restPs) ret
  go 128 t

private def collectTyExprVars (te : TyExpr) : List String :=
  let rec go (acc : List String) : TyExpr -> List String
    | .unit _ => acc
    | .var n _ => if acc.contains n then acc else acc ++ [n]
    | .con _ args _ => args.foldl go acc
    | .tuple es _ => es.foldl go acc
    | .arrow a b _ => go (go acc a) b
    | .paren inner _ => go acc inner
  go [] te

private structure HoleRecord where
  label : Option String
  expected : InferTy
  env : List (String × InferTy)
  span : Span

private structure EqConstraint where
  ty : InferTy
  span : Span

private structure LocalBinding where
  id : Nat
  name : String
  ty : InferTy
  span : Span

private structure TCState where
  nextVar : Nat
  nextBindId : Nat
  rigidVars : List Nat
  subst : Subst
  usedBinds : List Nat
  holes : List HoleRecord
  eqChecks : List EqConstraint

private def freshTyVar (st : TCState) : InferTy × TCState :=
  (.tVar st.nextVar, { st with nextVar := st.nextVar + 1 })

private def freshTyVars (n : Nat) (st : TCState) : List InferTy × TCState :=
  let rec go (k : Nat) (acc : List InferTy) (s : TCState) : List InferTy × TCState :=
    match k with
    | 0 => (acc.reverse, s)
    | k' + 1 =>
      let (v, s') := freshTyVar s
      go k' (v :: acc) s'
  go n [] st

private def freshBind (name : String) (ty : InferTy) (span : Span) (st : TCState) :
    LocalBinding × TCState :=
  ({ id := st.nextBindId, name := name, ty := ty, span := span },
   { st with nextBindId := st.nextBindId + 1 })

private def lookupLocal (name : String) : List LocalBinding -> Option LocalBinding
  | [] => none
  | b :: rest => if b.name == name then some b else lookupLocal name rest

private def lookupTopScheme (name : String) : List (String × Scheme) -> Option Scheme
  | [] => none
  | (n, sc) :: rest => if n == name then some sc else lookupTopScheme name rest

private def checkUnused (bindings : List LocalBinding) (st : TCState) : Except TypeError Unit := do
  for b in bindings do
    if !isIgnoredName b.name && !st.usedBinds.contains b.id then
      throw { span := b.span, message := s!"unused binding `{b.name}` (prefix with `_` to ignore)" }

/-- Instantiate a polymorphic scheme with fresh type variables, recording any `Eq` constraints. -/
private def instantiateScheme (sp : Span) (sc : Scheme) (st : TCState) :
    (InferTy × List InferTy) × TCState :=
  let (freshArgs, st1) := freshTyVars sc.quantVars.length st
  let mapping := sc.quantVars.zip freshArgs
  let instTy := substVars mapping sc.ty
  let newEqs := sc.eqVars.filterMap fun ev =>
    match mapping.find? (fun (k, _) => k == ev) with
    | some (_, tv) => some { ty := tv, span := sp : EqConstraint }
    | none => none
  ((instTy, freshArgs), { st1 with eqChecks := newEqs ++ st1.eqChecks })

/-- Check if a nominal type supports `Eq`, collecting any required `Eq` type variables. -/
private def checkTypeSatisfiesEq (tenv : TypeEnv) (sp : Span) (s : Subst)
    (allowVars : Bool) (t : InferTy) : Except TypeError (List Nat) :=
  let rec go (fuel : Nat) (ty : InferTy) : Except TypeError (List Nat) := do
    match fuel with
    | 0 => throw { span := sp, message := "Eq constraint check depth exceeded" }
    | fuel' + 1 =>
      match applySubst s ty with
      | .int | .byte | .float | .bool | .char | .unit => return []
      | .tVar id =>
        if allowVars then return [id]
        else throw { span := sp, message := s!"cannot verify `Eq` for unresolved type `?t{id}`" }
      | .fn _ _ =>
        throw { span := sp, message := "function types do not satisfy `Eq` (cannot compare with `==` or `!=`)" }
      | .tuple es =>
        let mut vs : List Nat := []
        for e in es do
          let ev <- go fuel' e
          for v in ev do if !vs.contains v then vs := vs ++ [v]
        return vs
      | .con name args =>
        let hasEq :=
          match tenv.findAdt name with
          | some a => a.hasEq
          | none =>
            match tenv.findRecord name with
            | some r => r.hasEq
            | none => false
        if !hasEq then
          throw { span := sp, message := s!"type `{name}` does not opt in to `Eq` (add `deriving (Eq)`)" }
        let mut vs : List Nat := []
        for a in args do
          let av <- go fuel' a
          for v in av do if !vs.contains v then vs := vs ++ [v]
        return vs
  go 64 t

/-- Check if a type supports `Ord` (for `deriving (Ord)` validation). -/
private def checkTypeSupportsOrd (tenv : TypeEnv) (sp : Span) (t : InferTy) : Except TypeError Unit :=
  let rec go (fuel : Nat) (ty : InferTy) : Except TypeError Unit := do
    match fuel with
    | 0 => throw { span := sp, message := "Ord check depth exceeded" }
    | fuel' + 1 =>
      match ty with
      | .int | .byte | .float | .bool | .char | .unit => return ()
      | .tVar _ =>
        throw { span := sp, message := "`deriving (Ord)` on generic type parameters is not supported without type classes; derive `Ord` on concrete types" }
      | .fn _ _ =>
        throw { span := sp, message := "cannot derive `Ord` for a type containing a function field" }
      | .tuple es =>
        for e in es do go fuel' e
      | .con name args =>
        let hasOrd :=
          match tenv.findAdt name with
          | some a => a.hasOrd
          | none =>
            match tenv.findRecord name with
            | some r => r.hasOrd
            | none => false
        if !hasOrd then
          throw { span := sp, message := s!"cannot derive `Ord`: field type `{name}` does not have `deriving (Ord)`" }
        for a in args do go fuel' a
  go 64 t

/-- Check pattern against `expectedTy`. When `irrefutableOnly` is true (`let` / fn params / lambda params),
    rejects any multi-constructor ADT or literal pattern so `let` can never trap. -/
private def checkPat (fuel : Nat) (tenv : TypeEnv) (irrefutableOnly : Bool)
    (pat : Pat) (expectedTy : InferTy) (st : TCState) :
    Except TypeError ((TPat × List LocalBinding) × TCState) := do
  match fuel with
  | 0 => throw { span := pat.span, message := "pattern nesting too deep" }
  | fuel' + 1 =>
    match pat with
    | .wild sp => return ((.wild expectedTy sp, []), st)
    | .var name sp =>
      let (b, st1) := freshBind name expectedTy sp st
      return ((.var name expectedTy sp, [b]), st1)
    | .unitLit sp =>
      let s' <- unify st.rigidVars sp expectedTy .unit st.subst
      return ((.unitLit sp, []), { st with subst := s' })
    | .boolLit b sp =>
      if irrefutableOnly then
        throw { span := sp, message := "refutable boolean pattern is not allowed in `let`, function, or lambda parameter; use exhaustive `case`" }
      let s' <- unify st.rigidVars sp expectedTy .bool st.subst
      return ((.boolLit b sp, []), { st with subst := s' })
    | .intLit n sp =>
      if irrefutableOnly then
        throw { span := sp, message := "refutable integer pattern is not allowed in `let`, function, or lambda parameter; use exhaustive `case`" }
      let s' <- unify st.rigidVars sp expectedTy .int st.subst
      return ((.intLit n sp, []), { st with subst := s' })
    | .charLit c sp =>
      if irrefutableOnly then
        throw { span := sp, message := "refutable char pattern is not allowed in `let`, function, or lambda parameter; use exhaustive `case`" }
      let s' <- unify st.rigidVars sp expectedTy .char st.subst
      return ((.charLit c sp, []), { st with subst := s' })
    | .tuple elems sp =>
      let (elemTys, st1) := freshTyVars elems.length st
      let s' <- unify st1.rigidVars sp expectedTy (.tuple elemTys) st1.subst
      let mut curSt := { st1 with subst := s' }
      let mut tpats : List TPat := []
      let mut binds : List LocalBinding := []
      for (ep, ety) in elems.zip elemTys do
        let ((tp, bs), stNext) <- checkPat fuel' tenv irrefutableOnly ep ety curSt
        curSt := stNext
        tpats := tpats ++ [tp]
        binds := bs ++ binds
      return ((.tuple tpats (.tuple elemTys) sp, binds), curSt)
    | .ctor cname args sp =>
      match tenv.findCtor cname with
      | none => throw { span := sp, message := s!"unknown constructor `{cname}`" }
      | some cinfo =>
        if irrefutableOnly then
          match tenv.findAdt cinfo.typeName with
          | some adt =>
            if adt.ctors.length != 1 then
              throw { span := sp, message := s!"refutable constructor pattern `{cname}` (type `{adt.name}` has {adt.ctors.length} constructors) is not allowed in `let`, function, or lambda parameter; use exhaustive `case`" }
          | none => pure ()
        if args.length != cinfo.fieldTys.length then
          throw { span := sp, message := s!"constructor `{cname}` expects {cinfo.fieldTys.length} field(s), got {args.length}" }
        let (instArgs, st1) := freshTyVars cinfo.typeParams.length st
        let mapping := cinfo.typeParams.zip instArgs
        let resTy := InferTy.con cinfo.typeName instArgs
        let s' <- unify st1.rigidVars sp expectedTy resTy st1.subst
        let mut curSt := { st1 with subst := s' }
        let mut tpats : List TPat := []
        let mut binds : List LocalBinding := []
        for (ap, fty) in args.zip cinfo.fieldTys do
          let instFty := substVars mapping fty
          let ((tp, bs), stNext) <- checkPat fuel' tenv irrefutableOnly ap instFty curSt
          curSt := stNext
          tpats := tpats ++ [tp]
          binds := bs ++ binds
        return ((.ctor cname cinfo.typeName instArgs tpats resTy sp, binds), curSt)
    | .record tname fields hasRest sp =>
      match tenv.findRecord tname with
      | none => throw { span := sp, message := s!"unknown record type `{tname}`" }
      | some rinfo =>
        let (instArgs, st1) := freshTyVars rinfo.typeParams.length st
        let mapping := rinfo.typeParams.zip instArgs
        let resTy := InferTy.con rinfo.name instArgs
        let s' <- unify st1.rigidVars sp expectedTy resTy st1.subst
        let mut curSt := { st1 with subst := s' }
        let mut seenNames : List String := []
        let mut tfields : List (String × Nat × TPat) := []
        let mut binds : List LocalBinding := []
        for (fname, fpat) in fields do
          if seenNames.contains fname then
            throw { span := fpat.span, message := s!"duplicate field `{fname}` in record pattern `{tname}`" }
          seenNames := fname :: seenNames
          match rinfo.fields.findIdx? (fun (n, _) => n == fname) with
          | none => throw { span := fpat.span, message := s!"record `{tname}` has no field `{fname}`" }
          | some idx =>
            match rinfo.fields[idx]? with
            | none => throw { span := fpat.span, message := "internal record field index error" }
            | some (_, fty) =>
              let instFty := substVars mapping fty
              let ((tp, bs), stNext) <- checkPat fuel' tenv irrefutableOnly fpat instFty curSt
              curSt := stNext
              tfields := tfields ++ [(fname, idx, tp)]
              binds := bs ++ binds
        if !hasRest then
          for (rfName, _) in rinfo.fields do
            if !seenNames.contains rfName then
              throw { span := sp, message := s!"record pattern `{tname}` is missing field `{rfName}` (list it explicitly or add `, ..`)" }
        return ((.record rinfo.name instArgs tfields resTy sp, binds), curSt)

private def checkDuplicatePatVars (binds : List LocalBinding) : Except TypeError Unit := do
  let mut seen : List String := []
  for b in binds do
    if !isIgnoredName b.name then
      if seen.contains b.name then
        throw { span := b.span, message := s!"duplicate pattern binding `{b.name}`" }
      seen := b.name :: seen

/-- Convert a solved `InferTy` into Maranget's `MColTy`. -/
private def inferToMColTy (fuel : Nat) (s : Subst) (t : InferTy) : MColTy :=
  match fuel with
  | 0 => .other
  | fuel' + 1 =>
    match applySubst s t with
    | .bool => .bool
    | .unit => .unit
    | .int => .int
    | .char => .char
    | .byte => .byte
    | .float => .float
    | .tuple es => .tuple (es.map (inferToMColTy fuel' s))
    | .con n args => .nominal n (args.map (inferToMColTy fuel' s))
    | .fn _ _ | .tVar _ => .other

/-- Convert a `TPat` into Maranget's `MPat`. -/
private def tpatToMPat (fuel : Nat) (tenv : TypeEnv) (p : TPat) : MPat :=
  match fuel with
  | 0 => .wild
  | fuel' + 1 =>
    match p with
    | .wild _ _ | .var _ _ _ => .wild
    | .boolLit b _ => .con (.boolLit b) []
    | .intLit n _ => .con (.intLit n) []
    | .charLit c _ => .con (.charLit c) []
    | .unitLit _ => .con .unitLit []
    | .tuple es _ _ => .con (.tuple es.length) (es.map (tpatToMPat fuel' tenv))
    | .ctor cname _ _ args _ _ => .con (.adtCtor cname args.length) (args.map (tpatToMPat fuel' tenv))
    | .record tname _ fields _ _ =>
      match tenv.findRecord tname with
      | none => .wild
      | some rinfo =>
        let fnames := rinfo.fields.map Prod.fst
        let orderedArgs := fnames.map fun fn =>
          match fields.find? (fun (n, _, _) => n == fn) with
          | some (_, _, subP) => tpatToMPat fuel' tenv subP
          | none => .wild
        .con (.recordCtor tname fnames) orderedArgs

private def substInferToMCol (paramMap : List (Nat × MColTy)) : InferTy -> MColTy
  | .tVar id =>
    match paramMap.find? (fun (k, _) => k == id) with
    | some (_, mt) => mt
    | none => .other
  | .bool => .bool
  | .unit => .unit
  | .int => .int
  | .char => .char
  | .byte => .byte
  | .float => .float
  | .tuple es => .tuple (es.map (substInferToMCol paramMap))
  | .con n as => .nominal n (as.map (substInferToMCol paramMap))
  | .fn _ _ => .other

private def buildMarangetOracle (tenv : TypeEnv) : MarangetOracle :=
  { sigOf := fun colTy =>
      match colTy with
      | .bool => .finite [.boolLit true, .boolLit false]
      | .unit => .finite [.unitLit]
      | .tuple es => .finite [.tuple es.length]
      | .nominal name _ =>
        match tenv.findAdt name with
        | some adt => .finite (adt.ctors.map (fun c => .adtCtor c.name c.fieldTys.length))
        | none =>
          match tenv.findRecord name with
          | some r => .finite [.recordCtor r.name (r.fields.map Prod.fst)]
          | none => .infinite
      | .int | .char | .byte | .float | .other => .infinite
  , argTysOf := fun colTy c =>
      match colTy, c with
      | .tuple es, .tuple _ => es
      | .nominal name tyArgs, .adtCtor cname _ =>
        match tenv.findAdt name with
        | some adt =>
          match adt.ctors.find? (fun ci => ci.name == cname) with
          | some ci => ci.fieldTys.map (substInferToMCol (adt.typeParams.zip tyArgs))
          | none => []
        | none => []
      | .nominal name tyArgs, .recordCtor _ _ =>
        match tenv.findRecord name with
        | some r => r.fields.map (fun (_, fty) => substInferToMCol (r.typeParams.zip tyArgs) fty)
        | none => []
      | _, _ => []
  }

private def checkGuardExhaustiveness (guards : List GuardBranch) (span : Span) :
    Except TypeError Unit := do
  match guards with
  | [] => throw { span := span, message := "guard block must contain at least one branch" }
  | _ =>
    let rec walk : List GuardBranch -> Except TypeError Unit
      | [] => .ok ()
      | [last] =>
        match last.cond with
        | none => .ok ()
        | some _ =>
          throw { span := last.span, message := "guard block is not exhaustive: final branch must be `| otherwise -> ...`" }
      | g :: rest =>
        match g.cond with
        | none =>
          throw { span := g.span, message := "`otherwise` must be the final guard branch (subsequent guards are unreachable)" }
        | some _ => walk rest
    walk guards

private def collectAppSpine : Expr -> List Expr -> Expr × List Expr
  | .app f a _, acc => collectAppSpine f (a :: acc)
  | head, acc => (head, acc)

private def resolveRecordField (tenv : TypeEnv) (sp : Span) (targetTy : InferTy)
    (fieldName : String) (s : Subst) : Except TypeError ResolvedFieldStep := do
  match applySubst s targetTy with
  | .con rname rargs =>
    match tenv.findRecord rname with
    | none => throw { span := sp, message := s!"type `{rname}` is not a record (cannot access field `.{fieldName}`)" }
    | some rinfo =>
      match rinfo.fields.findIdx? (fun (n, _) => n == fieldName) with
      | none => throw { span := sp, message := s!"record `{rname}` has no field `{fieldName}`" }
      | some idx =>
        match rinfo.fields[idx]? with
        | none => throw { span := sp, message := "internal record field index error" }
        | some (_, rawFty) =>
          let mapping := rinfo.typeParams.zip rargs
          let instFty := substVars mapping rawFty
          return {
            recName := rname
            recArgs := rargs
            fieldName := fieldName
            fieldIdx := idx
            fieldTy := instFty
          }
  | other =>
    throw { span := sp, message := s!"cannot access field `.{fieldName}` on non-record type `{other.render}`" }

private def inferExpr (fuel : Nat) (tenv : TypeEnv) (tops : List (String × Scheme))
    (locals : List LocalBinding) (e : Expr) (st : TCState) :
    Except TypeError ((TExpr × InferTy) × TCState) := do
  match fuel with
  | 0 => throw { span := e.span, message := "internal typechecker recursion limit exceeded" }
  | fuel' + 1 =>
    match e with
    | .intLit n sp => return ((.intLit n sp, .int), st)
    | .floatLit f sp => return ((.floatLit f sp, .float), st)
    | .boolLit b sp => return ((.boolLit b sp, .bool), st)
    | .charLit c sp => return ((.charLit c sp, .char), st)
    | .unitLit sp => return ((.unitLit sp, .unit), st)
    | .hole lbl sp =>
      let (tv, st1) := freshTyVar st
      let envSnap := locals.map (fun b => (b.name, b.ty))
      let rec' : HoleRecord := { label := lbl, expected := tv, env := envSnap, span := sp }
      return ((.unitLit sp, tv), { st1 with holes := rec' :: st1.holes })
    | .var name sp =>
      match lookupLocal name locals with
      | some b =>
        return ((.localVar name b.ty sp, b.ty), { st with usedBinds := b.id :: st.usedBinds })
      | none =>
        match lookupTopScheme name tops with
        | some sc =>
          let ((instTy, instArgs), st1) := instantiateScheme sp sc st
          match instTy with
          | .fn _ _ =>
            -- Top-level function used as a first-class value (must be applied or passed to matching fn type)
            return ((.topRef name instArgs instTy sp, instTy), st1)
          | _ =>
            -- 0-argument top-level value/function: call immediately
            return ((.call (.topRef name instArgs (.fn [] instTy) sp) [] instTy sp, instTy), st1)
        | none =>
          throw { span := sp, message := s!"unbound identifier `{name}`" }
    | .qualVar modName member sp =>
      match lookupBuiltin? modName member with
      | some (op, bty) =>
        return ((.builtinRef op bty sp, bty), st)
      | none =>
        if member == "compare" then
          -- Check user `deriving (Ord)` types (ADT or record)
          let ordTy := InferTy.con "Ordering" []
          match tenv.findAdt modName with
          | some adt =>
            if !adt.hasOrd then
              throw { span := sp, message := s!"`{modName}` does not derive `Ord` (add `deriving (Ord)` to generate `{modName}.compare`)" }
            let (instArgs, st1) := freshTyVars adt.typeParams.length st
            let t := InferTy.con adt.name instArgs
            let cmpTy := InferTy.fn [t, t] ordTy
            return ((.derivedCompareRef adt.name instArgs cmpTy sp, cmpTy), st1)
          | none =>
            match tenv.findRecord modName with
            | some recInfo =>
              if !recInfo.hasOrd then
                throw { span := sp, message := s!"`{modName}` does not derive `Ord` (add `deriving (Ord)` to generate `{modName}.compare`)" }
              let (instArgs, st1) := freshTyVars recInfo.typeParams.length st
              let t := InferTy.con recInfo.name instArgs
              let cmpTy := InferTy.fn [t, t] ordTy
              return ((.derivedCompareRef recInfo.name instArgs cmpTy sp, cmpTy), st1)
            | none =>
              throw { span := sp, message := s!"unknown qualified identifier `{modName}.{member}`" }
        else
          throw { span := sp, message := s!"unknown qualified identifier `{modName}.{member}`" }
    | .ctor cname sp =>
      match tenv.findCtor cname with
      | none => throw { span := sp, message := s!"unknown constructor `{cname}`" }
      | some cinfo =>
        if !cinfo.fieldTys.isEmpty then
          throw { span := sp, message := s!"constructor `{cname}` expects {cinfo.fieldTys.length} argument(s) (Xylem has no implicit partial application)" }
        let (instArgs, st1) := freshTyVars cinfo.typeParams.length st
        let resTy := InferTy.con cinfo.typeName instArgs
        return ((.ctorVal cname cinfo.typeName instArgs [] resTy sp, resTy), st1)
    | .tuple elems sp =>
      let mut curSt := st
      let mut telems : List TExpr := []
      let mut etys : List InferTy := []
      for el in elems do
        let ((te, ty), st1) <- inferExpr fuel' tenv tops locals el curSt
        curSt := st1
        telems := telems ++ [te]
        etys := etys ++ [ty]
      let resTy := InferTy.tuple etys
      return ((.tupleLit telems resTy sp, resTy), curSt)
    | .recordLit tname fields sp =>
      match tenv.findRecord tname with
      | none => throw { span := sp, message := s!"unknown record type `{tname}`" }
      | some rinfo =>
        let (instArgs, st1) := freshTyVars rinfo.typeParams.length st
        let mapping := rinfo.typeParams.zip instArgs
        let resTy := InferTy.con rinfo.name instArgs
        let mut curSt := st1
        let mut provided : List (String × TExpr) := []
        for (fname, fexpr) in fields do
          if provided.any (fun (n, _) => n == fname) then
            throw { span := fexpr.span, message := s!"duplicate field `{fname}` in record `{tname}`" }
          match rinfo.fields.find? (fun (n, _) => n == fname) with
          | none => throw { span := fexpr.span, message := s!"record `{tname}` has no field `{fname}`" }
          | some (_, rawFty) =>
            let ((tf, fty), st2) <- inferExpr fuel' tenv tops locals fexpr curSt
            let instFty := substVars mapping rawFty
            let s' <- unify st2.rigidVars fexpr.span instFty fty st2.subst
            curSt := { st2 with subst := s' }
            provided := provided ++ [(fname, tf)]
        -- Reorder fields into declaration order and verify none are missing
        let mut ordered : List (String × TExpr) := []
        for (rfName, _) in rinfo.fields do
          match provided.find? (fun (n, _) => n == rfName) with
          | none => throw { span := sp, message := s!"record `{tname}` construction is missing field `{rfName}`" }
          | some pair => ordered := ordered ++ [pair]
        return ((.recordLit rinfo.name instArgs ordered resTy sp, resTy), curSt)
    | .fieldAccess target fieldName sp =>
      let ((ttarget, targetTy), st1) <- inferExpr fuel' tenv tops locals target st
      let step <- resolveRecordField tenv sp targetTy fieldName st1.subst
      return ((.fieldAccess ttarget step.recName step.recArgs step.fieldName step.fieldIdx step.fieldTy sp, step.fieldTy), st1)
    | .recordUpdate base updates sp =>
      let ((tbase, baseTy), st1) <- inferExpr fuel' tenv tops locals base st
      let (recName, recArgs) <-
        match applySubst st1.subst baseTy with
        | .con rn rargs =>
          match tenv.findRecord rn with
          | some _ => pure (rn, rargs)
          | none => throw { span := base.span, message := s!"cannot update non-record type `{rn}`" }
        | other => throw { span := base.span, message := s!"cannot update non-record type `{other.render}`" }
      let mut curSt := st1
      let mut resolvedUpdates : List (List ResolvedFieldStep × TExpr) := []
      let mut seenPaths : List (List String) := []
      for (path, valExpr) in updates do
        if seenPaths.contains path then
          throw { span := valExpr.span, message := s!"duplicate field update path `{String.intercalate "." path}`" }
        seenPaths := path :: seenPaths
        let mut curTy := baseTy
        let mut steps : List ResolvedFieldStep := []
        for seg in path do
          let step <- resolveRecordField tenv valExpr.span curTy seg curSt.subst
          steps := steps ++ [step]
          curTy := step.fieldTy
        let ((tval, valTy), st2) <- inferExpr fuel' tenv tops locals valExpr curSt
        let s' <- unify st2.rigidVars valExpr.span curTy valTy st2.subst
        curSt := { st2 with subst := s' }
        resolvedUpdates := resolvedUpdates ++ [(steps, tval)]
      return ((.recordUpdate tbase recName recArgs resolvedUpdates baseTy sp, baseTy), curSt)
    | .lambda params body sp =>
      let mut curSt := st
      let mut paramBinds : List LocalBinding := []
      let mut typedParams : List (TPat × InferTy) := []
      let mut paramTys : List InferTy := []
      for p in params do
        let (tv, st1) := freshTyVar curSt
        let ((tp, bs), st2) <- checkPat 64 tenv true p tv st1
        curSt := st2
        paramBinds := bs ++ paramBinds
        typedParams := typedParams ++ [(tp, tv)]
        paramTys := paramTys ++ [tv]
      checkDuplicatePatVars paramBinds
      let ((tbody, bodyTy), stEnd) <- inferExpr fuel' tenv tops (paramBinds ++ locals) body curSt
      checkUnused paramBinds stEnd
      let fnTy := InferTy.fn paramTys bodyTy
      return ((.lambda typedParams tbody fnTy sp, fnTy), stEnd)
    | .app _ _ sp =>
      let (head, args) := collectAppSpine e []
      match head with
      | .ctor cname csp =>
        match tenv.findCtor cname with
        | none => throw { span := csp, message := s!"unknown constructor `{cname}`" }
        | some cinfo =>
          if args.length != cinfo.fieldTys.length then
            throw { span := sp, message := s!"constructor `{cname}` expects {cinfo.fieldTys.length} argument(s), got {args.length}" }
          let (instArgs, st1) := freshTyVars cinfo.typeParams.length st
          let mapping := cinfo.typeParams.zip instArgs
          let resTy := InferTy.con cinfo.typeName instArgs
          let mut curSt := st1
          let mut targs : List TExpr := []
          for (a, fty) in args.zip cinfo.fieldTys do
            let ((ta, aTy), st2) <- inferExpr fuel' tenv tops locals a curSt
            let instFty := substVars mapping fty
            let s' <- unify st2.rigidVars a.span instFty aTy st2.subst
            curSt := { st2 with subst := s' }
            targs := targs ++ [ta]
          return ((.ctorVal cname cinfo.typeName instArgs targs resTy sp, resTy), curSt)
      | _ =>
        let ((thead, headTy), st1) <- inferExpr fuel' tenv tops locals head st
        let mut curSt := st1
        let mut targs : List TExpr := []
        let mut argTys : List InferTy := []
        for a in args do
          let ((ta, aTy), st2) <- inferExpr fuel' tenv tops locals a curSt
          curSt := st2
          targs := targs ++ [ta]
          argTys := argTys ++ [aTy]
        let (retTy, st3) := freshTyVar curSt
        let s' <- unify st3.rigidVars sp headTy (.fn argTys retTy) st3.subst
        return ((.call thead targs retTy sp, retTy), { st3 with subst := s' })
    | .unary op arg sp =>
      let ((targ, argTy), st1) <- inferExpr fuel' tenv tops locals arg st
      let reqTy := match op with | .neg => InferTy.int | .not => InferTy.bool
      let s' <- unify st1.rigidVars arg.span reqTy argTy st1.subst
      return ((.unary op targ reqTy sp, reqTy), { st1 with subst := s' })
    | .binary op lhs rhs sp =>
      let ((tlhs, lhsTy), st1) <- inferExpr fuel' tenv tops locals lhs st
      let ((trhs, rhsTy), st2) <- inferExpr fuel' tenv tops locals rhs st1
      match op with
      | .add | .sub | .mul | .div | .mod =>
        let s1 <- unify st2.rigidVars lhs.span .int lhsTy st2.subst
        let s2 <- unify st2.rigidVars rhs.span .int rhsTy s1
        return ((.binary op tlhs trhs .int .int sp, .int), { st2 with subst := s2 })
      | .lt | .le | .gt | .ge =>
        let s1 <- unify st2.rigidVars lhs.span .int lhsTy st2.subst
        let s2 <- unify st2.rigidVars rhs.span .int rhsTy s1
        return ((.binary op tlhs trhs .int .bool sp, .bool), { st2 with subst := s2 })
      | .and | .or =>
        let s1 <- unify st2.rigidVars lhs.span .bool lhsTy st2.subst
        let s2 <- unify st2.rigidVars rhs.span .bool rhsTy s1
        return ((.binary op tlhs trhs .bool .bool sp, .bool), { st2 with subst := s2 })
      | .eq | .neq =>
        let s1 <- unify st2.rigidVars sp lhsTy rhsTy st2.subst
        let eqC : EqConstraint := { ty := lhsTy, span := sp }
        let st3 := { st2 with subst := s1, eqChecks := eqC :: st2.eqChecks }
        return ((.binary op tlhs trhs lhsTy .bool sp, .bool), st3)
      | .pipe =>
        throw { span := sp, message := "internal error: `|>` was not desugared before typechecking" }
    | .letIn binds body sp =>
      let mut curLocals := locals
      let mut added : List LocalBinding := []
      let mut tbinds : List TLetBind := []
      let mut curSt := st
      for b in binds do
        let ((trhs, rhsTy), st1) <- inferExpr fuel' tenv tops curLocals b.rhs curSt
        let ((tpat, patBinds), st2) <- checkPat 64 tenv true b.pat rhsTy st1
        checkDuplicatePatVars patBinds
        curLocals := patBinds ++ curLocals
        added := patBinds ++ added
        tbinds := tbinds ++ [{ pat := tpat, patTy := rhsTy, rhs := trhs }]
        curSt := st2
      let ((tbody, bodyTy), st2) <- inferExpr fuel' tenv tops curLocals body curSt
      checkUnused added st2
      return ((.letIn tbinds tbody bodyTy sp, bodyTy), st2)
    | .caseGuards guards sp =>
      checkGuardExhaustiveness guards sp
      let (resTy, st0) := freshTyVar st
      let mut curSt := st0
      let mut tguards : List TGuardBranch := []
      for g in guards do
        let tcond <-
          match g.cond with
          | none => pure none
          | some c =>
            let ((tc, cTy), st1) <- inferExpr fuel' tenv tops locals c curSt
            let s' <- unify st1.rigidVars c.span .bool cTy st1.subst
            curSt := { st1 with subst := s' }
            pure (some tc)
        let ((tbody, bTy), st2) <- inferExpr fuel' tenv tops locals g.body curSt
        let s' <- unify st2.rigidVars g.body.span resTy bTy st2.subst
        curSt := { st2 with subst := s' }
        tguards := tguards ++ [{ cond := tcond, body := tbody }]
      return ((.caseGuards tguards resTy sp, resTy), curSt)
    | .caseOf scrut arms sp =>
      let ((tscrut, scrutTy), st0) <- inferExpr fuel' tenv tops locals scrut st
      let (resTy, st1) := freshTyVar st0
      let mut curSt := st1
      let mut tarms : List TCaseArm := []
      for arm in arms do
        let ((tpat, patBinds), st2) <- checkPat 64 tenv false arm.pat scrutTy curSt
        checkDuplicatePatVars patBinds
        curSt := st2
        let locals' := patBinds ++ locals
        match arm.body with
        | some bExpr =>
          let ((tbody, bTy), st3) <- inferExpr fuel' tenv tops locals' bExpr curSt
          let s' <- unify st3.rigidVars bExpr.span resTy bTy st3.subst
          curSt := { st3 with subst := s' }
          checkUnused patBinds curSt
          tarms := tarms ++ [{ pat := tpat, guards := [], body := some tbody }]
        | none =>
          checkGuardExhaustiveness arm.guards arm.span
          let mut tguards : List TGuardBranch := []
          for g in arm.guards do
            let tcond <-
              match g.cond with
              | none => pure none
              | some c =>
                let ((tc, cTy), stG1) <- inferExpr fuel' tenv tops locals' c curSt
                let s' <- unify stG1.rigidVars c.span .bool cTy stG1.subst
                curSt := { stG1 with subst := s' }
                pure (some tc)
            let ((tbody, bTy), stG2) <- inferExpr fuel' tenv tops locals' g.body curSt
            let s' <- unify stG2.rigidVars g.body.span resTy bTy stG2.subst
            curSt := { stG2 with subst := s' }
            tguards := tguards ++ [{ cond := tcond, body := tbody }]
          checkUnused patBinds curSt
          tarms := tarms ++ [{ pat := tpat, guards := tguards, body := none }]
      -- Run Maranget exhaustiveness & redundancy check on resolved scrutinee type!
      let resolvedScrut := applySubst curSt.subst scrutTy
      match resolvedScrut with
      | .fn _ _ => throw { span := sp, message := "cannot pattern match on a function value" }
      | .tVar _ => throw { span := sp, message := "cannot determine scrutinee type for `case` exhaustiveness check" }
      | _ =>
        let oracle := buildMarangetOracle tenv
        let colTy := inferToMColTy 64 curSt.subst scrutTy
        let mpats := tarms.map (fun a => tpatToMPat 64 tenv a.pat)
        match checkPatterns oracle colTy mpats with
        | .ok => pure ()
        | .redundantArm idx =>
          let armSp := match arms[idx]? with | some a => a.span | none => sp
          throw { span := armSp, message := "unreachable / redundant `case` arm" }
        | .missingPattern witness =>
          throw { span := sp, message := s!"non-exhaustive `case` expression: missing pattern `{witness}`" }
      return ((.caseOf tscrut scrutTy tarms resTy sp, resTy), curSt)

private def formatHoleError (h : HoleRecord) (s : Subst) : TypeError :=
  let lblStr := match h.label with
    | none => "_?"
    | some l => s!"_?{l}"
  let expStr := (applySubst s h.expected).render
  let scopeLines :=
    if h.env.isEmpty then
      "  in scope: (none)"
    else
      let items := h.env.reverse.map (fun (n, t) => s!"    {n} : {(applySubst s t).render}")
      "  in scope:\n" ++ String.intercalate "\n" items
  { span := h.span
  , message := s!"typed hole `{lblStr}`\n  expected type: {expStr}\n{scopeLines}"
  }

def typeCheckModule (m : Module) : Except TypeError TModule := do
  if m.layer == .ffi then
    throw { span := m.span, message := "`ffi` modules may only contain `foreign` declarations (implemented in Milestone 3)" }

  -- 1. Collect declarations and check duplicates.
  let mut dataDecls : List DataDecl := []
  let mut recordDecls : List RecordDecl := []
  let mut sigs : List SigDecl := []
  let mut fns : List FnDecl := []
  for d in m.decls do
    match d with
    | .dataDecl dd =>
      if dataDecls.any (fun x => x.name == dd.name) || recordDecls.any (fun x => x.name == dd.name) then
        throw { span := dd.span, message := s!"duplicate type declaration `{dd.name}`" }
      dataDecls := dataDecls ++ [dd]
    | .recordDecl rd =>
      if dataDecls.any (fun x => x.name == rd.name) || recordDecls.any (fun x => x.name == rd.name) then
        throw { span := rd.span, message := s!"duplicate type declaration `{rd.name}`" }
      recordDecls := recordDecls ++ [rd]
    | .sig s =>
      if sigs.any (fun x => x.name == s.name) then
        throw { span := s.span, message := s!"duplicate type signature for `{s.name}`" }
      sigs := sigs ++ [s]
    | .fn f =>
      if fns.any (fun x => x.name == f.name) then
        throw { span := f.span, message := s!"duplicate definition of `{f.name}`" }
      fns := fns ++ [f]

  -- 2. Register type names (placeholders first so recursive & mutually recursive types resolve).
  let mut tenv : TypeEnv := preludeTypeEnv
  let builtinTypeNames := ["Int", "Byte", "Float", "Bool", "Char", "Unit", "Ordering", "Maybe", "Result"]
  for dd in dataDecls do
    if builtinTypeNames.contains dd.name then
      throw { span := dd.span, message := s!"cannot redefine built-in type `{dd.name}`" }
    let tparams := (List.range dd.typeParams.length)
    let hasEq := dd.derivings.contains .eq
    let hasOrd := dd.derivings.contains .ord
    tenv := { tenv with adts := tenv.adts ++ [{ name := dd.name, typeParams := tparams, ctors := [], hasEq := hasEq, hasOrd := hasOrd, isBuiltin := false }] }
  for rd in recordDecls do
    if builtinTypeNames.contains rd.name then
      throw { span := rd.span, message := s!"cannot redefine built-in type `{rd.name}`" }
    let tparams := (List.range rd.typeParams.length)
    let hasEq := rd.derivings.contains .eq
    let hasOrd := rd.derivings.contains .ord
    tenv := { tenv with records := tenv.records ++ [{ name := rd.name, typeParams := tparams, fields := [], hasEq := hasEq, hasOrd := hasOrd }] }

  -- 3. Resolve ADT constructors & Record fields.
  let mut seenCtors : List String := ["LT", "EQ", "GT", "Nothing", "Just", "Err", "Ok"]
  let mut resolvedAdts : List AdtInfo := preludeTypeEnv.adts
  for dd in dataDecls do
    let tvMap := dd.typeParams.zip (List.range dd.typeParams.length)
    let mut ctors : List CtorInfo := []
    let mut tag : Nat := 0
    for cd in dd.ctors do
      if seenCtors.contains cd.name then
        throw { span := cd.span, message := s!"duplicate constructor name `{cd.name}`" }
      seenCtors := cd.name :: seenCtors
      let mut ftys : List InferTy := []
      for fte in cd.fields do
        ftys := ftys ++ [<- parseTyExprToInfer tenv tvMap fte]
      ctors := ctors ++ [{
        name := cd.name
        tag := tag
        typeName := dd.name
        typeParams := List.range dd.typeParams.length
        fieldTys := ftys
      }]
      tag := tag + 1
    resolvedAdts := resolvedAdts ++ [{
      name := dd.name
      typeParams := List.range dd.typeParams.length
      ctors := ctors
      hasEq := dd.derivings.contains .eq
      hasOrd := dd.derivings.contains .ord
      isBuiltin := false
    }]

  let mut resolvedRecords : List RecordInfo := []
  for rd in recordDecls do
    let tvMap := rd.typeParams.zip (List.range rd.typeParams.length)
    let mut rfields : List (String × InferTy) := []
    for fd in rd.fields do
      if rfields.any (fun (n, _) => n == fd.name) then
        throw { span := fd.span, message := s!"duplicate field `{fd.name}` in record `{rd.name}`" }
      let fty <- parseTyExprToInfer tenv tvMap fd.ty
      rfields := rfields ++ [(fd.name, fty)]
    resolvedRecords := resolvedRecords ++ [{
      name := rd.name
      typeParams := List.range rd.typeParams.length
      fields := rfields
      hasEq := rd.derivings.contains .eq
      hasOrd := rd.derivings.contains .ord
    }]

  tenv := { adts := resolvedAdts, records := resolvedRecords }

  -- 4. Validate `deriving (Eq)` and `deriving (Ord)` on user types.
  for dd in dataDecls do
    if let some adt := tenv.findAdt dd.name then
      if adt.hasEq then
        for ci in adt.ctors do
          for fty in ci.fieldTys do
            let _ <- checkTypeSatisfiesEq tenv dd.span [] true fty
      if adt.hasOrd then
        if !adt.typeParams.isEmpty then
          throw { span := dd.span, message := s!"`deriving (Ord)` on generic type `{adt.name}` is not supported without type classes" }
        for ci in adt.ctors do
          for fty in ci.fieldTys do
            checkTypeSupportsOrd tenv dd.span fty
  for rd in recordDecls do
    if let some rinfo := tenv.findRecord rd.name then
      if rinfo.hasEq then
        for (_, fty) in rinfo.fields do
          let _ <- checkTypeSatisfiesEq tenv rd.span [] true fty
      if rinfo.hasOrd then
        if !rinfo.typeParams.isEmpty then
          throw { span := rd.span, message := s!"`deriving (Ord)` on generic record `{rinfo.name}` is not supported without type classes" }
        for (_, fty) in rinfo.fields do
          checkTypeSupportsOrd tenv rd.span fty

  -- 5. Check orphan signatures & exports.
  for s in sigs do
    if !fns.any (fun f => f.name == s.name) then
      throw { span := s.span, message := s!"type signature for `{s.name}` has no matching definition" }

  let mut exportNames : List String := []
  for ex in m.exports do
    if exportNames.contains ex.name then
      throw { span := ex.span, message := s!"duplicate export `{ex.name}`" }
    match ex.kind with
    | .value =>
      if !fns.any (fun f => f.name == ex.name) then
        throw { span := ex.span, message := s!"exported value `{ex.name}` is not defined in module `{m.name}`" }
    | .opaqueType | .openType =>
      if !dataDecls.any (fun d => d.name == ex.name) && !recordDecls.any (fun r => r.name == ex.name) then
        throw { span := ex.span, message := s!"exported type `{ex.name}` is not defined in module `{m.name}`" }
    exportNames := exportNames ++ [ex.name]

  -- 6. Build initial top-level function scheme environment (with pre-assigned fresh vars per fn).
  let mut st : TCState := { nextVar := 0, nextBindId := 0, rigidVars := [], subst := [], usedBinds := [], holes := [], eqChecks := [] }
  let mut fnPlan : List (FnDecl × List Nat × List InferTy × InferTy × Bool) := []
  let mut topEnv : List (String × Scheme) := []

  for f in fns do
    let sig? := sigs.find? (fun s => s.name == f.name)
    let isExported := exportNames.contains f.name
    match sig? with
    | some sig =>
      let tvNames := collectTyExprVars sig.ty
      let mut tvMap : List (String × Nat) := []
      let mut qVars : List Nat := []
      for tvn in tvNames do
        let vid := st.nextVar
        st := { st with nextVar := vid + 1 }
        tvMap := tvMap ++ [(tvn, vid)]
        qVars := qVars ++ [vid]
      let fullTy <- parseTyExprToInfer tenv tvMap sig.ty
      let (sigParams, sigRet) :=
        match fullTy with
        | .fn ps r => (ps, r)
        | other => ([], other)
      if sigParams.length != f.params.length then
        throw { span := f.span, message := s!"function `{f.name}` has {f.params.length} parameter(s), but its signature has {sigParams.length}" }
      let schemeTy := if sigParams.isEmpty then sigRet else InferTy.fn sigParams sigRet
      fnPlan := fnPlan ++ [(f, qVars, sigParams, sigRet, true)]
      topEnv := topEnv ++ [(f.name, { quantVars := qVars, eqVars := [], ty := schemeTy })]
    | none =>
      if m.layer == .core then
        throw { span := f.span, message := s!"explicit type signature required on `{f.name}` in `core` module" }
      if isExported then
        throw { span := f.span, message := s!"explicit type signature required on exported function `{f.name}`" }
      let (pTys, st1) := freshTyVars f.params.length st
      let (rTy, st2) := freshTyVar st1
      st := st2
      let schemeTy := if pTys.isEmpty then rTy else InferTy.fn pTys rTy
      fnPlan := fnPlan ++ [(f, [], pTys, rTy, false)]
      topEnv := topEnv ++ [(f.name, { quantVars := [], eqVars := [], ty := schemeTy })]

  -- 7. Typecheck each function body; collect per-function Eq requirements on quantified vars.
  let mut checkedFns : List TFn := []
  for (f, qVars, paramTys, retTy, hasSig) in fnPlan do
    st := { st with rigidVars := qVars }
    let eqStart := st.eqChecks.length
    let mut paramLocals : List LocalBinding := []
    let mut typedParams : List (TPat × InferTy) := []
    for (pat, pty) in f.params.zip paramTys do
      let ((tp, pBinds), st1) <- checkPat 64 tenv true pat pty st
      st := st1
      paramLocals := pBinds ++ paramLocals
      typedParams := typedParams ++ [(tp, pty)]
    checkDuplicatePatVars paramLocals

    let ((tbody, bodyTy), st1) <- inferExpr 2048 tenv topEnv paramLocals f.body st
    st := st1
    let s' <- unify st.rigidVars f.body.span retTy bodyTy st.subst
    st := { st with subst := s', rigidVars := [] }
    checkUnused paramLocals st

    -- Determine quantified vars & Eq-constrained vars for this function.
    let fnEqs := st.eqChecks.take (st.eqChecks.length - eqStart)
    let mut eqVars : List Nat := []
    if hasSig && !qVars.isEmpty then
      for eqc in fnEqs do
        let vs <- checkTypeSatisfiesEq tenv eqc.span st.subst true eqc.ty
        for v in vs do
          if qVars.contains v && !eqVars.contains v then
            eqVars := eqVars ++ [v]
      -- Update topEnv with discovered eqVars so subsequent callers check Eq on instantiations.
      topEnv := topEnv.map fun (n, sc) =>
        if n == f.name then (n, { sc with eqVars := eqVars }) else (n, sc)

    checkedFns := checkedFns ++ [{
      name := f.name
      quantVars := qVars
      eqVars := eqVars
      params := typedParams
      retTy := retTy
      body := tbody
      span := f.span
    }]

  -- 8. Report any compile-time typed holes with their solved types.
  match st.holes.reverse with
  | h :: _ => throw (formatHoleError h st.subst)
  | [] => pure ()

  -- 9. Validate all `Eq` constraints (allowing quantified vars that belong to generic signatures;
  --    concrete call sites will also be checked during monomorphization!).
  let allQuantVars := checkedFns.foldl (fun acc f => acc ++ f.quantVars) []
  for eqc in st.eqChecks do
    let reqVars <- checkTypeSatisfiesEq tenv eqc.span st.subst true eqc.ty
    for rv in reqVars do
      if !allQuantVars.contains rv then
        throw { span := eqc.span, message := s!"ambiguous operand type `?t{rv}` for `==` / `!=`" }

  return {
    layer := m.layer
    name := m.name
    exports := exportNames
    adts := tenv.adts
    records := tenv.records
    functions := checkedFns
    subst := st.subst
  }

end Xylem.Core
