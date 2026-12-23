import Xylem.Core.Layer

namespace Xylem.Core

/-!
Explicitly typed ANF Core IR (SPEC.md Section 6).
- Every binding, parameter, function, and expression carries its resolved concrete `Ty`.
- Syntactic `|>`, short-circuiting `&&`/`||`, and guard blocks are fully desugared.
- All compiler passes over Core IR match every constructor exhaustively (no `_ =>` wildcards).
-/

inductive Ty where
  | int
  | bool
  | unit
  | fn (params : List Ty) (ret : Ty)
  deriving Repr, BEq

def Ty.render : Ty -> String
  | .int => "Int"
  | .bool => "Bool"
  | .unit => "Unit"
  | .fn params ret =>
    let ps := params.map Ty.render
    String.intercalate " -> " (ps ++ [ret.render])

inductive CoreUnOp where
  | neg
  | not
  deriving Repr, BEq, DecidableEq

inductive CoreBinOp where
  | add
  | sub
  | mul
  | div
  | mod
  | eqInt
  | neqInt
  | eqBool
  | neqBool
  | eqUnit
  | neqUnit
  | lt
  | le
  | gt
  | ge
  deriving Repr, BEq, DecidableEq

/-- Pure atomic values (no computation, no traps). -/
inductive Atom where
  | intLit (val : Int)
  | boolLit (val : Bool)
  | unitLit
  | var (name : String) (ty : Ty)
  deriving Repr, BEq

def Atom.ty : Atom -> Ty
  | .intLit _ => .int
  | .boolLit _ => .bool
  | .unitLit => .unit
  | .var _ t => t

/-- Computations in ANF Core IR. -/
inductive CoreExpr where
  | atom (a : Atom)
  | unary (op : CoreUnOp) (arg : Atom) (ty : Ty)
  | binary (op : CoreBinOp) (lhs : Atom) (rhs : Atom) (ty : Ty)
  | call (fnName : String) (args : List Atom) (retTy : Ty)
  | letVal (name : String) (ty : Ty) (rhs : CoreExpr) (body : CoreExpr)
  | caseBool (scrut : Atom) (onTrue : CoreExpr) (onFalse : CoreExpr) (ty : Ty)
  | caseInt (scrut : Atom) (branches : List (Int × CoreExpr)) (defaultBranch : CoreExpr) (ty : Ty)
  deriving Repr, BEq

def CoreExpr.ty : CoreExpr -> Ty
  | .atom a => a.ty
  | .unary _ _ t => t
  | .binary _ _ _ t => t
  | .call _ _ t => t
  | .letVal _ _ _ body => body.ty
  | .caseBool _ _ _ t => t
  | .caseInt _ _ _ t => t

structure CoreFn where
  name : String
  params : List (String × Ty)
  retTy : Ty
  body : CoreExpr
  deriving Repr, BEq

structure CoreProgram where
  layer : Layer
  moduleName : String
  exports : List String
  functions : List CoreFn
  deriving Repr, BEq

end Xylem.Core
