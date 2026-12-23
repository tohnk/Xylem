import Xylem.Core.Span
import Xylem.Core.Layer

namespace Xylem.Core

/-!
Surface AST for Xylem v1 (Milestone 1 slice, designed cleanly for Milestone 2–4 growth).
-/

inductive TyExpr where
  | name (name : String) (span : Span)
  | unit (span : Span)
  | arrow (arg : TyExpr) (ret : TyExpr) (span : Span)
  deriving Repr, BEq

inductive UnOp where
  | neg
  | not
  deriving Repr, BEq, DecidableEq

inductive BinOp where
  | add
  | sub
  | mul
  | div
  | mod
  | eq
  | neq
  | lt
  | le
  | gt
  | ge
  | and
  | or
  | pipe
  deriving Repr, BEq, DecidableEq

inductive Pat where
  | wild (span : Span)
  | var (name : String) (span : Span)
  | boolLit (val : Bool) (span : Span)
  | intLit (val : Int) (span : Span)
  | unitLit (span : Span)
  deriving Repr, BEq

mutual
  inductive Expr where
    | intLit (val : Int) (span : Span)
    | boolLit (val : Bool) (span : Span)
    | unitLit (span : Span)
    | var (name : String) (span : Span)
    | hole (label : Option String) (span : Span)
    | unary (op : UnOp) (arg : Expr) (span : Span)
    | binary (op : BinOp) (lhs : Expr) (rhs : Expr) (span : Span)
    | app (fn : Expr) (arg : Expr) (span : Span)
    | letIn (binds : List LetBind) (body : Expr) (span : Span)
    | caseOf (scrut : Expr) (arms : List CaseArm) (span : Span)
    | caseGuards (guards : List GuardBranch) (span : Span)
    deriving Repr, BEq

  structure LetBind where
    pat : Pat
    rhs : Expr
    span : Span
    deriving Repr, BEq

  structure GuardBranch where
    cond : Option Expr -- `none` represents `otherwise`
    body : Expr
    span : Span
    deriving Repr, BEq

  structure CaseArm where
    pat : Pat
    guards : List GuardBranch -- empty => direct `body`, non-empty => guarded arm
    body : Option Expr
    span : Span
    deriving Repr, BEq
end

structure SigDecl where
  name : String
  ty : TyExpr
  span : Span
  deriving Repr, BEq

structure FnDecl where
  name : String
  params : List Pat
  body : Expr
  span : Span
  deriving Repr, BEq

inductive Decl where
  | sig (s : SigDecl)
  | fn (f : FnDecl)
  deriving Repr, BEq

structure ExportItem where
  name : String
  span : Span
  deriving Repr, BEq

structure Module where
  layer : Layer
  name : String
  exports : List ExportItem
  decls : List Decl
  span : Span
  deriving Repr, BEq

def Expr.span : Expr -> Span
  | .intLit _ s => s
  | .boolLit _ s => s
  | .unitLit s => s
  | .var _ s => s
  | .hole _ s => s
  | .unary _ _ s => s
  | .binary _ _ _ s => s
  | .app _ _ s => s
  | .letIn _ _ s => s
  | .caseOf _ _ s => s
  | .caseGuards _ s => s

def Pat.span : Pat -> Span
  | .wild s => s
  | .var _ s => s
  | .boolLit _ s => s
  | .intLit _ s => s
  | .unitLit s => s

def TyExpr.span : TyExpr -> Span
  | .name _ s => s
  | .unit s => s
  | .arrow _ _ s => s

end Xylem.Core
