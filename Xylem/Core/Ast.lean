import Xylem.Core.Span
import Xylem.Core.Layer

namespace Xylem.Core

/-!
Surface AST for Xylem v1 (Milestone 2: ADTs, nominal records + punning + nested updates,
tuples, explicit lambdas, finite-only Float, Byte, Char, deriving Eq/Ord, rank-1 generics).
-/

inductive DerivingItem where
  | eq
  | ord
  deriving Repr, BEq, DecidableEq

inductive TyExpr where
  | con (name : String) (args : List TyExpr) (span : Span)
  | var (name : String) (span : Span)
  | unit (span : Span)
  | tuple (elems : List TyExpr) (span : Span)
  | arrow (arg : TyExpr) (ret : TyExpr) (span : Span)
  | paren (inner : TyExpr) (span : Span)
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
  | charLit (val : Char) (span : Span)
  | unitLit (span : Span)
  | tuple (elems : List Pat) (span : Span)
  | ctor (name : String) (args : List Pat) (span : Span)
  | record (typeName : String) (fields : List (String × Pat)) (hasRest : Bool) (span : Span)
  deriving Repr, BEq

mutual
  inductive Expr where
    | intLit (val : Int) (span : Span)
    | floatLit (val : Float) (span : Span)
    | boolLit (val : Bool) (span : Span)
    | charLit (val : Char) (span : Span)
    | unitLit (span : Span)
    | var (name : String) (span : Span)
    | qualVar (modName : String) (name : String) (span : Span)
    | ctor (name : String) (span : Span)
    | hole (label : Option String) (span : Span)
    | tuple (elems : List Expr) (span : Span)
    | recordLit (typeName : String) (fields : List (String × Expr)) (span : Span)
    | recordUpdate (base : Expr) (updates : List (List String × Expr)) (span : Span)
    | fieldAccess (target : Expr) (field : String) (span : Span)
    | lambda (params : List Pat) (body : Expr) (span : Span)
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

structure CtorDecl where
  name : String
  fields : List TyExpr
  span : Span
  deriving Repr, BEq

structure DataDecl where
  name : String
  typeParams : List String
  ctors : List CtorDecl
  derivings : List DerivingItem
  span : Span
  deriving Repr, BEq

structure RecordFieldDecl where
  name : String
  ty : TyExpr
  span : Span
  deriving Repr, BEq

structure RecordDecl where
  name : String
  typeParams : List String
  fields : List RecordFieldDecl
  derivings : List DerivingItem
  span : Span
  deriving Repr, BEq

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
  | dataDecl (d : DataDecl)
  | recordDecl (r : RecordDecl)
  | sig (s : SigDecl)
  | fn (f : FnDecl)
  deriving Repr, BEq

inductive ExportKind where
  | value
  | opaqueType
  | openType -- `Type(..)`
  deriving Repr, BEq, DecidableEq

structure ExportItem where
  name : String
  kind : ExportKind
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
  | .floatLit _ s => s
  | .boolLit _ s => s
  | .charLit _ s => s
  | .unitLit s => s
  | .var _ s => s
  | .qualVar _ _ s => s
  | .ctor _ s => s
  | .hole _ s => s
  | .tuple _ s => s
  | .recordLit _ _ s => s
  | .recordUpdate _ _ s => s
  | .fieldAccess _ _ s => s
  | .lambda _ _ s => s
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
  | .charLit _ s => s
  | .unitLit s => s
  | .tuple _ s => s
  | .ctor _ _ s => s
  | .record _ _ _ s => s

def TyExpr.span : TyExpr -> Span
  | .con _ _ s => s
  | .var _ s => s
  | .unit s => s
  | .tuple _ s => s
  | .arrow _ _ s => s
  | .paren _ s => s

end Xylem.Core
