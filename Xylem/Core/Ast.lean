import Xylem.Core.Span
import Xylem.Core.Layer
import Xylem.Core.Int64

namespace Xylem.Core

/-!
Surface AST for Xylem v1 (Milestone 3).
Adds:
  - String & Array literals (`"..."`, `[...]`)
  - Read-only borrow types (`&'a T`, elided `&T`) and expressions (`&x`, `&u.field`)
  - Explicit `copy expr`
  - `linear data`, `linear record`, and `linear a` kind annotations on type variables
  - Multi-module `import` declarations (`import Mod [as Alias] [exposing (...)]`)
  - `partial` function marker (Layer 3 `shell` only) and `foreign` declarations (Layer 4 `ffi` only)
-/

inductive DerivingItem where
  | eq
  | ord
  | hash
  | debug
  deriving Repr, BEq, DecidableEq

inductive TyExpr where
  | con (name : String) (lifetimes : List String) (args : List TyExpr) (span : Span)
  | var (name : String) (isLinear : Bool) (span : Span)
  | unit (span : Span)
  | tuple (elems : List TyExpr) (span : Span)
  | borrow (lifetime : Option String) (inner : TyExpr) (span : Span)
  | arrow (arg : TyExpr) (ret : TyExpr) (span : Span)
  | forallLt (lts : List String) (body : TyExpr) (span : Span)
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
  | fixedIntLit (width : IntWidth) (val : Int) (span : Span)
  | charLit (val : Char) (span : Span)
  | unitLit (span : Span)
  | tuple (elems : List Pat) (span : Span)
  | ctor (name : String) (args : List Pat) (span : Span)
  | record (typeName : String) (fields : List (String × Pat)) (hasRest : Bool) (span : Span)
  deriving Repr, BEq

inductive LetBindKind where
  | normal
  | tryBind
  | deferStmt
  | errdeferStmt
  deriving Repr, BEq

mutual
  inductive Expr where
    | intLit (val : Int) (span : Span)
    | int32Lit (val : Int) (span : Span)
    | uint32Lit (val : Nat) (span : Span)
    | uint64Lit (val : Nat) (span : Span)
    | byteLit (val : Nat) (span : Span)
    | floatLit (val : Float) (span : Span)
    | float32Lit (val : Float32) (span : Span)
    | boolLit (val : Bool) (span : Span)
    | charLit (val : Char) (span : Span)
    | stringLit (val : String) (span : Span)
    | unitLit (span : Span)
    | var (name : String) (span : Span)
    | qualVar (modName : String) (name : String) (span : Span)
    | ctor (name : String) (span : Span)
    | qualCtor (modName : String) (name : String) (span : Span)
    | hole (label : Option String) (span : Span)
    | tuple (elems : List Expr) (span : Span)
    | arrayLit (elems : List Expr) (span : Span)
    | recordLit (typeName : String) (fields : List (String × Expr)) (span : Span)
    | recordUpdate (base : Expr) (updates : List (List String × Expr)) (span : Span)
    | fieldAccess (target : Expr) (field : String) (span : Span)
    | borrow (target : Expr) (span : Span)
    | copyExpr (target : Expr) (span : Span)
    | lambda (params : List Pat) (body : Expr) (span : Span)
    | unary (op : UnOp) (arg : Expr) (span : Span)
    | binary (op : BinOp) (lhs : Expr) (rhs : Expr) (span : Span)
    | app (fn : Expr) (arg : Expr) (span : Span)
    | letIn (binds : List LetBind) (body : Expr) (span : Span)
    | caseOf (scrut : Expr) (arms : List CaseArm) (span : Span)
    | caseGuards (guards : List GuardBranch) (span : Span)
    -- The parser binds initializers with an ordinary surrounding let, in source order.
    | loopIn (label : Option String) (slots : List String) (decreases : Option Expr) (body : Expr) (span : Span)
    | recur (updates : List (String × Expr)) (span : Span)
    | tryExpr (inner : Expr) (span : Span)
    deriving Repr, BEq

  structure LetBind where
    pat : Pat
    rhs : Expr
    kind : LetBindKind := .normal
    span : Span
    deriving Repr, BEq

  structure GuardBranch where
    cond : Option Expr -- `none` represents `otherwise`
    body : Expr
    span : Span
    deriving Repr, BEq

  structure CaseArm where
    pat : Pat
    guards : List GuardBranch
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
  isLinear : Bool
  lifetimeParams : List String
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
  isLinear : Bool
  lifetimeParams : List String
  typeParams : List String
  fields : List RecordFieldDecl
  derivings : List DerivingItem
  span : Span
  deriving Repr, BEq

structure SigDecl where
  name : String
  eqConstraints : List String := []
  ordConstraints : List String := []
  hashConstraints : List String := []
  ty : TyExpr
  span : Span
  deriving Repr, BEq

structure FnDecl where
  name : String
  isPartial : Bool
  params : List Pat
  decreases : Option Expr := none
  body : Expr
  span : Span
  deriving Repr, BEq

/-- Layer 4 (`ffi`) foreign C function declaration:
    `foreign add_c "c_symbol_name" : Int -> Int -> Int` -/
structure ForeignDecl where
  name : String
  cSymbol : String
  ty : TyExpr
  span : Span
  deriving Repr, BEq

inductive Decl where
  | dataDecl (d : DataDecl)
  | recordDecl (r : RecordDecl)
  | sig (s : SigDecl)
  | fn (f : FnDecl)
  | foreignDecl (fd : ForeignDecl)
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

structure ImportDecl where
  moduleName : String
  aliasName : String -- defaults to last segment of `moduleName`
  exposingItems : List ExportItem
  span : Span
  deriving Repr, BEq

structure Module where
  layer : Layer
  name : String
  exports : List ExportItem
  imports : List ImportDecl
  decls : List Decl
  span : Span
  deriving Repr, BEq

def Expr.span : Expr -> Span
  | .intLit _ s => s
  | .int32Lit _ s => s
  | .uint32Lit _ s => s
  | .uint64Lit _ s => s
  | .byteLit _ s => s
  | .floatLit _ s => s
  | .float32Lit _ s => s
  | .boolLit _ s => s
  | .charLit _ s => s
  | .stringLit _ s => s
  | .unitLit s => s
  | .var _ s => s
  | .qualVar _ _ s => s
  | .ctor _ s => s
  | .qualCtor _ _ s => s
  | .hole _ s => s
  | .tuple _ s => s
  | .arrayLit _ s => s
  | .recordLit _ _ s => s
  | .recordUpdate _ _ s => s
  | .fieldAccess _ _ s => s
  | .borrow _ s => s
  | .copyExpr _ s => s
  | .lambda _ _ s => s
  | .unary _ _ s => s
  | .binary _ _ _ s => s
  | .app _ _ s => s
  | .letIn _ _ s => s
  | .caseOf _ _ s => s
  | .caseGuards _ s => s
  | .loopIn _ _ _ _ s | .recur _ s => s
  | .tryExpr _ s => s

def Pat.span : Pat -> Span
  | .wild s => s
  | .var _ s => s
  | .boolLit _ s => s
  | .intLit _ s => s
  | .fixedIntLit _ _ s => s
  | .charLit _ s => s
  | .unitLit s => s
  | .tuple _ s => s
  | .ctor _ _ s => s
  | .record _ _ _ s => s

def TyExpr.span : TyExpr -> Span
  | .con _ _ _ s => s
  | .var _ _ s => s
  | .unit s => s
  | .tuple _ s => s
  | .borrow _ _ s => s
  | .arrow _ _ s => s
  | .forallLt _ _ s => s
  | .paren _ s => s

end Xylem.Core
