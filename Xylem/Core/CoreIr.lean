import Xylem.Core.Layer
import Xylem.Core.Int64

namespace Xylem.Core

/-!
Monomorphic, explicitly typed ANF Core IR for Xylem v1 (Milestone 2).
- Every polymorphic function, ADT, and record has been monomorphized.
- Every lambda and first-class function reference is closure-converted into explicit
  `makeClosure` / `callClosure` with lifted `CoreClosureFn` definitions.
- Non-recursive single-constructor, single-field ADTs automatically receive `.unboxedWrapper`
  representation (zero allocation, zero tag overhead).
- Fieldless enums (e.g. `Ordering`, `Color`) receive `.fieldlessEnum` (bare `i32` tag).
- All passes over Core IR match every constructor exhaustively (no `_ =>` wildcards).
-/

inductive Ty where
  | int
  | byte
  | float
  | bool
  | char
  | unit
  | tuple (elems : List Ty)
  | adt (monoName : String)
  | record (monoName : String)
  | fn (params : List Ty) (ret : Ty)
  deriving Repr, BEq

def Ty.render : Ty -> String :=
  let rec go (fuel : Nat) (t : Ty) : String :=
    match fuel with
    | 0 => "..."
    | fuel' + 1 =>
      match t with
      | .int => "Int"
      | .byte => "Byte"
      | .float => "Float"
      | .bool => "Bool"
      | .char => "Char"
      | .unit => "Unit"
      | .tuple es => "(" ++ String.intercalate ", " (es.map (go fuel')) ++ ")"
      | .adt n => n
      | .record n => n
      | .fn params ret =>
        let ps := params.map (go fuel')
        String.intercalate " -> " (ps ++ [go fuel' ret])
  go 64

/-- Representation strategy chosen for each monomorphic ADT. -/
inductive AdtRepr where
  | fieldlessEnum
  | unboxedWrapper (innerTy : Ty)
  | boxedTagged
  deriving Repr, BEq

structure MonoCtor where
  name : String
  tag : Nat
  fields : List Ty
  deriving Repr, BEq

structure MonoAdt where
  monoName : String
  ctors : List MonoCtor
  repr : AdtRepr
  deriving Repr, BEq

structure MonoRecord where
  monoName : String
  fields : List (String × Ty)
  deriving Repr, BEq

inductive CoreUnOp where
  | neg
  | not
  | floatNeg
  | floatAbs
  | floatSqrt
  | floatFromInt
  | byteToInt
  | byteFromInt
  | charToInt
  | charFromInt
  deriving Repr, BEq, DecidableEq

inductive CoreBinOp where
  | add
  | sub
  | mul
  | div
  | mod
  | intQuot
  | intRem
  | intCompare
  | floatAdd
  | floatSub
  | floatMul
  | floatDiv
  | floatLt
  | floatLe
  | floatGt
  | floatGe
  | floatCompare
  | byteAdd
  | byteSub
  | byteCompare
  | charCompare
  | boolCompare
  | unitCompare
  | eqInt
  | neqInt
  | eqByte
  | neqByte
  | eqFloat
  | neqFloat
  | eqBool
  | neqBool
  | eqChar
  | neqChar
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
  | byteLit (val : Nat)
  | floatLit (val : Float)
  | boolLit (val : Bool)
  | charLit (val : Char)
  | unitLit
  | var (name : String) (ty : Ty)
  deriving Repr, BEq

def Atom.ty : Atom -> Ty
  | .intLit _ => .int
  | .byteLit _ => .byte
  | .floatLit _ => .float
  | .boolLit _ => .bool
  | .charLit _ => .char
  | .unitLit => .unit
  | .var _ t => t

/-- Computations in monomorphic ANF Core IR. -/
inductive CoreExpr where
  | atom (a : Atom)
  | unary (op : CoreUnOp) (arg : Atom) (ty : Ty)
  | binary (op : CoreBinOp) (lhs : Atom) (rhs : Atom) (ty : Ty)
  | callDirect (fnName : String) (args : List Atom) (retTy : Ty)
  | makeClosure (cloFnName : String) (captures : List Atom) (fnTy : Ty)
  | callClosure (callee : Atom) (args : List Atom) (retTy : Ty)
  | makeTuple (elems : List Atom) (ty : Ty)
  | tupleProj (target : Atom) (idx : Nat) (ty : Ty)
  | makeRecord (monoName : String) (fields : List Atom) (ty : Ty)
  | recordProj (target : Atom) (monoName : String) (idx : Nat) (ty : Ty)
  | makeCtor (monoName : String) (tag : Nat) (fields : List Atom) (ty : Ty)
  | ctorTag (target : Atom) (monoName : String)
  | ctorProj (target : Atom) (monoName : String) (tag : Nat) (idx : Nat) (ty : Ty)
  | letVal (name : String) (ty : Ty) (rhs : CoreExpr) (body : CoreExpr)
  | caseBool (scrut : Atom) (onTrue : CoreExpr) (onFalse : CoreExpr) (ty : Ty)
  | caseInt (scrut : Atom) (branches : List (Int × CoreExpr)) (defaultBranch : CoreExpr) (ty : Ty)
  | trap (reason : TrapReason) (ty : Ty)
  deriving Repr, BEq

def CoreExpr.ty : CoreExpr -> Ty
  | .atom a => a.ty
  | .unary _ _ t => t
  | .binary _ _ _ t => t
  | .callDirect _ _ t => t
  | .makeClosure _ _ t => t
  | .callClosure _ _ t => t
  | .makeTuple _ t => t
  | .tupleProj _ _ t => t
  | .makeRecord _ _ t => t
  | .recordProj _ _ _ t => t
  | .makeCtor _ _ _ t => t
  | .ctorTag _ _ => .int
  | .ctorProj _ _ _ _ t => t
  | .letVal _ _ _ body => body.ty
  | .caseBool _ _ _ t => t
  | .caseInt _ _ _ t => t
  | .trap _ t => t

structure CoreFn where
  name : String
  params : List (String × Ty)
  retTy : Ty
  body : CoreExpr
  deriving Repr, BEq

/-- Lifted closure body function: takes explicit capture fields + regular params. -/
structure CoreClosureFn where
  name : String
  captures : List (String × Ty)
  params : List (String × Ty)
  retTy : Ty
  body : CoreExpr
  deriving Repr, BEq

structure CoreProgram where
  layer : Layer
  moduleName : String
  exports : List String
  adts : List MonoAdt
  records : List MonoRecord
  functions : List CoreFn
  closures : List CoreClosureFn
  deriving Repr, BEq

end Xylem.Core
