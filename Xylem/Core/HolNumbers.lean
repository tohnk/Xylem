import Xylem.Core.HolKernel

namespace Xylem.Core

/-!
What the number and vector operations of a program mean in proofs. The HOL export and the parser of
`.hol` files share these definitions, so `e.hp - 5i32` is the same term in a program and in a theorem
about it.

- **`Byte`, `Int32`, `UInt32`, `UInt64`:** `a + b` is `ofInt (toInt a + toInt b)`, comparisons compare the
  values, and the trap condition is that the exact result fits (`HolFixedInt`).
- **`Float32`:** like `Float`, operations are rounded, not real arithmetic. The trap condition is
  that the result is finite. Selectors can be unfolded without reasoning about rounding.
- **`Vec2`, `Vec3`, `Vec4`:** records of `Float32` components. `Vec3.add` and the others are ordinary
  definitions, which `simp [Vec3.add]` unfolds.
-/

inductive HolNumOp where
  | add | sub | mul | div | mod
  deriving Repr, BEq, DecidableEq

def HolNumOp.name : HolNumOp -> String
  | .add => "add"
  | .sub => "sub"
  | .mul => "mul"
  | .div => "div"
  | .mod => "mod"

/-- The operation on exact integers. -/
def HolNumOp.onInt : HolNumOp -> HolTerm -> HolTerm -> HolTerm
  | .add => .add
  | .sub => .sub
  | .mul => .mul
  | .div => .ediv
  | .mod => .emod

/-! ### Vectors -/

def holVec (dim : Nat) : HolTy := .adt s!"Vec{dim}" []

def holVecDim? : HolTy -> Option Nat
  | .adt "Vec2" [] => some 2
  | .adt "Vec3" [] => some 3
  | .adt "Vec4" [] => some 4
  | _ => none

def vecComponentNames (dim : Nat) : List String := ["x", "y", "z", "w"].take dim

def vectorAdts : List HolAdtDef :=
  [2, 3, 4].map fun dim =>
    { name := s!"Vec{dim}", typeParams := [], recordFields := vecComponentNames dim
    , ctors := [{ name := s!"Vec{dim}", fieldTys := List.replicate dim holFloat32 }] }

def HolTerm.vecNew (dim : Nat) (comps : List HolTerm) : HolTerm :=
  .ctorApp s!"Vec{dim}" s!"Vec{dim}" comps (holVec dim)

private def vec3CrossOf (a b : List HolTerm) : List HolTerm :=
  match a, b with
  | [x1, y1, z1], [x2, y2, z2] =>
    let part (p q r s : HolTerm) := HolTerm.float32Bin "sub" (.float32Bin "mul" p q) (.float32Bin "mul" r s)
    [part y1 z2 z1 y2, part z1 x2 x1 z2, part x1 y2 y1 x2]
  | _, _ => []

/-- The components of `v`: computed as the runtime does if `v` is the result of a vector operation, and
    otherwise written like the projections of any other record. -/
def HolTerm.vecComps (dim : Nat) (v : HolTerm) : List HolTerm :=
  let project (v : HolTerm) : List HolTerm :=
    let used := freeVarNames 1024 v
    let binders := (List.range dim).map fun i => (freshAvoid s!"_rf{i}" used, holFloat32)
    binders.map fun (b, ty) => .matchCtor v s!"Vec{dim}" [(s!"Vec{dim}", binders, .var b ty)] ty
  match v with
  | .ctorApp _ _ comps _ => comps
  | .app (.const op _) a => if op == s!"Vec{dim}.neg" then (a.vecComps dim).map (.float32Un "neg") else project v
  | .app (.app (.const op _) a) b =>
    match op.splitOn "." with
    | [ns, member] =>
      if ns != s!"Vec{dim}" then project v
      else if member == "scale" then (a.vecComps dim).map (.float32Bin "mul" · b)
      else if member == "cross" then vec3CrossOf (a.vecComps dim) (b.vecComps dim)
      else if ["add", "sub", "mul", "div"].contains member then
        (a.vecComps dim).zipWith (HolTerm.float32Bin member) (b.vecComps dim)
      else project v
    | _ => project v
  | _ => project v

private def vecZip (op : String) (dim : Nat) (a b : HolTerm) : List HolTerm :=
  (a.vecComps dim).zipWith (HolTerm.float32Bin op) (b.vecComps dim)

private def vecDotBody (dim : Nat) (a b : HolTerm) : HolTerm :=
  match vecZip "mul" dim a b with
  | [] => .float32Lit "0.0" 0.0
  | first :: rest => rest.foldl (HolTerm.float32Bin "add") first

/-- `Vec3.add` and the other vector operations, in terms of `Float32` ones. -/
def vectorDefs : List HolFnDef :=
  let perDim := [2, 3, 4].flatMap fun dim =>
    let vec := holVec dim
    let a := HolTerm.var "a" vec
    let b := HolTerm.var "b" vec
    let s := HolTerm.var "s" holFloat32
    let binary (op : String) : HolFnDef :=
      { name := s!"Vec{dim}.{op}", params := [("a", vec), ("b", vec)], retTy := vec, body := .vecNew dim (vecZip op dim a b) }
    ["add", "sub", "mul", "div"].map binary ++
    [ { name := s!"Vec{dim}.neg", params := [("a", vec)], retTy := vec
      , body := .vecNew dim ((a.vecComps dim).map (.float32Un "neg")) }
    , { name := s!"Vec{dim}.scale", params := [("a", vec), ("s", holFloat32)], retTy := vec
      , body := .vecNew dim ((a.vecComps dim).map (.float32Bin "mul" · s)) }
    , { name := s!"Vec{dim}.dot", params := [("a", vec), ("b", vec)], retTy := holFloat32, body := vecDotBody dim a b }
    , { name := s!"Vec{dim}.length", params := [("a", vec)], retTy := holFloat32
      , body := .float32Un "sqrt" (vecDotBody dim a a) } ]
  let v3 := holVec 3
  perDim ++ [{ name := "Vec3.cross", params := [("a", v3), ("b", v3)], retTy := v3
             , body := .vecNew 3 (vec3CrossOf ((HolTerm.var "a" v3).vecComps 3) ((HolTerm.var "b" v3).vecComps 3)) }]

/-- These four primitives are comparisons followed by selection (first on a tie),
    not arithmetic. Keep the ordinary constant heads, including in higher-order
    uses. Proofs can unfold them just like `Vec2.add`. -/
def floatSelectDef (isF32 isMax : Bool) : HolFnDef :=
  let ty := if isF32 then holFloat32 else HolTy.float
  let a := HolTerm.var "a" ty
  let b := HolTerm.var "b" ty
  let le := if isF32 then HolTerm.float32Le else HolTerm.floatLe
  { name := (if isF32 then "Float32." else "Float.") ++ (if isMax then "max" else "min")
  , params := [("a", ty), ("b", ty)], retTy := ty
  , body := .ite (if isMax then le b a else le a b) a b }

def numericDefs : List HolFnDef :=
  vectorDefs ++ [false, true].flatMap fun f32 => [floatSelectDef f32 false, floatSelectDef f32 true]

/-! ### Operators -/

/-- The value of a fixed-width integer. A literal is its own value. -/
def HolTerm.fixedValue (f : HolFixedInt) (ty : HolTy) (t : HolTerm) : HolTerm :=
  match t with
  | .app (.const c _) (.intLit n) => if c == f.ofInt && f.lo <= n && n <= f.hi then .intLit n else .fixedToInt f ty t
  | _ => .fixedToInt f ty t

/-- `a op b` at the numeric or vector type `ty`. -/
def holNumBin? (op : HolNumOp) (ty : HolTy) (a b : HolTerm) : Option HolTerm :=
  match ty with
  | .int => some (op.onInt a b)
  | .float =>
    match op with
    | .add => some (.floatAdd a b)
    | .sub => some (.floatSub a b)
    | .mul => some (.floatMul a b)
    | .div => some (.floatDiv a b)
    | .mod => none
  | _ =>
    match holFixedInt? ty, holVecDim? ty with
    | some f, _ => some (.fixedOfInt f ty (op.onInt (a.fixedValue f ty) (b.fixedValue f ty)))
    | none, some dim =>
      if op == .mod then none else some (.app (.app (.const s!"Vec{dim}.{op.name}" (.arrow ty (.arrow ty ty))) a) b)
    | none, none => if ty == holFloat32 && op != .mod then some (.float32Bin op.name a b) else none

/-- `-a` at the numeric or vector type `ty`. -/
def holNumNeg? (ty : HolTy) (a : HolTerm) : Option HolTerm :=
  match ty with
  | .int => some (.neg a)
  | .float => some (.floatNeg a)
  | _ =>
    match holFixedInt? ty, holVecDim? ty with
    | some f, _ => if f.lo < 0 then some (.fixedOfInt f ty (.neg (a.fixedValue f ty))) else none
    | none, some dim => some (.app (.const s!"Vec{dim}.neg" (.arrow ty ty)) a)
    | none, none => if ty == holFloat32 then some (.float32Un "neg" a) else none

/-- `a < b` or, with `orEq`, `a <= b`. -/
def holNumLess? (orEq : Bool) (ty : HolTy) (a b : HolTerm) : Option HolTerm :=
  let onInt := if orEq then HolTerm.le else HolTerm.lt
  match ty with
  | .int => some (onInt a b)
  | .float => some (if orEq then .floatLe a b else .floatLt a b)
  | _ =>
    match holFixedInt? ty with
    | some f => some (onInt (a.fixedValue f ty) (b.fixedValue f ty))
    | none => if ty == holFloat32 then some (if orEq then .float32Le a b else .float32Lt a b) else none

/-- `a == b` in a program. Fixed-width integers are compared by value, which lets arithmetic use the result. -/
def holNumEq (ty : HolTy) (a b : HolTerm) : HolTerm :=
  -- String byte-match and bit proofs use equality at Byte, not Int.
  if ty == .byte then .eq a b else
  match holFixedInt? ty with
  | some f => .eq (a.fixedValue f ty) (b.fixedValue f ty)
  | none => .eq a b

/-! ### Trap conditions -/

private def allOf : List HolTerm -> HolTerm
  | [] => .boolLit true
  | [p] => p
  | p :: rest => .and p (allOf rest)

def HolTerm.inFixed (f : HolFixedInt) (n : HolTerm) : HolTerm :=
  .and (.le (.intLit f.lo) n) (.le n (.intLit f.hi))

/-- `b ≠ 0`, and not `lo / -1` for a signed type. -/
private def divides (lo : Int) (a b : HolTerm) : HolTerm :=
  let nonzero := HolTerm.neq b (.intLit 0)
  if lo < 0 then .and nonzero (.not (.and (.eq a (.intLit lo)) (.eq b (.intLit (-1))))) else nonzero

/-- When `a op b` cannot trap, with the kind of trap it rules out. -/
def holNumSafe? (op : HolNumOp) (ty : HolTy) (a b : HolTerm) : Option (String × HolTerm) :=
  let isDiv := op == .div || op == .mod
  match ty with
  | .int =>
    if isDiv then some ("div_by_zero", divides i64Min a b) else some ("int_overflow", .inI64 (op.onInt a b))
  | .byte =>
    let a := a.fixedValue byteFormat .byte
    let b := b.fixedValue byteFormat .byte
    match op with
    | .add | .mul => some ("byte_overflow", .le (op.onInt a b) (.intLit 255))
    | .sub => some ("byte_overflow", .le b a)
    | .div | .mod => some ("div_by_zero", .neq b (.intLit 0))
  | .float =>
    (holNumBin? op ty a b).map fun r =>
      ("float_finite", if isDiv then .and (.neq b (.floatLit "0.0" 0.0)) (.isFinite r) else .isFinite r)
  | _ =>
    match holFixedInt? ty, holVecDim? ty with
    | some f, _ =>
      let a := a.fixedValue f ty
      let b := b.fixedValue f ty
      if isDiv then some ("div_by_zero", divides f.lo a b) else some ("int_overflow", .inFixed f (op.onInt a b))
    | none, some dim =>
      if op == .mod then none
      else
        let nonzero := if isDiv then (b.vecComps dim).map (.neq · (.float32Lit "0.0" 0.0)) else []
        some ("float_finite", allOf (nonzero ++ (vecZip op.name dim a b).map .isFinite32))
    | none, none =>
      if ty == holFloat32 && op != .mod then
        let r := HolTerm.isFinite32 (.float32Bin op.name a b)
        some ("float_finite", if isDiv then .and (.neq b (.float32Lit "0.0" 0.0)) r else r)
      else none

/-- When `-a` cannot trap. -/
def holNegSafe? (ty : HolTy) (a : HolTerm) : Option (String × HolTerm) :=
  match ty with
  | .int => some ("int_overflow", .inI64 (.neg a))
  | .float => some ("float_finite", .isFinite (.floatNeg a))
  | _ =>
    match holFixedInt? ty, holVecDim? ty with
    | some f, _ => if f.lo < 0 then some ("int_overflow", .inFixed f (.neg (a.fixedValue f ty))) else none
    | none, some dim => some ("float_finite", allOf ((a.vecComps dim).map fun c => .isFinite32 (.float32Un "neg" c)))
    | none, none => if ty == holFloat32 then some ("float_finite", .isFinite32 (.float32Un "neg" a)) else none

/-- `Int32.quot` and `Int32.rem` divide like `/`. -/
def int32QuotSafe (a b : HolTerm) : HolTerm :=
  match holNumSafe? .div (.adt "Int32" []) a b with
  | some (_, safe) => safe
  | none => .boolLit false

def vecScaleSafe (dim : Nat) (v s : HolTerm) : HolTerm :=
  allOf ((v.vecComps dim).map fun c => .isFinite32 (.float32Bin "mul" c s))

def vecDotSafe (dim : Nat) (a b : HolTerm) : HolTerm := .isFinite32 (vecDotBody dim a b)

def vecLengthSafe (dim : Nat) (v : HolTerm) : HolTerm := .isFinite32 (.float32Un "sqrt" (vecDotBody dim v v))

def vec3CrossSafe (a b : HolTerm) : HolTerm := allOf ((vec3CrossOf (a.vecComps 3) (b.vecComps 3)).map .isFinite32)

/-! ### Conversions -/

/-- `fromInt n`, which is `Nothing` if `n` does not fit. -/
def fixedFromInt (ty : HolTy) (n : HolTerm) : Option HolTerm :=
  (holFixedInt? ty).map fun f =>
    let maybe := HolTy.adt "Maybe" [ty]
    .ite (.inFixed f n) (.ctorApp "Maybe" "Just" [.fixedOfInt f ty n] maybe) (.ctorApp "Maybe" "Nothing" [] maybe)

/-- `UInt64.toInt x`, which is `Nothing` if the value does not fit in an `Int`. -/
def uint64ToInt (x : HolTerm) : Option HolTerm :=
  let ty := HolTy.adt "UInt64" []
  (holFixedInt? ty).map fun f =>
    let value := x.fixedValue f ty
    let maybe := HolTy.adt "Maybe" [.int]
    .ite (.le value (.intLit i64Max)) (.ctorApp "Maybe" "Just" [value] maybe) (.ctorApp "Maybe" "Nothing" [] maybe)

/-- Built-in functions whose calls stand for a term made of simpler ones. -/
def numberCall? (name : String) (args : List HolTerm) : Option HolTerm :=
  match name, args with
  | "Vec2.new", [_, _] | "Vec3.new", [_, _, _] | "Vec4.new", [_, _, _, _] => some (.vecNew args.length args)
  | "Byte.fromInt", [n] => fixedFromInt .byte n
  | "Byte.add", [a, b] => holNumBin? .add .byte a b
  | "Byte.sub", [a, b] => holNumBin? .sub .byte a b
  | "Int32.fromInt", [n] => fixedFromInt (.adt "Int32" []) n
  | "UInt32.fromInt", [n] => fixedFromInt (.adt "UInt32" []) n
  | "UInt64.fromInt", [n] => fixedFromInt (.adt "UInt64" []) n
  | "UInt64.toInt", [x] => uint64ToInt x
  | _, _ => none

/-- What is known about a parameter of type `ty` on entry: every `Float32` of a running program is finite. -/
def numberParamHyps (x : HolTerm) (ty : HolTy) : List HolTerm :=
  if ty == holFloat32 then [.isFinite32 x]
  else match holVecDim? ty with
    | some dim => (x.vecComps dim).map .isFinite32
    | none => []

end Xylem.Core
