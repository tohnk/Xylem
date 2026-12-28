namespace Xylem.Core

/-!
Exact 64-bit signed integer (`i64`) trapping semantics matching SPEC.md Section 3 & 5.3.
Extrinsic proofs of Euclidean division/modulo invariants and LLVM fixup equivalence live in
`Xylem/Proofs/Core/Int64.lean`.
-/

def i64Min : Int := -(2 ^ 63 : Int)
def i64Max : Int := (2 ^ 63 : Int) - 1

def inI64Range (n : Int) : Bool :=
  decide (i64Min <= n ∧ n <= i64Max)

def i32Min : Int := -(2 ^ 31 : Int)
def i32Max : Int := (2 ^ 31 : Int) - 1

def inI32Range (n : Int) : Bool :=
  decide (i32Min <= n ∧ n <= i32Max)

def u32Max : Nat := (2 ^ 32 : Nat) - 1
def u64Max : Nat := (2 ^ 64 : Nat) - 1

inductive TrapReason where
  | intOverflow
  | divByZero
  | invalidShift
  | nonFiniteFloat
  | byteOverflow
  | indexOutOfBounds
  | invalidHandle
  | assertionFailed
  | unreachable
  deriving Repr, BEq, DecidableEq

def TrapReason.message : TrapReason -> String
  | .intOverflow => "integer overflow"
  | .divByZero => "division by zero"
  | .invalidShift => "invalid shift amount"
  | .nonFiniteFloat => "non-finite float"
  | .byteOverflow => "byte overflow"
  | .indexOutOfBounds => "index out of bounds"
  | .invalidHandle => "invalid handle"
  | .assertionFailed => "assertion failed"
  | .unreachable => "unreachable pattern"

inductive IntResult where
  | ok (val : Int)
  | trap (reason : TrapReason)
  deriving Repr, BEq, DecidableEq

def checkedI64 (n : Int) : IntResult :=
  if inI64Range n then .ok n else .trap .intOverflow

def i64Add (a b : Int) : IntResult := checkedI64 (a + b)
def i64Sub (a b : Int) : IntResult := checkedI64 (a - b)
def i64Mul (a b : Int) : IntResult := checkedI64 (a * b)
def i64Neg (a : Int) : IntResult := checkedI64 (-a)

/-- Exact Euclidean division on `i64`: traps on `b == 0` or `(i64Min, -1)`. -/
def i64EDiv (a b : Int) : IntResult :=
  if b == 0 then
    .trap .divByZero
  else if a == i64Min && b == -1 then
    .trap .intOverflow
  else
    checkedI64 (a / b)

/-- Exact Euclidean remainder on `i64`: traps on `b == 0` or `(i64Min, -1)` to preserve
    `a == (a / b) * b + (a % b)` and match LLVM `srem` trap conditions. -/
def i64EMod (a b : Int) : IntResult :=
  if b == 0 then
    .trap .divByZero
  else if a == i64Min && b == -1 then
    .trap .intOverflow
  else
    checkedI64 (a % b)

def checkedI32 (n : Int) : IntResult :=
  if inI32Range n then .ok n else .trap .intOverflow

def i32Add (a b : Int) : IntResult := checkedI32 (a + b)
def i32Sub (a b : Int) : IntResult := checkedI32 (a - b)
def i32Mul (a b : Int) : IntResult := checkedI32 (a * b)
def i32Neg (a : Int) : IntResult := checkedI32 (-a)

def i32EDiv (a b : Int) : IntResult :=
  if b == 0 then .trap .divByZero
  else if a == i32Min && b == -1 then .trap .intOverflow
  else checkedI32 (a / b)

def i32EMod (a b : Int) : IntResult :=
  if b == 0 then .trap .divByZero
  else if a == i32Min && b == -1 then .trap .intOverflow
  else checkedI32 (a % b)

/-- Truncated-to-Euclidean fixup matching the exact instruction sequence emitted in LLVM IR
    after `q0 = sdiv a b` and `r0 = srem a b` (and after trapping on `b = 0` or `(i64Min, -1)`). -/
def llvmEuclidFixup (a b : Int) : Int × Int :=
  let q0 := Int.tdiv a b
  let r0 := Int.tmod a b
  if r0 < 0 then
    if b > 0 then (q0 - 1, r0 + b)
    else (q0 + 1, r0 - b)
  else
    (q0, r0)

inductive IntWidth where
  | i64
  | i32
  | u32
  | u64
  | u8
  deriving Repr, BEq, DecidableEq

def IntWidth.bitWidth : IntWidth -> Nat
  | .i64 => 64
  | .i32 => 32
  | .u32 => 32
  | .u64 => 64
  | .u8 => 8

def IntWidth.suffix : IntWidth -> String
  | .i64 => ""
  | .i32 => "i32"
  | .u32 => "u32"
  | .u64 => "u64"
  | .u8 => "u8"

/-- Total bit-population count over the low `width` bits of `u`. -/
def bitCountOnes (width : Nat) (u : Nat) : Nat :=
  let rec go : Nat -> Nat -> Nat -> Nat
    | 0, _, acc => acc
    | k + 1, v, acc => go k (v / 2) (acc + (v % 2))
  go width u 0

/-- Total leading-zero count over the low `width` bits of `u` (returns `width` when `u % 2^width == 0`). -/
def bitLeadingZeros (width : Nat) (u : Nat) : Nat :=
  let rec go : Nat -> Nat -> Nat
    | 0, acc => acc
    | k + 1, acc =>
      if (u / (2 ^ k)) % 2 == 1 then acc
      else go k (acc + 1)
  go width 0

/-- Total trailing-zero count over the low `width` bits of `u` (returns `width` when `u % 2^width == 0`). -/
def bitTrailingZeros (width : Nat) (u : Nat) : Nat :=
  let rec go : Nat -> Nat -> Nat -> Nat
    | 0, _, acc => acc
    | k + 1, v, acc =>
      if v % 2 == 1 then acc
      else go k (v / 2) (acc + 1)
  go width u 0

/-- Exact `width`-bit bitwise left rotate of unsigned bit pattern `u` by `0 <= n < width`. -/
def bitRotl (width : Nat) (u : Nat) (n : Nat) : Nat :=
  let mask := 2 ^ width
  let um := u % mask
  if n == 0 then um
  else (((um * (2 ^ n)) % mask) ||| (um / (2 ^ (width - n)))) % mask

/-- Exact `width`-bit bitwise right rotate of unsigned bit pattern `u` by `0 <= n < width`. -/
def bitRotr (width : Nat) (u : Nat) (n : Nat) : Nat :=
  let mask := 2 ^ width
  let um := u % mask
  if n == 0 then um
  else ((um / (2 ^ n)) ||| ((um * (2 ^ (width - n))) % mask)) % mask

/-- Exact `width`-bit arithmetic right shift of two's-complement bit pattern `u` by `0 <= n < width`. -/
def bitAshrBits (width : Nat) (isNeg : Bool) (u : Nat) (n : Nat) : Nat :=
  let mask := 2 ^ width
  let um := u % mask
  if n == 0 then um
  else
    let shifted := um / (2 ^ n)
    if isNeg then
      let signFill := (mask - 1) - (2 ^ (width - n) - 1)
      (shifted ||| signFill) % mask
    else
      shifted

inductive FloatMathUnOp where
  | sin
  | cos
  | tan
  | asin
  | acos
  | floor
  | ceil
  | round
  | exp
  | log
  deriving Repr, BEq, DecidableEq

inductive FloatMathBinOp where
  | atan2
  | min
  | max
  | pow
  deriving Repr, BEq, DecidableEq

end Xylem.Core
