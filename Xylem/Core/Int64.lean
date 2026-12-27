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

inductive TrapReason where
  | intOverflow
  | divByZero
  | nonFiniteFloat
  | byteOverflow
  | indexOutOfBounds
  | invalidHandle
  | unreachable
  deriving Repr, BEq, DecidableEq

def TrapReason.message : TrapReason -> String
  | .intOverflow => "integer overflow"
  | .divByZero => "division by zero"
  | .nonFiniteFloat => "non-finite float"
  | .byteOverflow => "byte overflow"
  | .indexOutOfBounds => "index out of bounds"
  | .invalidHandle => "invalid handle"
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

end Xylem.Core
