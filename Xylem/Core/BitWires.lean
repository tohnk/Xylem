namespace Xylem.Core.BitWires

/-! Equality of fixed-width expressions by bit provenance. The inputs can be
    arbitrary (possibly correlated) words. No enumeration of their values,
    and no solver or word-layout heuristics. See `Proofs/Core/BitWires` for
    the correctness argument. -/
inductive Expr where
  | input (key : String)
  | lit (n : Nat)
  | low (width : Nat) (arg : Expr)
  | shl (k : Nat) (arg : Expr)
  | shr (k : Nat) (arg : Expr)
  | band (a b : Expr)
  | bor (a b : Expr)

inductive Wire where
  | bit (key : String) (index : Nat)
  | val (b : Bool)
  | gate (isAnd : Bool) (x y : Wire)
  deriving DecidableEq

-- A mask bit either erases a wire or passes it unchanged. Retain an
-- unsimplified gate for overlaps, never treat OR as disjoint addition.
def combine (isAnd : Bool) : Wire -> Wire -> Wire
  | .val b, y => if b == isAnd then y else .val b
  | x, .val b => if b == isAnd then x else .val b
  | x, y => .gate isAnd x y

def wire : Expr -> Nat -> Wire
  | .input key, i => .bit key i
  | .lit n, i => .val (n.testBit i)
  | .low w x, i => if i < w then wire x i else .val false
  | .shl k x, i => if k <= i then wire x (i - k) else .val false
  | .shr k x, i => wire x (k + i)
  | .band x y, i => combine true (wire x i) (wire y i)
  | .bor x y, i => combine false (wire x i) (wire y i)

def agree (width : Nat) (a b : Expr) : Bool :=
  (List.range width).all fun i => decide (wire a i = wire b i)

end Xylem.Core.BitWires
