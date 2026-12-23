namespace Xylem.Core

/-- Byte offset and 1-based line/column position within a source file. -/
structure Pos where
  offset : Nat
  line : Nat
  col : Nat
  deriving Repr, BEq, DecidableEq

/-- Half-open source span `[startPos, endPos)` within a source file. -/
structure Span where
  startPos : Pos
  endPos : Pos
  deriving Repr, BEq, DecidableEq

def Span.point (p : Pos) : Span :=
  { startPos := p, endPos := p }

def Pos.minByOffset (a b : Pos) : Pos :=
  if a.offset <= b.offset then a else b

def Pos.maxByOffset (a b : Pos) : Pos :=
  if a.offset <= b.offset then b else a

/-- Enclosing span covering both `a` and `b`. -/
def Span.merge (a b : Span) : Span :=
  { startPos := Pos.minByOffset a.startPos b.startPos
  , endPos := Pos.maxByOffset a.endPos b.endPos
  }

def Span.isWellFormed (s : Span) : Prop :=
  s.startPos.offset <= s.endPos.offset

theorem Span.point_wellFormed (p : Pos) : (Span.point p).isWellFormed := by
  simp [Span.point, Span.isWellFormed]

theorem Span.merge_self (s : Span) : Span.merge s s = s := by
  cases s with
  | mk sp ep =>
    simp [Span.merge, Pos.minByOffset, Pos.maxByOffset]

theorem Span.merge_wellFormed {a b : Span}
    (ha : a.isWellFormed) (hb : b.isWellFormed) :
    (Span.merge a b).isWellFormed := by
  unfold Span.isWellFormed at ha hb ⊢
  unfold Span.merge Pos.minByOffset Pos.maxByOffset
  dsimp only
  split <;> split <;> omega

end Xylem.Core
