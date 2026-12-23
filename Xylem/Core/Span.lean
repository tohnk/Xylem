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

end Xylem.Core
