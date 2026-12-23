import Xylem.Core.Span

namespace Xylem.Core

/-!
Extrinsic Layer 1 proofs for `Xylem.Core.Span`.
-/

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
