import Xylem.Pure.Diag

namespace Xylem.Pure

/-!
Extrinsic Layer 2 (Spec-Light) structural proofs for `Xylem.Pure.Diag`.
-/

theorem Severity.label_nonempty (s : Severity) : (Severity.label s).isEmpty = false := by
  cases s <;> decide

theorem Severity.label_injective (a b : Severity) :
    Severity.label a = Severity.label b -> a = b := by
  cases a <;> cases b <;> decide

end Xylem.Pure
