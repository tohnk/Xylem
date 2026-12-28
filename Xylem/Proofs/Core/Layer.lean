import Xylem.Core.Layer

namespace Xylem.Core

/-!
Extrinsic Layer 1 proofs for `Xylem.Core.Layer` (4-layer import DAG & permission matrix).
-/

theorem Layer.core_only_imports_core (target : Layer) :
    Layer.canImport .core target = true <-> target = .core := by
  cases target <;> simp [Layer.canImport]

theorem Layer.ffi_is_strict_leaf (target : Layer) :
    Layer.canImport .ffi target = false := by
  cases target <;> rfl

theorem Layer.only_shell_imports_ffi (src : Layer) :
    Layer.canImport src .ffi = true <-> src = .shell := by
  cases src <;> simp [Layer.canImport]

theorem Layer.core_is_trap_free : Layer.allowsRuntimeTraps .core = false := rfl

theorem Layer.pure_layers_forbid_foreign (l : Layer)
    (h : l = .core ∨ l = .format) : Layer.allowsForeign l = false := by
  rcases h with rfl | rfl <;> rfl

instance : LawfulBEq Layer where
  eq_of_beq {a b} h := by cases a <;> cases b <;> first | rfl | cases h
  rfl {a} := by cases a <;> rfl

end Xylem.Core
