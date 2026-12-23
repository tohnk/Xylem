namespace Xylem.Core

/-- Xylem's compiler-enforced 4-layer module architecture (SPEC.md Section 5.1). -/
inductive Layer where
  | core
  | pure
  | shell
  | ffi
  deriving Repr, BEq, DecidableEq

def Layer.name : Layer -> String
  | .core => "core"
  | .pure => "pure"
  | .shell => "shell"
  | .ffi => "ffi"

/-- Strict import DAG permission matrix from SPEC.md Section 5.1. -/
def Layer.canImport : Layer -> Layer -> Bool
  | .core, .core => true
  | .core, _ => false
  | .pure, .core => true
  | .pure, .pure => true
  | .pure, _ => false
  | .shell, _ => true
  | .ffi, _ => false

/-- Whether runtime traps are permitted in unproved code of this layer. -/
def Layer.allowsRuntimeTraps : Layer -> Bool
  | .core => false
  | .pure => true
  | .shell => true
  | .ffi => true

/-- Whether `partial` recursion and linear IO capabilities are allowed. -/
def Layer.allowsLinearIoAndPartial : Layer -> Bool
  | .shell => true
  | .core | .pure | .ffi => false

/-- Whether `foreign` FFI declarations are allowed. -/
def Layer.allowsForeign : Layer -> Bool
  | .ffi => true
  | .core | .pure | .shell => false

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
    (h : l = .core ∨ l = .pure) : Layer.allowsForeign l = false := by
  rcases h with rfl | rfl <;> rfl

end Xylem.Core
