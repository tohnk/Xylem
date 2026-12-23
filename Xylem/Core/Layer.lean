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

end Xylem.Core
