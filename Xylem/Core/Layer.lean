namespace Xylem.Core

/-- Xylem's compiler-enforced 4-layer module architecture (SPEC.md Section 5.1). -/
inductive Layer where
  | core
  | format
  | shell
  | ffi
  deriving Repr, BEq, DecidableEq

def Layer.name : Layer -> String
  | .core => "core"
  | .format => "format"
  | .shell => "shell"
  | .ffi => "ffi"

/-- Strict import DAG permission matrix from SPEC.md Section 5.1. -/
def Layer.canImport : Layer -> Layer -> Bool
  | .core, .core => true
  | .core, _ => false
  | .format, .core => true
  | .format, .format => true
  | .format, _ => false
  | .shell, _ => true
  | .ffi, _ => false

/-- Whether runtime traps are permitted in unproved code of this layer. -/
def Layer.allowsRuntimeTraps : Layer -> Bool
  | .core => false
  | .format => true
  | .shell => true
  | .ffi => true

/-- Whether `partial` recursion and linear IO capabilities are allowed. -/
def Layer.allowsLinearIoAndPartial : Layer -> Bool
  | .shell => true
  | .core | .format | .ffi => false

/-- Whether `foreign` FFI declarations are allowed. -/
def Layer.allowsForeign : Layer -> Bool
  | .ffi => true
  | .core | .format | .shell => false

end Xylem.Core
