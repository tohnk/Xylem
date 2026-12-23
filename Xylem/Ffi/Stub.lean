namespace Xylem.Ffi

/-!
Layer 4 (`ffi`) strict leaf module for the Xylem compiler itself.
Must never import `Xylem.Core`, `Xylem.Pure`, or `Xylem.Shell`.
Currently unused; C runtime shims for compiled Xylem binaries live in `runtime/`.
-/

def ffiLayerReady : Bool := true

end Xylem.Ffi
