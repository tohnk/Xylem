import Xylem.Core.Span

namespace Xylem.Pure

open Xylem.Core

inductive Severity where
  | error
  | note
  deriving Repr, BEq, DecidableEq

structure Diag where
  severity : Severity
  file : String
  span : Span
  message : String
  deriving Repr, BEq, DecidableEq

def Severity.label : Severity -> String
  | .error => "error"
  | .note => "note"

def Diag.format (d : Diag) : String :=
  s!"{d.file}:{d.span.startPos.line}:{d.span.startPos.col}: {d.severity.label}: {d.message}"

def versionString : String :=
  "xylem 0.1.0 (milestone-2)"

def helpText : String :=
  String.intercalate "\n"
    [ "Usage: xylem <command> [args]"
    , ""
    , "Commands:"
    , "  check <file.xy>             Parse, typecheck, and lower to Core IR"
    , "  eval <file.xy>              Run Core IR reference interpreter on `main`"
    , "  emit-ll <file.xy> [-o out]  Emit and verify LLVM IR (.ll)"
    , "  build <file.xy> [-o out]    Compile to a native binary via opt + clang"
    , "  run <file.xy>               Compile into out/ and execute"
    , "  check-toolchain             Verify local opt/clang LLVM toolchain"
    , "  --version                   Print compiler version"
    , "  --help                      Show this help message"
    ]

end Xylem.Pure
