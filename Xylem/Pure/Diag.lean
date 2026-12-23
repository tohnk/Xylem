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
  "xylem 0.1.0 (milestone-0)"

def helpText : String :=
  String.intercalate "\n"
    [ "Usage: xylem <command>"
    , ""
    , "Commands:"
    , "  check-toolchain   Verify local opt/clang LLVM toolchain"
    , "  --version         Print compiler version"
    , "  --help            Show this help message"
    ]

end Xylem.Pure
