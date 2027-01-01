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
  "xylem 0.1.0 (milestone-5)"

def helpText : String :=
  String.intercalate "\n"
    [ "Usage: xylem <command> [args]"
    , ""
    , "Commands:"
    , "  fmt [--check] [file.xy | directory ...]              Format Xylem sources or report changes without writing"
    , "  check <file1.xy> [file2.xy ...]                      Parse, 4-layer check, typecheck, ownership, totality, and lower"
    , "  verify [file1.xy ...] [--proof <mod.hol>]            Verify Layer 1 core / Layer 2 format obligations & theorems in LCF HOL"
    , "  verify --coverage [std | file1.xy ...]               Report strict readiness or public core standard library coverage"
    , "  hammer [file1.xy ...] [--proof <mod.hol>] [--timeout N] Run multi-solver Sledgehammer + LCF reconstruction on `by hammer` goals"
    , "  export-hol <file1.xy> [file2.xy ...]                 Export HOL theory and automatic trap/termination VCs"
    , "  eval <file1.xy> [file2.xy ...]                       Run Core IR reference interpreter on `main`"
    , "  emit-ll <file1.xy> [...] [-o out.ll]                 Emit and verify LLVM IR (.ll)"
    , "  build [file1.xy ...] [--c-shim f.c] [-o out]         Compile to a native binary via opt + clang (uses xylem.toml if no files)"
    , "  run <file1.xy> [...] [--c-shim f.c] [-o out]         Compile into out/ and execute (uses xylem.toml if no files)"
    , "  test [file1.xy ...] [--filter substr]                Discover and run `test_*` functions natively"
    , "  check-toolchain                                      Verify local opt/clang LLVM toolchain"
    , "  --version                                            Print compiler version"
    , "  --help                                               Show this help message"
    ]

end Xylem.Pure
