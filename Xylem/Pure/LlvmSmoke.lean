namespace Xylem.Pure

/-- Minimal valid LLVM IR module returning a constant `i32` exit code,
    plus an external declaration for `@xylem_trap` to verify runtime linking. -/
def emitSmokeModule (exitCode : Int32) : String :=
  String.intercalate "\n"
    [ "; Xylem Milestone 0 smoke test module"
    , "declare void @xylem_trap(ptr)"
    , ""
    , "define i32 @main() {"
    , "entry:"
    , s!"  ret i32 {exitCode.toInt}"
    , "}"
    , ""
    ]

end Xylem.Pure
