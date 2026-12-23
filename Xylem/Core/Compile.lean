import Xylem.Core.Parser
import Xylem.Core.TypeCheck
import Xylem.Core.Lower
import Xylem.Core.Eval

namespace Xylem.Core

/-!
Pure Layer 1 end-to-end frontend + lowering entry point:
`source text → lex → layout → parse → typecheck/exhaustiveness → Core IR (ANF)`.
-/

structure CompileError where
  span : Span
  message : String
  deriving Repr, BEq

def compileToCore (source : String) : Except CompileError CoreProgram := do
  let ast <-
    match parse source with
    | .ok m => .ok m
    | .error e => .error { span := e.span, message := e.message }
  let typed <-
    match typeCheckModule ast with
    | .ok tm => .ok tm
    | .error e => .error { span := e.span, message := e.message }
  match lowerModule typed with
  | .ok prog => .ok prog
  | .error e => .error { span := e.span, message := e.message }

end Xylem.Core
