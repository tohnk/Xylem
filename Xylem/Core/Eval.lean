import Xylem.Core.CoreIr
import Xylem.Core.Int64

namespace Xylem.Core

/-!
Pure, total Core IR reference interpreter (SPEC.md Section 6 & Milestone 1).
- Exhaustively matches every Core IR constructor (zero `_ =>` wildcards).
- Uses the exact verified `Xylem.Core.Int64` operations so differential tests
  against LLVM-compiled native binaries catch any codegen/ABI/trap discrepancy.
-/

inductive Val where
  | int (n : Int)
  | bool (b : Bool)
  | unit
  deriving Repr, BEq, DecidableEq

def Val.render : Val -> String
  | .int n => toString n
  | .bool true => "True"
  | .bool false => "False"
  | .unit => "()"

inductive EvalResult where
  | ok (val : Val)
  | trap (reason : TrapReason)
  | outOfSteps
  | internalError (msg : String)
  deriving Repr, BEq, DecidableEq

private abbrev ValEnv := List (String × Val)

private def lookupVal (name : String) : ValEnv -> Option Val
  | [] => none
  | (k, v) :: rest => if k == name then some v else lookupVal name rest

private def lookupFn (name : String) : List CoreFn -> Option CoreFn
  | [] => none
  | f :: rest => if f.name == name then some f else lookupFn name rest

private def evalAtom (env : ValEnv) : Atom -> EvalResult
  | .intLit n => .ok (.int n)
  | .boolLit b => .ok (.bool b)
  | .unitLit => .ok .unit
  | .var name _ =>
    match lookupVal name env with
    | some v => .ok v
    | none => .internalError s!"unbound Core IR variable `{name}`"

private def liftIntResult : IntResult -> EvalResult
  | .ok n => .ok (.int n)
  | .trap r => .trap r

private def evalUnary (op : CoreUnOp) (v : Val) : EvalResult :=
  match op, v with
  | .neg, .int n => liftIntResult (i64Neg n)
  | .not, .bool b => .ok (.bool (!b))
  | .neg, .bool _ | .neg, .unit => .internalError "type error in Core IR unary neg"
  | .not, .int _ | .not, .unit => .internalError "type error in Core IR unary not"

private def evalBinary (op : CoreBinOp) (lhs rhs : Val) : EvalResult :=
  match op with
  | .add =>
    match lhs, rhs with
    | .int a, .int b => liftIntResult (i64Add a b)
    | _, _ => .internalError "type error in Core IR add"
  | .sub =>
    match lhs, rhs with
    | .int a, .int b => liftIntResult (i64Sub a b)
    | _, _ => .internalError "type error in Core IR sub"
  | .mul =>
    match lhs, rhs with
    | .int a, .int b => liftIntResult (i64Mul a b)
    | _, _ => .internalError "type error in Core IR mul"
  | .div =>
    match lhs, rhs with
    | .int a, .int b => liftIntResult (i64EDiv a b)
    | _, _ => .internalError "type error in Core IR div"
  | .mod =>
    match lhs, rhs with
    | .int a, .int b => liftIntResult (i64EMod a b)
    | _, _ => .internalError "type error in Core IR mod"
  | .eqInt =>
    match lhs, rhs with
    | .int a, .int b => .ok (.bool (a == b))
    | _, _ => .internalError "type error in Core IR eqInt"
  | .neqInt =>
    match lhs, rhs with
    | .int a, .int b => .ok (.bool (a != b))
    | _, _ => .internalError "type error in Core IR neqInt"
  | .eqBool =>
    match lhs, rhs with
    | .bool a, .bool b => .ok (.bool (a == b))
    | _, _ => .internalError "type error in Core IR eqBool"
  | .neqBool =>
    match lhs, rhs with
    | .bool a, .bool b => .ok (.bool (a != b))
    | _, _ => .internalError "type error in Core IR neqBool"
  | .eqUnit =>
    match lhs, rhs with
    | .unit, .unit => .ok (.bool true)
    | _, _ => .internalError "type error in Core IR eqUnit"
  | .neqUnit =>
    match lhs, rhs with
    | .unit, .unit => .ok (.bool false)
    | _, _ => .internalError "type error in Core IR neqUnit"
  | .lt =>
    match lhs, rhs with
    | .int a, .int b => .ok (.bool (a < b))
    | _, _ => .internalError "type error in Core IR lt"
  | .le =>
    match lhs, rhs with
    | .int a, .int b => .ok (.bool (a <= b))
    | _, _ => .internalError "type error in Core IR le"
  | .gt =>
    match lhs, rhs with
    | .int a, .int b => .ok (.bool (a > b))
    | _, _ => .internalError "type error in Core IR gt"
  | .ge =>
    match lhs, rhs with
    | .int a, .int b => .ok (.bool (a >= b))
    | _, _ => .internalError "type error in Core IR ge"

private def evalAtoms (env : ValEnv) (atoms : List Atom) (acc : List Val) :
    Except EvalResult (List Val) :=
  match atoms with
  | [] => .ok acc.reverse
  | a :: rest =>
    match evalAtom env a with
    | .ok v => evalAtoms env rest (v :: acc)
    | other => .error other

private def findIntBranch (n : Int) : List (Int × CoreExpr) -> Option CoreExpr
  | [] => none
  | (k, e) :: rest => if k == n then some e else findIntBranch n rest

def evalExpr (budget : Nat) (fns : List CoreFn) (env : ValEnv) (expr : CoreExpr) : EvalResult :=
  match budget with
  | 0 => .outOfSteps
  | budget' + 1 =>
    match expr with
    | .atom a => evalAtom env a
    | .unary op arg _ =>
      match evalAtom env arg with
      | .ok v => evalUnary op v
      | other => other
    | .binary op lhs rhs _ =>
      match evalAtom env lhs with
      | .ok lv =>
        match evalAtom env rhs with
        | .ok rv => evalBinary op lv rv
        | other => other
      | other => other
    | .call fnName args _ =>
      match lookupFn fnName fns with
      | none => .internalError s!"unknown function `{fnName}` in Core IR call"
      | some fn =>
        if args.length != fn.params.length then
          .internalError s!"arity mismatch calling `{fnName}`"
        else
          match evalAtoms env args [] with
          | .error res => res
          | .ok argVals =>
            let callEnv := (fn.params.map Prod.fst).zip argVals
            evalExpr budget' fns callEnv fn.body
    | .letVal name _ rhs body =>
      match evalExpr budget' fns env rhs with
      | .ok v => evalExpr budget' fns ((name, v) :: env) body
      | other => other
    | .caseBool scrut onTrue onFalse _ =>
      match evalAtom env scrut with
      | .ok (.bool true) => evalExpr budget' fns env onTrue
      | .ok (.bool false) => evalExpr budget' fns env onFalse
      | .ok (.int _) | .ok .unit => .internalError "non-Bool scrutinee in Core IR caseBool"
      | .trap r => .trap r
      | .outOfSteps => .outOfSteps
      | .internalError m => .internalError m
    | .caseInt scrut branches defaultBranch _ =>
      match evalAtom env scrut with
      | .ok (.int n) =>
        match findIntBranch n branches with
        | some branchExpr => evalExpr budget' fns env branchExpr
        | none => evalExpr budget' fns env defaultBranch
      | .ok (.bool _) | .ok .unit => .internalError "non-Int scrutinee in Core IR caseInt"
      | .trap r => .trap r
      | .outOfSteps => .outOfSteps
      | .internalError m => .internalError m

def evalMain (prog : CoreProgram) (budget : Nat := 200000) : EvalResult :=
  match lookupFn "main" prog.functions with
  | none => .internalError "program has no `main` function"
  | some mainFn =>
    if !mainFn.params.isEmpty then
      .internalError "`main` must take zero arguments in Milestone 1"
    else
      evalExpr budget prog.functions [] mainFn.body

end Xylem.Core
