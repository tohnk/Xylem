import Xylem.Core.CoreIr
import Xylem.Core.Int64

namespace Xylem.Core

/-!
Pure, total Core IR reference interpreter (Milestone 2).
- Exhaustively matches every Core IR constructor (zero `_ =>` wildcards).
- Implements exact trapping `Int`, finite-only `Float` (trapping on `NaN`/`±Inf`),
  checked `Byte` (`0..255`), Unicode scalar `Char`, tuples, nominal records, ADTs,
  and uniform closures.
-/

inductive Val where
  | int (n : Int)
  | byte (n : Nat)
  | float (f : Float)
  | bool (b : Bool)
  | char (c : Char)
  | unit
  | tuple (elems : List Val)
  | record (monoName : String) (fields : List Val)
  | ctor (monoName : String) (tag : Nat) (fields : List Val)
  | closure (cloFnName : String) (captures : List Val)
  deriving Repr, BEq

def Val.render : Val -> String
  | .int n => toString n
  | .byte n => toString n
  | .float f => toString f
  | .bool true => "True"
  | .bool false => "False"
  | .char c => s!"'{c}'"
  | .unit => "()"
  | .tuple es => "(" ++ String.intercalate ", " (es.map Val.render) ++ ")"
  | .record name fs => s!"{name} \{ {String.intercalate ", " (fs.map Val.render)} }"
  | .ctor name tag fs =>
    if fs.isEmpty then s!"{name}#{tag}"
    else s!"{name}#{tag}({String.intercalate ", " (fs.map Val.render)})"
  | .closure name _ => s!"<closure {name}>"

inductive EvalResult where
  | ok (val : Val)
  | trap (reason : TrapReason)
  | outOfSteps
  | internalError (msg : String)
  deriving Repr, BEq

private abbrev ValEnv := List (String × Val)

private def lookupVal (name : String) : ValEnv -> Option Val
  | [] => none
  | (k, v) :: rest => if k == name then some v else lookupVal name rest

private def lookupFn (name : String) : List CoreFn -> Option CoreFn
  | [] => none
  | f :: rest => if f.name == name then some f else lookupFn name rest

private def lookupClo (name : String) : List CoreClosureFn -> Option CoreClosureFn
  | [] => none
  | c :: rest => if c.name == name then some c else lookupClo name rest

private def evalAtom (env : ValEnv) : Atom -> EvalResult
  | .intLit n => .ok (.int n)
  | .byteLit n => .ok (.byte n)
  | .floatLit f => .ok (.float f)
  | .boolLit b => .ok (.bool b)
  | .charLit c => .ok (.char c)
  | .unitLit => .ok .unit
  | .var name _ =>
    match lookupVal name env with
    | some v => .ok v
    | none => .internalError s!"unbound Core IR variable `{name}`"

private def liftIntResult : IntResult -> EvalResult
  | .ok n => .ok (.int n)
  | .trap r => .trap r

private def checkFiniteFloat (f : Float) : EvalResult :=
  if f.isNaN || f.isInf then .trap .nonFiniteFloat else .ok (.float f)

private def ordVal (cmp : Int) : Val :=
  let tag := if cmp < 0 then 0 else if cmp == 0 then 1 else 2
  .ctor "Ordering" tag []

private def evalUnary (op : CoreUnOp) (v : Val) (resTy : Ty) : EvalResult :=
  match op with
  | .neg =>
    match v with
    | .int n => liftIntResult (i64Neg n)
    | _ => .internalError "type error in Core IR unary neg"
  | .not =>
    match v with
    | .bool b => .ok (.bool (!b))
    | _ => .internalError "type error in Core IR unary not"
  | .floatNeg =>
    match v with
    | .float f => checkFiniteFloat (-f)
    | _ => .internalError "type error in Core IR floatNeg"
  | .floatAbs =>
    match v with
    | .float f => checkFiniteFloat (Float.abs f)
    | _ => .internalError "type error in Core IR floatAbs"
  | .floatSqrt =>
    match v with
    | .float f =>
      if f < 0.0 then .trap .nonFiniteFloat
      else checkFiniteFloat (Float.sqrt f)
    | _ => .internalError "type error in Core IR floatSqrt"
  | .floatFromInt =>
    match v with
    | .int n =>
      let f := if n >= 0 then Float.ofNat n.toNat else -(Float.ofNat (-n).toNat)
      checkFiniteFloat f
    | _ => .internalError "type error in Core IR floatFromInt"
  | .byteToInt =>
    match v with
    | .byte n => .ok (.int (Int.ofNat n))
    | _ => .internalError "type error in Core IR byteToInt"
  | .byteFromInt =>
    let mbName := match resTy with | .adt n => n | _ => "Maybe__Byte"
    match v with
    | .int n =>
      if 0 <= n && n <= 255 then .ok (.ctor mbName 1 [.byte n.toNat])
      else .ok (.ctor mbName 0 [])
    | _ => .internalError "type error in Core IR byteFromInt"
  | .charToInt =>
    match v with
    | .char c => .ok (.int (Int.ofNat c.toNat))
    | _ => .internalError "type error in Core IR charToInt"
  | .charFromInt =>
    let mcName := match resTy with | .adt n => n | _ => "Maybe__Char"
    match v with
    | .int n =>
      if 0 <= n && n <= 0x10FFFF && !(0xD800 <= n && n <= 0xDFFF) then
        .ok (.ctor mcName 1 [.char (Char.ofNat n.toNat)])
      else
        .ok (.ctor mcName 0 [])
    | _ => .internalError "type error in Core IR charFromInt"

private def evalBinary (op : CoreBinOp) (lhs rhs : Val) : EvalResult :=
  match op with
  | .add => match lhs, rhs with | .int a, .int b => liftIntResult (i64Add a b) | _, _ => .internalError "type error in add"
  | .sub => match lhs, rhs with | .int a, .int b => liftIntResult (i64Sub a b) | _, _ => .internalError "type error in sub"
  | .mul => match lhs, rhs with | .int a, .int b => liftIntResult (i64Mul a b) | _, _ => .internalError "type error in mul"
  | .div => match lhs, rhs with | .int a, .int b => liftIntResult (i64EDiv a b) | _, _ => .internalError "type error in div"
  | .mod => match lhs, rhs with | .int a, .int b => liftIntResult (i64EMod a b) | _, _ => .internalError "type error in mod"
  | .intQuot =>
    match lhs, rhs with
    | .int a, .int b =>
      if b == 0 then .trap .divByZero
      else if a == i64Min && b == -1 then .trap .intOverflow
      else liftIntResult (checkedI64 (Int.tdiv a b))
    | _, _ => .internalError "type error in intQuot"
  | .intRem =>
    match lhs, rhs with
    | .int a, .int b =>
      if b == 0 then .trap .divByZero
      else if a == i64Min && b == -1 then .trap .intOverflow
      else liftIntResult (checkedI64 (Int.tmod a b))
    | _, _ => .internalError "type error in intRem"
  | .intCompare =>
    match lhs, rhs with
    | .int a, .int b => .ok (ordVal (if a < b then -1 else if a == b then 0 else 1))
    | _, _ => .internalError "type error in intCompare"
  | .floatAdd => match lhs, rhs with | .float a, .float b => checkFiniteFloat (a + b) | _, _ => .internalError "type error in floatAdd"
  | .floatSub => match lhs, rhs with | .float a, .float b => checkFiniteFloat (a - b) | _, _ => .internalError "type error in floatSub"
  | .floatMul => match lhs, rhs with | .float a, .float b => checkFiniteFloat (a * b) | _, _ => .internalError "type error in floatMul"
  | .floatDiv => match lhs, rhs with | .float a, .float b => checkFiniteFloat (a / b) | _, _ => .internalError "type error in floatDiv"
  | .floatLt => match lhs, rhs with | .float a, .float b => .ok (.bool (a < b)) | _, _ => .internalError "type error in floatLt"
  | .floatLe => match lhs, rhs with | .float a, .float b => .ok (.bool (a <= b)) | _, _ => .internalError "type error in floatLe"
  | .floatGt => match lhs, rhs with | .float a, .float b => .ok (.bool (a > b)) | _, _ => .internalError "type error in floatGt"
  | .floatGe => match lhs, rhs with | .float a, .float b => .ok (.bool (a >= b)) | _, _ => .internalError "type error in floatGe"
  | .floatCompare =>
    match lhs, rhs with
    | .float a, .float b => .ok (ordVal (if a < b then -1 else if a == b then 0 else 1))
    | _, _ => .internalError "type error in floatCompare"
  | .byteAdd =>
    match lhs, rhs with
    | .byte a, .byte b => if a + b <= 255 then .ok (.byte (a + b)) else .trap .byteOverflow
    | _, _ => .internalError "type error in byteAdd"
  | .byteSub =>
    match lhs, rhs with
    | .byte a, .byte b => if a >= b then .ok (.byte (a - b)) else .trap .byteOverflow
    | _, _ => .internalError "type error in byteSub"
  | .byteCompare =>
    match lhs, rhs with
    | .byte a, .byte b => .ok (ordVal (if a < b then -1 else if a == b then 0 else 1))
    | _, _ => .internalError "type error in byteCompare"
  | .charCompare =>
    match lhs, rhs with
    | .char a, .char b => .ok (ordVal (if a.toNat < b.toNat then -1 else if a == b then 0 else 1))
    | _, _ => .internalError "type error in charCompare"
  | .boolCompare =>
    match lhs, rhs with
    | .bool a, .bool b =>
      let na := if a then 1 else 0
      let nb := if b then 1 else 0
      .ok (ordVal (if na < nb then -1 else if na == nb then 0 else 1))
    | _, _ => .internalError "type error in boolCompare"
  | .unitCompare =>
    match lhs, rhs with
    | .unit, .unit => .ok (ordVal 0)
    | _, _ => .internalError "type error in unitCompare"
  | .eqInt => match lhs, rhs with | .int a, .int b => .ok (.bool (a == b)) | _, _ => .internalError "type error in eqInt"
  | .neqInt => match lhs, rhs with | .int a, .int b => .ok (.bool (a != b)) | _, _ => .internalError "type error in neqInt"
  | .eqByte => match lhs, rhs with | .byte a, .byte b => .ok (.bool (a == b)) | _, _ => .internalError "type error in eqByte"
  | .neqByte => match lhs, rhs with | .byte a, .byte b => .ok (.bool (a != b)) | _, _ => .internalError "type error in neqByte"
  | .eqFloat => match lhs, rhs with | .float a, .float b => .ok (.bool (a == b)) | _, _ => .internalError "type error in eqFloat"
  | .neqFloat => match lhs, rhs with | .float a, .float b => .ok (.bool (a != b)) | _, _ => .internalError "type error in neqFloat"
  | .eqBool => match lhs, rhs with | .bool a, .bool b => .ok (.bool (a == b)) | _, _ => .internalError "type error in eqBool"
  | .neqBool => match lhs, rhs with | .bool a, .bool b => .ok (.bool (a != b)) | _, _ => .internalError "type error in neqBool"
  | .eqChar => match lhs, rhs with | .char a, .char b => .ok (.bool (a == b)) | _, _ => .internalError "type error in eqChar"
  | .neqChar => match lhs, rhs with | .char a, .char b => .ok (.bool (a != b)) | _, _ => .internalError "type error in neqChar"
  | .eqUnit => match lhs, rhs with | .unit, .unit => .ok (.bool true) | _, _ => .internalError "type error in eqUnit"
  | .neqUnit => match lhs, rhs with | .unit, .unit => .ok (.bool false) | _, _ => .internalError "type error in neqUnit"
  | .lt => match lhs, rhs with | .int a, .int b => .ok (.bool (a < b)) | _, _ => .internalError "type error in lt"
  | .le => match lhs, rhs with | .int a, .int b => .ok (.bool (a <= b)) | _, _ => .internalError "type error in le"
  | .gt => match lhs, rhs with | .int a, .int b => .ok (.bool (a > b)) | _, _ => .internalError "type error in gt"
  | .ge => match lhs, rhs with | .int a, .int b => .ok (.bool (a >= b)) | _, _ => .internalError "type error in ge"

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

def evalExpr (budget : Nat) (prog : CoreProgram) (env : ValEnv) (expr : CoreExpr) : EvalResult :=
  match budget with
  | 0 => .outOfSteps
  | budget' + 1 =>
    match expr with
    | .atom a => evalAtom env a
    | .unary op arg resTy =>
      match evalAtom env arg with
      | .ok v => evalUnary op v resTy
      | other => other
    | .binary op lhs rhs _ =>
      match evalAtom env lhs with
      | .ok lv =>
        match evalAtom env rhs with
        | .ok rv => evalBinary op lv rv
        | other => other
      | other => other
    | .callDirect fnName args _ =>
      match lookupFn fnName prog.functions with
      | none => .internalError s!"unknown function `{fnName}` in Core IR callDirect"
      | some fn =>
        if args.length != fn.params.length then
          .internalError s!"arity mismatch calling `{fnName}`"
        else
          match evalAtoms env args [] with
          | .error res => res
          | .ok argVals =>
            let callEnv := (fn.params.map Prod.fst).zip argVals
            evalExpr budget' prog callEnv fn.body
    | .makeClosure cloFnName captures _ =>
      match evalAtoms env captures [] with
      | .error res => res
      | .ok capVals => .ok (.closure cloFnName capVals)
    | .callClosure callee args _ =>
      match evalAtom env callee with
      | .ok (.closure cloFnName capVals) =>
        match lookupClo cloFnName prog.closures with
        | none => .internalError s!"unknown closure function `{cloFnName}`"
        | some clo =>
          if args.length != clo.params.length then
            .internalError s!"arity mismatch calling closure `{cloFnName}`"
          else
            match evalAtoms env args [] with
            | .error res => res
            | .ok argVals =>
              let capEnv := (clo.captures.map Prod.fst).zip capVals
              let paramEnv := (clo.params.map Prod.fst).zip argVals
              evalExpr budget' prog (paramEnv ++ capEnv) clo.body
      | .ok _ => .internalError "non-closure value in Core IR callClosure"
      | other => other
    | .makeTuple elems _ =>
      match evalAtoms env elems [] with
      | .error res => res
      | .ok vals => .ok (.tuple vals)
    | .tupleProj target idx _ =>
      match evalAtom env target with
      | .ok (.tuple vals) =>
        match vals[idx]? with
        | some v => .ok v
        | none => .internalError s!"tuple projection index {idx} out of bounds"
      | .ok _ => .internalError "non-tuple in tupleProj"
      | other => other
    | .makeRecord monoName fields _ =>
      match evalAtoms env fields [] with
      | .error res => res
      | .ok vals => .ok (.record monoName vals)
    | .recordProj target _ idx _ =>
      match evalAtom env target with
      | .ok (.record _ vals) =>
        match vals[idx]? with
        | some v => .ok v
        | none => .internalError s!"record projection index {idx} out of bounds"
      | .ok _ => .internalError "non-record in recordProj"
      | other => other
    | .makeCtor monoName tag fields _ =>
      match evalAtoms env fields [] with
      | .error res => res
      | .ok vals => .ok (.ctor monoName tag vals)
    | .ctorTag target _ =>
      match evalAtom env target with
      | .ok (.ctor _ tag _) => .ok (.int (Int.ofNat tag))
      | .ok _ => .internalError "non-ctor in ctorTag"
      | other => other
    | .ctorProj target _ _ idx _ =>
      match evalAtom env target with
      | .ok (.ctor _ _ vals) =>
        match vals[idx]? with
        | some v => .ok v
        | none => .internalError s!"ctor projection index {idx} out of bounds"
      | .ok _ => .internalError "non-ctor in ctorProj"
      | other => other
    | .letVal name _ rhs body =>
      match evalExpr budget' prog env rhs with
      | .ok v => evalExpr budget' prog ((name, v) :: env) body
      | other => other
    | .caseBool scrut onTrue onFalse _ =>
      match evalAtom env scrut with
      | .ok (.bool true) => evalExpr budget' prog env onTrue
      | .ok (.bool false) => evalExpr budget' prog env onFalse
      | .ok _ => .internalError "non-Bool scrutinee in Core IR caseBool"
      | .trap r => .trap r
      | .outOfSteps => .outOfSteps
      | .internalError m => .internalError m
    | .caseInt scrut branches defaultBranch _ =>
      match evalAtom env scrut with
      | .ok (.int n) =>
        match findIntBranch n branches with
        | some branchExpr => evalExpr budget' prog env branchExpr
        | none => evalExpr budget' prog env defaultBranch
      | .ok _ => .internalError "non-Int scrutinee in Core IR caseInt"
      | .trap r => .trap r
      | .outOfSteps => .outOfSteps
      | .internalError m => .internalError m
    | .trap reason _ => .trap reason

def evalMain (prog : CoreProgram) (budget : Nat := 300000) : EvalResult :=
  match lookupFn "main" prog.functions with
  | none => .internalError "program has no `main` function"
  | some mainFn =>
    if !mainFn.params.isEmpty then
      .internalError "`main` must take zero arguments"
    else
      evalExpr budget prog [] mainFn.body

end Xylem.Core
