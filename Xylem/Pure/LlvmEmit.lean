import Xylem.Core.CoreIr

namespace Xylem.Pure

open Xylem.Core

/-!
Layer 2 textual LLVM IR (`.ll`) emitter for Milestone 1 Typed ANF Core IR.
- Exhaustively matches every `CoreExpr`, `CoreBinOp`, `CoreUnOp`, `Atom`, and `Ty` constructor.
- Emits hardware overflow intrinsics (`llvm.sadd/ssub/smul.with.overflow.i64`) branching to `@xylem_trap`.
- Emits exact Euclidean `/` and `%` matching the kernel-verified `llvmEuclidFixup` formula
  (poison-free, zero `nsw` on fixup `add`/`sub`, trapping on `b == 0` and `(INT64_MIN, -1)`).
- Tracks actual end-of-branch basic blocks for valid LLVM SSA `phi` predecessors.
-/

private def llvmTy : Ty -> String
  | .int => "i64"
  | .bool => "i1"
  | .unit => "i8"
  | .fn _ _ => "ptr"

private def llvmFnName (name : String) : String :=
  s!"@xy_fn_{name}"

private def llvmParamName (name : String) : String :=
  s!"%p_{name}"

private structure EmitState where
  nextId : Nat
  currentBlock : String
  lines : List String -- reversed accumulator

private def emitLine (line : String) (st : EmitState) : EmitState :=
  { st with lines := line :: st.lines }

private def emitLabel (lbl : String) (st : EmitState) : EmitState :=
  { st with currentBlock := lbl, lines := s!"{lbl}:" :: st.lines }

private def freshReg (pfx : String) (st : EmitState) : String × EmitState :=
  (s!"%{pfx}{st.nextId}", { st with nextId := st.nextId + 1 })

private def freshLbl (pfx : String) (st : EmitState) : String × EmitState :=
  (s!"{pfx}_{st.nextId}", { st with nextId := st.nextId + 1 })

private abbrev VarMap := List (String × String)

private def lookupVar (name : String) : VarMap -> String
  | [] => s!"%MISSING_{name}"
  | (k, v) :: rest => if k == name then v else lookupVar name rest

private def renderAtom (vmap : VarMap) : Atom -> String
  | .intLit n => toString n
  | .boolLit true => "true"
  | .boolLit false => "false"
  | .unitLit => "0"
  | .var name _ => lookupVar name vmap

private def emitOverflowBin (intrinsic : String) (lhs rhs : String) (st : EmitState) :
    String × EmitState :=
  let (ovReg, st) := freshReg "ov" st
  let (valReg, st) := freshReg "val" st
  let (flagReg, st) := freshReg "flg" st
  let (trapLbl, st) := freshLbl "trap_ovf" st
  let (okLbl, st) := freshLbl "ok" st
  let st := emitLine s!"  {ovReg} = call \{ i64, i1 } @{intrinsic}(i64 {lhs}, i64 {rhs})" st
  let st := emitLine s!"  {valReg} = extractvalue \{ i64, i1 } {ovReg}, 0" st
  let st := emitLine s!"  {flagReg} = extractvalue \{ i64, i1 } {ovReg}, 1" st
  let st := emitLine s!"  br i1 {flagReg}, label %{trapLbl}, label %{okLbl}" st
  let st := emitLabel trapLbl st
  let st := emitLine "  call void @xylem_trap(ptr @.str.trap.ovf)" st
  let st := emitLine "  unreachable" st
  let st := emitLabel okLbl st
  (valReg, st)

/-- Emit checked Euclidean division/modulo matching `Xylem.Core.llvmEuclidFixup`.
    Traps on `rhs == 0` and `(INT64_MIN, -1)`. Uses poison-free `add`/`sub` (no `nsw`)
    with `select` so unused speculative lanes never produce poison. -/
private def emitEuclidDivMod (wantMod : Bool) (lhs rhs : String) (st : EmitState) :
    String × EmitState :=
  let (is0, st) := freshReg "is0" st
  let (trap0Lbl, st) := freshLbl "trap_div0" st
  let (chkOvfLbl, st) := freshLbl "chk_divovf" st
  let (isMin, st) := freshReg "ismin" st
  let (isM1, st) := freshReg "ism1" st
  let (isOvf, st) := freshReg "isovf" st
  let (trapOvfLbl, st) := freshLbl "trap_ovf" st
  let (doDivLbl, st) := freshLbl "do_div" st
  let (q0, st) := freshReg "q0" st
  let (r0, st) := freshReg "r0" st
  let (rNeg, st) := freshReg "rneg" st
  let (bPos, st) := freshReg "bpos" st
  let st := emitLine s!"  {is0} = icmp eq i64 {rhs}, 0" st
  let st := emitLine s!"  br i1 {is0}, label %{trap0Lbl}, label %{chkOvfLbl}" st
  let st := emitLabel trap0Lbl st
  let st := emitLine "  call void @xylem_trap(ptr @.str.trap.div0)" st
  let st := emitLine "  unreachable" st
  let st := emitLabel chkOvfLbl st
  let st := emitLine s!"  {isMin} = icmp eq i64 {lhs}, -9223372036854775808" st
  let st := emitLine s!"  {isM1} = icmp eq i64 {rhs}, -1" st
  let st := emitLine s!"  {isOvf} = and i1 {isMin}, {isM1}" st
  let st := emitLine s!"  br i1 {isOvf}, label %{trapOvfLbl}, label %{doDivLbl}" st
  let st := emitLabel trapOvfLbl st
  let st := emitLine "  call void @xylem_trap(ptr @.str.trap.ovf)" st
  let st := emitLine "  unreachable" st
  let st := emitLabel doDivLbl st
  let st := emitLine s!"  {q0} = sdiv i64 {lhs}, {rhs}" st
  let st := emitLine s!"  {r0} = srem i64 {lhs}, {rhs}" st
  let st := emitLine s!"  {rNeg} = icmp slt i64 {r0}, 0" st
  let st := emitLine s!"  {bPos} = icmp sgt i64 {rhs}, 0" st
  if !wantMod then
    let (qDec, st) := freshReg "qdec" st
    let (qInc, st) := freshReg "qinc" st
    let (qAdj, st) := freshReg "qadj" st
    let (qRes, st) := freshReg "qres" st
    let st := emitLine s!"  {qDec} = sub i64 {q0}, 1" st
    let st := emitLine s!"  {qInc} = add i64 {q0}, 1" st
    let st := emitLine s!"  {qAdj} = select i1 {bPos}, i64 {qDec}, i64 {qInc}" st
    let st := emitLine s!"  {qRes} = select i1 {rNeg}, i64 {qAdj}, i64 {q0}" st
    (qRes, st)
  else
    let (rAdd, st) := freshReg "radd" st
    let (rSub, st) := freshReg "rsub" st
    let (rAdj, st) := freshReg "radj" st
    let (rRes, st) := freshReg "rres" st
    let st := emitLine s!"  {rAdd} = add i64 {r0}, {rhs}" st
    let st := emitLine s!"  {rSub} = sub i64 {r0}, {rhs}" st
    let st := emitLine s!"  {rAdj} = select i1 {bPos}, i64 {rAdd}, i64 {rSub}" st
    let st := emitLine s!"  {rRes} = select i1 {rNeg}, i64 {rAdj}, i64 {r0}" st
    (rRes, st)

private def emitBinOp (op : CoreBinOp) (lhs rhs : String) (st : EmitState) :
    String × EmitState :=
  match op with
  | .add => emitOverflowBin "llvm.sadd.with.overflow.i64" lhs rhs st
  | .sub => emitOverflowBin "llvm.ssub.with.overflow.i64" lhs rhs st
  | .mul => emitOverflowBin "llvm.smul.with.overflow.i64" lhs rhs st
  | .div => emitEuclidDivMod false lhs rhs st
  | .mod => emitEuclidDivMod true lhs rhs st
  | .eqInt =>
    let (r, st) := freshReg "cmp" st
    (r, emitLine s!"  {r} = icmp eq i64 {lhs}, {rhs}" st)
  | .neqInt =>
    let (r, st) := freshReg "cmp" st
    (r, emitLine s!"  {r} = icmp ne i64 {lhs}, {rhs}" st)
  | .eqBool =>
    let (r, st) := freshReg "cmp" st
    (r, emitLine s!"  {r} = icmp eq i1 {lhs}, {rhs}" st)
  | .neqBool =>
    let (r, st) := freshReg "cmp" st
    (r, emitLine s!"  {r} = icmp ne i1 {lhs}, {rhs}" st)
  | .eqUnit => ("true", st)
  | .neqUnit => ("false", st)
  | .lt =>
    let (r, st) := freshReg "cmp" st
    (r, emitLine s!"  {r} = icmp slt i64 {lhs}, {rhs}" st)
  | .le =>
    let (r, st) := freshReg "cmp" st
    (r, emitLine s!"  {r} = icmp sle i64 {lhs}, {rhs}" st)
  | .gt =>
    let (r, st) := freshReg "cmp" st
    (r, emitLine s!"  {r} = icmp sgt i64 {lhs}, {rhs}" st)
  | .ge =>
    let (r, st) := freshReg "cmp" st
    (r, emitLine s!"  {r} = icmp sge i64 {lhs}, {rhs}" st)

private def emitExpr (fuel : Nat) (vmap : VarMap) (isTail : Bool) (expr : CoreExpr)
    (st : EmitState) : String × EmitState :=
  match fuel with
  | 0 => ("0", emitLine "  ; internal emit fuel exhausted" st)
  | fuel' + 1 =>
    match expr with
    | .atom a => (renderAtom vmap a, st)
    | .unary op arg _ =>
      let aStr := renderAtom vmap arg
      match op with
      | .neg => emitOverflowBin "llvm.ssub.with.overflow.i64" "0" aStr st
      | .not =>
        let (r, st) := freshReg "not" st
        (r, emitLine s!"  {r} = xor i1 {aStr}, true" st)
    | .binary op lhs rhs _ =>
      emitBinOp op (renderAtom vmap lhs) (renderAtom vmap rhs) st
    | .call fnName args retTy =>
      let argStrs := args.map (fun a => s!"{llvmTy a.ty} {renderAtom vmap a}")
      let (r, st) := freshReg "call" st
      let tailPrefix := if isTail then "tail " else ""
      let callLine := s!"  {r} = {tailPrefix}call {llvmTy retTy} {llvmFnName fnName}({String.intercalate ", " argStrs})"
      (r, emitLine callLine st)
    | .letVal name _ rhs body =>
      let (rhsReg, st1) := emitExpr fuel' vmap false rhs st
      emitExpr fuel' ((name, rhsReg) :: vmap) isTail body st1
    | .caseBool scrut onTrue onFalse resTy =>
      let scrutStr := renderAtom vmap scrut
      let (thenLbl, st) := freshLbl "then" st
      let (elseLbl, st) := freshLbl "else" st
      let (mergeLbl, st) := freshLbl "merge" st
      let st := emitLine s!"  br i1 {scrutStr}, label %{thenLbl}, label %{elseLbl}" st
      -- Emit `then` branch
      let st := emitLabel thenLbl st
      let (thenVal, st) := emitExpr fuel' vmap false onTrue st
      let thenEnd := st.currentBlock
      let st := emitLine s!"  br label %{mergeLbl}" st
      -- Emit `else` branch
      let st := emitLabel elseLbl st
      let (elseVal, st) := emitExpr fuel' vmap false onFalse st
      let elseEnd := st.currentBlock
      let st := emitLine s!"  br label %{mergeLbl}" st
      -- Emit merge block with `phi`
      let st := emitLabel mergeLbl st
      let (phiReg, st) := freshReg "phi" st
      let st := emitLine s!"  {phiReg} = phi {llvmTy resTy} [ {thenVal}, %{thenEnd} ], [ {elseVal}, %{elseEnd} ]" st
      (phiReg, st)
    | .caseInt scrut branches defaultBranch resTy =>
      match branches with
      | [] => emitExpr fuel' vmap isTail defaultBranch st
      | _ =>
        Id.run do
          let scrutStr := renderAtom vmap scrut
          let (defLbl, st0) := freshLbl "sw_def" st
          let (mergeLbl, st1) := freshLbl "sw_merge" st0
          let mut st := st1
          let mut labeledBranches : List (Int × String × CoreExpr) := []
          for (k, brExpr) in branches do
            let (lbl, st') := freshLbl "sw_arm" st
            st := st'
            labeledBranches := labeledBranches ++ [(k, lbl, brExpr)]
          let casesStr := String.intercalate " "
            (labeledBranches.map (fun (k, lbl, _) => s!"i64 {k}, label %{lbl}"))
          st := emitLine s!"  switch i64 {scrutStr}, label %{defLbl} [ {casesStr} ]" st
          let mut phiEntries : List (String × String) := []
          for (_, lbl, brExpr) in labeledBranches do
            st := emitLabel lbl st
            let (bVal, st') := emitExpr fuel' vmap false brExpr st
            let endBlk := st'.currentBlock
            st := emitLine s!"  br label %{mergeLbl}" st'
            phiEntries := phiEntries ++ [(bVal, endBlk)]
          st := emitLabel defLbl st
          let (defVal, st') := emitExpr fuel' vmap false defaultBranch st
          let defEnd := st'.currentBlock
          st := emitLine s!"  br label %{mergeLbl}" st'
          phiEntries := phiEntries ++ [(defVal, defEnd)]
          st := emitLabel mergeLbl st
          let (phiReg, st') := freshReg "phi" st
          let phiStr := String.intercalate ", "
            (phiEntries.map (fun (v, blk) => s!"[ {v}, %{blk} ]"))
          st := emitLine s!"  {phiReg} = phi {llvmTy resTy} {phiStr}" st'
          return (phiReg, st)

private def emitFunction (fn : CoreFn) : String :=
  let paramDefs := fn.params.map (fun (n, t) => s!"{llvmTy t} {llvmParamName n}")
  let initMap : VarMap := fn.params.map (fun (n, _) => (n, llvmParamName n))
  let header := s!"define {llvmTy fn.retTy} {llvmFnName fn.name}({String.intercalate ", " paramDefs}) \{"
  let st0 : EmitState := { nextId := 0, currentBlock := "entry", lines := ["entry:", header] }
  let (retVal, st1) := emitExpr 4096 initMap true fn.body st0
  let st2 := emitLine s!"  ret {llvmTy fn.retTy} {retVal}" st1
  let st3 := emitLine "}" st2
  String.intercalate "\n" st3.lines.reverse

private def emitMainWrapper (mainFn : CoreFn) : String :=
  let bodyLines : List String :=
    match mainFn.retTy with
    | .int =>
      [ "  %res = call i64 @xy_fn_main()"
      , "  call void @xylem_print_i64(i64 %res)"
      , "  ret i32 0"
      ]
    | .bool =>
      [ "  %res = call i1 @xy_fn_main()"
      , "  call void @xylem_print_bool(i1 %res)"
      , "  ret i32 0"
      ]
    | .unit =>
      [ "  %res = call i8 @xy_fn_main()"
      , "  call void @xylem_print_unit()"
      , "  ret i32 0"
      ]
    | .fn _ _ =>
      [ "  call void @xylem_trap(ptr @.str.trap.ovf)"
      , "  unreachable"
      ]
  String.intercalate "\n"
    ([ "define i32 @main() {"
     , "entry:"
     ] ++ bodyLines ++ [ "}" ])

/-- Emit a complete standalone LLVM IR module (`.ll`) from a Milestone 1 `CoreProgram`. -/
def emitLlvmModule (prog : CoreProgram) (includeMainWrapper : Bool := true) : String :=
  let preamble : List String :=
    [ s!"; Xylem compiled module: {prog.moduleName} (layer: {prog.layer.name})"
    , "@.str.trap.ovf = private unnamed_addr constant [17 x i8] c\"integer overflow\\00\""
    , "@.str.trap.div0 = private unnamed_addr constant [17 x i8] c\"division by zero\\00\""
    , ""
    , "declare void @xylem_trap(ptr) noreturn"
    , "declare void @xylem_print_i64(i64)"
    , "declare void @xylem_print_bool(i1)"
    , "declare void @xylem_print_unit()"
    , "declare { i64, i1 } @llvm.sadd.with.overflow.i64(i64, i64)"
    , "declare { i64, i1 } @llvm.ssub.with.overflow.i64(i64, i64)"
    , "declare { i64, i1 } @llvm.smul.with.overflow.i64(i64, i64)"
    , ""
    ]
  let fnBlocks := prog.functions.map emitFunction
  let mainBlock : List String :=
    if includeMainWrapper then
      match prog.functions.find? (fun f => f.name == "main" && f.params.isEmpty) with
      | some mf => [emitMainWrapper mf]
      | none => []
    else []
  String.intercalate "\n\n" (String.intercalate "\n" preamble :: (fnBlocks ++ mainBlock)) ++ "\n"

end Xylem.Pure
