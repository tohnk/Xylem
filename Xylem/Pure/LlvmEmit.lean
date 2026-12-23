import Xylem.Core.CoreIr

namespace Xylem.Pure

open Xylem.Core

/-!
Layer 2 textual LLVM IR (`.ll`) emitter for Milestone 3 Monomorphic ANF Core IR.
- Exhaustively matches every `CoreExpr`, `CoreBinOp`, `CoreUnOp`, `Atom`, `Ty`, and `AdtRepr`.
- Lowers `Ty.borrow inner` identically to `inner` (erased lifetime), emitting `noalias` on
  uniquely owned affine pointer params and `readonly` on borrowed pointer params.
- Synthesizes deterministic `@xy_drop_<T>` and `@xy_clone_<T>` helpers plus closure vtables
  `{ ptr call_fn, ptr drop_env_fn, ptr clone_env_fn }` for leak-free closure drops & clones.
- Emits zero-check in-place `recordSetInPlace`, `Array` & `Arena` ops, strict UTF-8 `String`,
  Layer 3 linear IO (`Console`, `File`), Layer 4 `foreign` C declarations, and leak-check hook
  `@xylem_check_leaks_if_enabled()` in `@main`.
-/

private def hexDigit (n : Nat) : Char :=
  match n % 16 with
  | 0 => '0' | 1 => '1' | 2 => '2' | 3 => '3'
  | 4 => '4' | 5 => '5' | 6 => '6' | 7 => '7'
  | 8 => '8' | 9 => '9' | 10 => 'A' | 11 => 'B'
  | 12 => 'C' | 13 => 'D' | 14 => 'E' | _ => 'F'

private def formatLlvmDouble (f : Float) : String :=
  let bits : Nat := f.toBits.toNat
  let rec go (k : Nat) (v : Nat) (acc : List Char) : List Char :=
    match k with
    | 0 => acc
    | k' + 1 => go k' (v / 16) (hexDigit (v % 16) :: acc)
  "0x" ++ String.ofList (go 16 bits [])

private def formatLlvmBytes (bs : ByteArray) : String :=
  let hexByte (b : UInt8) : String :=
    let n := b.toNat
    s!"\\{hexDigit (n / 16)}{hexDigit (n % 16)}"
  let parts := bs.toList.map hexByte
  "c\"" ++ String.join parts ++ "\\00\""

def mangleLlvmTy : Ty -> String :=
  let rec go (fuel : Nat) (t : Ty) : String :=
    match fuel with
    | 0 => "X"
    | fuel' + 1 =>
      match t with
      | .int => "Int"
      | .byte => "Byte"
      | .float => "Float"
      | .bool => "Bool"
      | .char => "Char"
      | .string => "String"
      | .unit => "Unit"
      | .console => "Console"
      | .file => "File"
      | .array e => "Arr_" ++ go fuel' e ++ "_E"
      | .arena e => "Arn_" ++ go fuel' e ++ "_E"
      | .borrow inner => go fuel' inner
      | .tuple es => "Tup" ++ toString es.length ++ "_" ++ String.intercalate "_" (es.map (go fuel')) ++ "_E"
      | .adt n => n.replace "$" "_M_"
      | .record n => n.replace "$" "_M_"
      | .fn ps r => "Fn" ++ toString ps.length ++ "_" ++ String.intercalate "_" (ps.map (go fuel')) ++ "_R_" ++ go fuel' r ++ "_E"
  go 48

def findMonoAdt (prog : CoreProgram) (monoName : String) : Option MonoAdt :=
  prog.adts.find? (fun a => a.monoName == monoName)

def findMonoRecord (prog : CoreProgram) (monoName : String) : Option MonoRecord :=
  prog.records.find? (fun r => r.monoName == monoName)

def llvmTyLoop (fuel : Nat) (prog : CoreProgram) (t : Ty) : String :=
  match fuel with
  | 0 => "ptr"
  | fuel' + 1 =>
    match t with
    | .int => "i64"
    | .byte => "i8"
    | .float => "double"
    | .bool => "i1"
    | .char => "i32"
    | .string => "ptr"
    | .unit => "i8"
    | .console => "i8"
    | .file => "ptr"
    | .array _ => "ptr"
    | .arena _ => "ptr"
    | .borrow inner => llvmTyLoop fuel' prog inner
    | .tuple _ => "ptr"
    | .record _ => "ptr"
    | .fn _ _ => "ptr"
    | .adt monoName =>
      match findMonoAdt prog monoName with
      | some madt =>
        match madt.repr with
        | .fieldlessEnum => "i32"
        | .unboxedWrapper inner => llvmTyLoop fuel' prog inner
        | .boxedTagged => "ptr"
      | none => "ptr"

def llvmTy (prog : CoreProgram) (t : Ty) : String :=
  llvmTyLoop 32 prog t

def llvmStructTy (fieldTys : List String) : String :=
  if fieldTys.isEmpty then "{ i8 }"
  else "{ " ++ String.intercalate ", " fieldTys ++ " }"

def llvmFnName (name : String) : String :=
  s!"@xy_fn_{name.replace "$" "_M_"}"

def llvmCloFnName (name : String) : String :=
  s!"@xy_clo_{name}"

def llvmVtabName (name : String) : String :=
  s!"@xy_vtab_{name}"

def llvmDropName (t : Ty) : String :=
  s!"@xy_drop_{mangleLlvmTy t.unborrow}"

def llvmCloneName (t : Ty) : String :=
  s!"@xy_clone_{mangleLlvmTy t.unborrow}"

def llvmParamName (name : String) : String :=
  s!"%p_{name}"

def llvmParamAttr (prog : CoreProgram) (t : Ty) : String :=
  let lt := llvmTy prog t
  if lt == "ptr" then
    if t.isBorrow then "ptr readonly"
    else if prog.needsDrop t then "ptr noalias"
    else "ptr"
  else lt

private structure EmitState where
  nextId : Nat
  currentBlock : String
  lines : List String

private def emitLine (line : String) (st : EmitState) : EmitState :=
  { st with lines := line :: st.lines }

private def emitLabel (lbl : String) (st : EmitState) : EmitState :=
  { st with currentBlock := lbl, lines := s!"{lbl}:" :: st.lines }

private def freshReg (pfx : String) (st : EmitState) : String × EmitState :=
  (s!"%{pfx}{st.nextId}", { st with nextId := st.nextId + 1 })

private def freshLbl (pfx : String) (st : EmitState) : String × EmitState :=
  (s!"{pfx}_{st.nextId}", { st with nextId := st.nextId + 1 })

private abbrev VarMap := List (String × String)
private abbrev StrTable := List (String × String × Nat) -- `(str, globalName, byteLen)`

private def lookupVar (name : String) : VarMap -> String
  | [] => s!"%MISSING_{name}"
  | (k, v) :: rest => if k == name then v else lookupVar name rest

private def lookupStrGlobal (s : String) : StrTable -> String × Nat
  | [] => ("@.str.missing", 0)
  | (k, g, len) :: rest => if k == s then (g, len) else lookupStrGlobal s rest

private def renderAtom (vmap : VarMap) : Atom -> String
  | .intLit n => toString n
  | .byteLit n => toString n
  | .floatLit f => formatLlvmDouble f
  | .boolLit true => "true"
  | .boolLit false => "false"
  | .charLit c => toString c.toNat
  | .unitLit => "0"
  | .var name _ => lookupVar name vmap

private def emitSizeOf (tyStr : String) (st : EmitState) : String × EmitState :=
  let (szPtr, st) := freshReg "szp" st
  let (sz, st) := freshReg "sz" st
  let st := emitLine s!"  {szPtr} = getelementptr {tyStr}, ptr null, i32 1" st
  let st := emitLine s!"  {sz} = ptrtoint ptr {szPtr} to i64" st
  (sz, st)

private def emitAllocStruct (structTy : String) (st : EmitState) : String × EmitState :=
  let (sz, st) := emitSizeOf structTy st
  let (mem, st) := freshReg "mem" st
  let st := emitLine s!"  {mem} = call ptr @xylem_alloc(i64 {sz})" st
  (mem, st)

private def emitStoreField (structTy basePtr : String) (idx : Nat) (fieldTy val : String)
    (st : EmitState) : EmitState :=
  let (gep, st) := freshReg "gep" st
  let st := emitLine s!"  {gep} = getelementptr inbounds {structTy}, ptr {basePtr}, i32 0, i32 {idx}" st
  emitLine s!"  store {fieldTy} {val}, ptr {gep}" st

private def emitLoadField (structTy basePtr : String) (idx : Nat) (fieldTy : String)
    (st : EmitState) : String × EmitState :=
  let (gep, st) := freshReg "gep" st
  let (val, st) := freshReg "ld" st
  let st := emitLine s!"  {gep} = getelementptr inbounds {structTy}, ptr {basePtr}, i32 0, i32 {idx}" st
  let st := emitLine s!"  {val} = load {fieldTy}, ptr {gep}" st
  (val, st)

private def emitTrapBranch (trapStrGlobal : String) (st : EmitState) : EmitState :=
  let st := emitLine s!"  call void @xylem_trap(ptr {trapStrGlobal})" st
  emitLine "  unreachable" st

private def emitOverflowBin (intrinsic tyStr trapStr lhs rhs : String) (st : EmitState) :
    String × EmitState :=
  let (ovReg, st) := freshReg "ov" st
  let (valReg, st) := freshReg "val" st
  let (flagReg, st) := freshReg "flg" st
  let (trapLbl, st) := freshLbl "trap_ovf" st
  let (okLbl, st) := freshLbl "ok" st
  let st := emitLine s!"  {ovReg} = call \{ {tyStr}, i1 } @{intrinsic}({tyStr} {lhs}, {tyStr} {rhs})" st
  let st := emitLine s!"  {valReg} = extractvalue \{ {tyStr}, i1 } {ovReg}, 0" st
  let st := emitLine s!"  {flagReg} = extractvalue \{ {tyStr}, i1 } {ovReg}, 1" st
  let st := emitLine s!"  br i1 {flagReg}, label %{trapLbl}, label %{okLbl}" st
  let st := emitLabel trapLbl st
  let st := emitTrapBranch trapStr st
  let st := emitLabel okLbl st
  (valReg, st)

private def emitCheckFinite (valReg : String) (st : EmitState) : String × EmitState :=
  let (absReg, st) := freshReg "fabs" st
  let (finReg, st) := freshReg "fin" st
  let (trapLbl, st) := freshLbl "trap_nan" st
  let (okLbl, st) := freshLbl "ok_fin" st
  let st := emitLine s!"  {absReg} = call double @llvm.fabs.f64(double {valReg})" st
  let st := emitLine s!"  {finReg} = fcmp olt double {absReg}, 0x7FF0000000000000" st
  let st := emitLine s!"  br i1 {finReg}, label %{okLbl}, label %{trapLbl}" st
  let st := emitLabel trapLbl st
  let st := emitTrapBranch "@.str.trap.nan" st
  let st := emitLabel okLbl st
  (valReg, st)

private def emitDivModGuard (lhs rhs : String) (st : EmitState) : EmitState :=
  let (is0, st) := freshReg "is0" st
  let (trap0Lbl, st) := freshLbl "trap_div0" st
  let (chkOvfLbl, st) := freshLbl "chk_divovf" st
  let (isMin, st) := freshReg "ismin" st
  let (isM1, st) := freshReg "ism1" st
  let (isOvf, st) := freshReg "isovf" st
  let (trapOvfLbl, st) := freshLbl "trap_ovf" st
  let (doDivLbl, st) := freshLbl "do_div" st
  let st := emitLine s!"  {is0} = icmp eq i64 {rhs}, 0" st
  let st := emitLine s!"  br i1 {is0}, label %{trap0Lbl}, label %{chkOvfLbl}" st
  let st := emitLabel trap0Lbl st
  let st := emitTrapBranch "@.str.trap.div0" st
  let st := emitLabel chkOvfLbl st
  let st := emitLine s!"  {isMin} = icmp eq i64 {lhs}, -9223372036854775808" st
  let st := emitLine s!"  {isM1} = icmp eq i64 {rhs}, -1" st
  let st := emitLine s!"  {isOvf} = and i1 {isMin}, {isM1}" st
  let st := emitLine s!"  br i1 {isOvf}, label %{trapOvfLbl}, label %{doDivLbl}" st
  let st := emitLabel trapOvfLbl st
  let st := emitTrapBranch "@.str.trap.ovf" st
  emitLabel doDivLbl st

private def emitEuclidDivMod (wantMod : Bool) (lhs rhs : String) (st : EmitState) :
    String × EmitState :=
  let st := emitDivModGuard lhs rhs st
  let (q0, st) := freshReg "q0" st
  let (r0, st) := freshReg "r0" st
  let (rNeg, st) := freshReg "rneg" st
  let (bPos, st) := freshReg "bpos" st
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

private def emitOrderingFromPreds (isLt isEq : String) (st : EmitState) : String × EmitState :=
  let (eqOrGt, st) := freshReg "ord1" st
  let (res, st) := freshReg "ord" st
  let st := emitLine s!"  {eqOrGt} = select i1 {isEq}, i32 1, i32 2" st
  let st := emitLine s!"  {res} = select i1 {isLt}, i32 0, i32 {eqOrGt}" st
  (res, st)

private def emitMakeCtor (prog : CoreProgram) (monoName : String) (tag : Nat)
    (fieldStrs : List (String × String)) (st : EmitState) : String × EmitState :=
  match findMonoAdt prog monoName with
  | some madt =>
    match madt.repr with
    | .fieldlessEnum => (toString tag, st)
    | .unboxedWrapper _ =>
      match fieldStrs with
      | [(_, v)] => (v, st)
      | _ => ("0", st)
    | .boxedTagged =>
      let structTy := llvmStructTy ("i32" :: fieldStrs.map Prod.fst)
      let (mem, st0) := emitAllocStruct structTy st
      let st1 := emitStoreField structTy mem 0 "i32" (toString tag) st0
      let (_, stEnd) :=
        fieldStrs.foldl
          (fun (idx, s) (fty, fval) => (idx + 1, emitStoreField structTy mem idx fty fval s))
          (1, st1)
      (mem, stEnd)
  | none => ("null", st)

private def emitMakePair (ty0 val0 ty1 val1 : String) (st : EmitState) : String × EmitState :=
  let structTy := llvmStructTy [ty0, ty1]
  let (mem, st0) := emitAllocStruct structTy st
  let st1 := emitStoreField structTy mem 0 ty0 val0 st0
  let st2 := emitStoreField structTy mem 1 ty1 val1 st1
  (mem, st2)

/-- Emit `Result Int <okTy>` construction from a C call returning `ptr` + out-param `errCode` (`-1` means Ok, `>= 0` means Err). -/
private def emitResultPtrFromOutErr (prog : CoreProgram) (resMonoName : String)
    (okPtrReg errCodeReg : String) (errIsNegOneForOk : Bool) (st : EmitState) :
    String × EmitState :=
  let (isOk, st) := freshReg "rok" st
  let (okLbl, st) := freshLbl "res_ok" st
  let (errLbl, st) := freshLbl "res_err" st
  let (mergeLbl, st) := freshLbl "res_merge" st
  let cmpLine :=
    if errIsNegOneForOk then s!"  {isOk} = icmp slt i64 {errCodeReg}, 0"
    else s!"  {isOk} = icmp eq i64 {errCodeReg}, 0"
  let st := emitLine cmpLine st
  let st := emitLine s!"  br i1 {isOk}, label %{okLbl}, label %{errLbl}" st
  let st := emitLabel okLbl st
  let (okBox, st) := emitMakeCtor prog resMonoName 1 [("ptr", okPtrReg)] st
  let okEnd := st.currentBlock
  let st := emitLine s!"  br label %{mergeLbl}" st
  let st := emitLabel errLbl st
  let (errBox, st) := emitMakeCtor prog resMonoName 0 [("i64", errCodeReg)] st
  let errEnd := st.currentBlock
  let st := emitLine s!"  br label %{mergeLbl}" st
  let st := emitLabel mergeLbl st
  let (phiR, st) := freshReg "resphi" st
  let st := emitLine s!"  {phiR} = phi ptr [ {okBox}, %{okEnd} ], [ {errBox}, %{errEnd} ]" st
  (phiR, st)

/-- Emit `Result Int Unit` from an `i64` error code (`0` = `Ok ()`, non-zero = `Err code`). -/
private def emitResultUnitFromErr (prog : CoreProgram) (resMonoName errCodeReg : String)
    (st : EmitState) : String × EmitState :=
  let (isOk, st) := freshReg "ruok" st
  let (okLbl, st) := freshLbl "ru_ok" st
  let (errLbl, st) := freshLbl "ru_err" st
  let (mergeLbl, st) := freshLbl "ru_merge" st
  let st := emitLine s!"  {isOk} = icmp eq i64 {errCodeReg}, 0" st
  let st := emitLine s!"  br i1 {isOk}, label %{okLbl}, label %{errLbl}" st
  let st := emitLabel okLbl st
  let (okBox, st) := emitMakeCtor prog resMonoName 1 [("i8", "0")] st
  let okEnd := st.currentBlock
  let st := emitLine s!"  br label %{mergeLbl}" st
  let st := emitLabel errLbl st
  let (errBox, st) := emitMakeCtor prog resMonoName 0 [("i64", errCodeReg)] st
  let errEnd := st.currentBlock
  let st := emitLine s!"  br label %{mergeLbl}" st
  let st := emitLabel mergeLbl st
  let (phiR, st) := freshReg "ruphi" st
  let st := emitLine s!"  {phiR} = phi ptr [ {okBox}, %{okEnd} ], [ {errBox}, %{errEnd} ]" st
  (phiR, st)

private def emitUnaryOp (prog : CoreProgram) (op : CoreUnOp) (aStr : String) (resTy : Ty)
    (st : EmitState) : String × EmitState :=
  match op with
  | .neg => emitOverflowBin "llvm.ssub.with.overflow.i64" "i64" "@.str.trap.ovf" "0" aStr st
  | .not =>
    let (r, st) := freshReg "not" st
    (r, emitLine s!"  {r} = xor i1 {aStr}, true" st)
  | .floatNeg =>
    let (r, st) := freshReg "fneg" st
    let st := emitLine s!"  {r} = fneg double {aStr}" st
    emitCheckFinite r st
  | .floatAbs =>
    let (r, st) := freshReg "fabs" st
    let st := emitLine s!"  {r} = call double @llvm.fabs.f64(double {aStr})" st
    emitCheckFinite r st
  | .floatSqrt =>
    let (isNeg, st) := freshReg "fnegchk" st
    let (trapLbl, st) := freshLbl "trap_sqrt" st
    let (okLbl, st) := freshLbl "ok_sqrt" st
    let st := emitLine s!"  {isNeg} = fcmp olt double {aStr}, 0x0000000000000000" st
    let st := emitLine s!"  br i1 {isNeg}, label %{trapLbl}, label %{okLbl}" st
    let st := emitLabel trapLbl st
    let st := emitTrapBranch "@.str.trap.nan" st
    let st := emitLabel okLbl st
    let (r, st) := freshReg "fsqrt" st
    let st := emitLine s!"  {r} = call double @llvm.sqrt.f64(double {aStr})" st
    emitCheckFinite r st
  | .floatFromInt =>
    let (r, st) := freshReg "sitofp" st
    (r, emitLine s!"  {r} = sitofp i64 {aStr} to double" st)
  | .byteToInt =>
    let (r, st) := freshReg "b2i" st
    (r, emitLine s!"  {r} = zext i8 {aStr} to i64" st)
  | .charToInt =>
    let (r, st) := freshReg "c2i" st
    (r, emitLine s!"  {r} = zext i32 {aStr} to i64" st)
  | .byteFromInt =>
    let mbName := match resTy with | .adt n => n | _ => "Maybe__Byte"
    let (ge0, st) := freshReg "bge" st
    let (le255, st) := freshReg "ble" st
    let (okCond, st) := freshReg "bok" st
    let (justLbl, st) := freshLbl "b_just" st
    let (nothLbl, st) := freshLbl "b_noth" st
    let (mergeLbl, st) := freshLbl "b_merge" st
    let st := emitLine s!"  {ge0} = icmp sge i64 {aStr}, 0" st
    let st := emitLine s!"  {le255} = icmp sle i64 {aStr}, 255" st
    let st := emitLine s!"  {okCond} = and i1 {ge0}, {le255}" st
    let st := emitLine s!"  br i1 {okCond}, label %{justLbl}, label %{nothLbl}" st
    let st := emitLabel justLbl st
    let (bVal, st) := freshReg "btr" st
    let st := emitLine s!"  {bVal} = trunc i64 {aStr} to i8" st
    let (jPtr, st) := emitMakeCtor prog mbName 1 [("i8", bVal)] st
    let justEnd := st.currentBlock
    let st := emitLine s!"  br label %{mergeLbl}" st
    let st := emitLabel nothLbl st
    let (nPtr, st) := emitMakeCtor prog mbName 0 [] st
    let nothEnd := st.currentBlock
    let st := emitLine s!"  br label %{mergeLbl}" st
    let st := emitLabel mergeLbl st
    let (phiR, st) := freshReg "mb" st
    let st := emitLine s!"  {phiR} = phi ptr [ {jPtr}, %{justEnd} ], [ {nPtr}, %{nothEnd} ]" st
    (phiR, st)
  | .charFromInt =>
    let mcName := match resTy with | .adt n => n | _ => "Maybe__Char"
    let (ge0, st) := freshReg "cge" st
    let (leMax, st) := freshReg "cle" st
    let (inRange, st) := freshReg "crng" st
    let (geSur, st) := freshReg "cs1" st
    let (leSur, st) := freshReg "cs2" st
    let (isSur, st) := freshReg "csur" st
    let (notSur, st) := freshReg "cnsur" st
    let (okCond, st) := freshReg "cok" st
    let (justLbl, st) := freshLbl "c_just" st
    let (nothLbl, st) := freshLbl "c_noth" st
    let (mergeLbl, st) := freshLbl "c_merge" st
    let st := emitLine s!"  {ge0} = icmp sge i64 {aStr}, 0" st
    let st := emitLine s!"  {leMax} = icmp sle i64 {aStr}, 1114111" st
    let st := emitLine s!"  {inRange} = and i1 {ge0}, {leMax}" st
    let st := emitLine s!"  {geSur} = icmp sge i64 {aStr}, 55296" st
    let st := emitLine s!"  {leSur} = icmp sle i64 {aStr}, 57343" st
    let st := emitLine s!"  {isSur} = and i1 {geSur}, {leSur}" st
    let st := emitLine s!"  {notSur} = xor i1 {isSur}, true" st
    let st := emitLine s!"  {okCond} = and i1 {inRange}, {notSur}" st
    let st := emitLine s!"  br i1 {okCond}, label %{justLbl}, label %{nothLbl}" st
    let st := emitLabel justLbl st
    let (cVal, st) := freshReg "ctr" st
    let st := emitLine s!"  {cVal} = trunc i64 {aStr} to i32" st
    let (jPtr, st) := emitMakeCtor prog mcName 1 [("i32", cVal)] st
    let justEnd := st.currentBlock
    let st := emitLine s!"  br label %{mergeLbl}" st
    let st := emitLabel nothLbl st
    let (nPtr, st) := emitMakeCtor prog mcName 0 [] st
    let nothEnd := st.currentBlock
    let st := emitLine s!"  br label %{mergeLbl}" st
    let st := emitLabel mergeLbl st
    let (phiR, st) := freshReg "mc" st
    let st := emitLine s!"  {phiR} = phi ptr [ {jPtr}, %{justEnd} ], [ {nPtr}, %{nothEnd} ]" st
    (phiR, st)
  | .stringLength =>
    let (r, st) := freshReg "slen" st
    (r, emitLine s!"  {r} = call i64 @xylem_str_len(ptr {aStr})" st)
  | .stringFromInt =>
    let (r, st) := freshReg "sfi" st
    (r, emitLine s!"  {r} = call ptr @xylem_str_from_int(i64 {aStr})" st)
  | .stringFromUtf8 =>
    let resName := match resTy with | .adt n => n | _ => "Result__Int__String"
    let (errSlot, st) := freshReg "uerrp" st
    let (sPtr, st) := freshReg "ustr" st
    let (errVal, st) := freshReg "uerr" st
    let st := emitLine s!"  {errSlot} = alloca i64" st
    let st := emitLine s!"  {sPtr} = call ptr @xylem_str_from_utf8_arr(ptr {aStr}, ptr {errSlot})" st
    let st := emitLine s!"  {errVal} = load i64, ptr {errSlot}" st
    emitResultPtrFromOutErr prog resName sPtr errVal true st
  | .arrayLength =>
    let (r, st) := freshReg "alen" st
    (r, emitLine s!"  {r} = call i64 @xylem_arr_len(ptr {aStr})" st)
  | .arenaNew =>
    let elemTy := match resTy with | .arena e => e | _ => .int
    let (esz, st) := emitSizeOf (llvmTy prog elemTy) st
    let (r, st) := freshReg "arn" st
    (r, emitLine s!"  {r} = call ptr @xylem_arena_new(i64 {esz})" st)
  | .arenaLen =>
    let (r, st) := freshReg "arnlen" st
    (r, emitLine s!"  {r} = call i64 @xylem_arena_len(ptr {aStr})" st)
  | .fileOpenWrite =>
    let resName := match resTy with | .adt n => n | _ => "Result__Int__File"
    let (errSlot, st) := freshReg "ferrp" st
    let (fp, st) := freshReg "fp" st
    let (errVal, st) := freshReg "ferr" st
    let st := emitLine s!"  {errSlot} = alloca i64" st
    let st := emitLine s!"  {fp} = call ptr @xylem_file_open_write(ptr {aStr}, ptr {errSlot})" st
    let st := emitLine s!"  {errVal} = load i64, ptr {errSlot}" st
    emitResultPtrFromOutErr prog resName fp errVal false st
  | .fileOpenRead =>
    let resName := match resTy with | .adt n => n | _ => "Result__Int__File"
    let (errSlot, st) := freshReg "ferrp" st
    let (fp, st) := freshReg "fp" st
    let (errVal, st) := freshReg "ferr" st
    let st := emitLine s!"  {errSlot} = alloca i64" st
    let st := emitLine s!"  {fp} = call ptr @xylem_file_open_read(ptr {aStr}, ptr {errSlot})" st
    let st := emitLine s!"  {errVal} = load i64, ptr {errSlot}" st
    emitResultPtrFromOutErr prog resName fp errVal false st
  | .fileReadAll =>
    let resName := match resTy with | .tuple [_, .adt n] => n | _ => "Result$$2_Int_String"
    let (errSlot, st) := freshReg "rerrp" st
    let (sPtr, st) := freshReg "rstr" st
    let (errVal, st) := freshReg "rerr" st
    let st := emitLine s!"  {errSlot} = alloca i64" st
    let st := emitLine s!"  {sPtr} = call ptr @xylem_file_read_all(ptr {aStr}, ptr {errSlot})" st
    let st := emitLine s!"  {errVal} = load i64, ptr {errSlot}" st
    let (resPtr, st) := emitResultPtrFromOutErr prog resName sPtr errVal true st
    emitMakePair "ptr" aStr "ptr" resPtr st
  | .fileClose =>
    let resName := match resTy with | .adt n => n | _ => "Result__Int__Unit"
    let (errVal, st) := freshReg "cerr" st
    let st := emitLine s!"  {errVal} = call i64 @xylem_file_close(ptr {aStr})" st
    emitResultUnitFromErr prog resName errVal st

private def emitBinOp (prog : CoreProgram) (op : CoreBinOp) (lhs rhs : String)
    (lhsTy rhsTy resTy : Ty) (st : EmitState) : String × EmitState :=
  match op with
  | .add => emitOverflowBin "llvm.sadd.with.overflow.i64" "i64" "@.str.trap.ovf" lhs rhs st
  | .sub => emitOverflowBin "llvm.ssub.with.overflow.i64" "i64" "@.str.trap.ovf" lhs rhs st
  | .mul => emitOverflowBin "llvm.smul.with.overflow.i64" "i64" "@.str.trap.ovf" lhs rhs st
  | .div => emitEuclidDivMod false lhs rhs st
  | .mod => emitEuclidDivMod true lhs rhs st
  | .intQuot =>
    let st := emitDivModGuard lhs rhs st
    let (r, st) := freshReg "quot" st
    (r, emitLine s!"  {r} = sdiv i64 {lhs}, {rhs}" st)
  | .intRem =>
    let st := emitDivModGuard lhs rhs st
    let (r, st) := freshReg "rem" st
    (r, emitLine s!"  {r} = srem i64 {lhs}, {rhs}" st)
  | .intCompare =>
    let (ltR, st) := freshReg "ilt" st
    let (eqR, st) := freshReg "ieq" st
    let st := emitLine s!"  {ltR} = icmp slt i64 {lhs}, {rhs}" st
    let st := emitLine s!"  {eqR} = icmp eq i64 {lhs}, {rhs}" st
    emitOrderingFromPreds ltR eqR st
  | .floatAdd =>
    let (r, st) := freshReg "fadd" st
    emitCheckFinite r (emitLine s!"  {r} = fadd double {lhs}, {rhs}" st)
  | .floatSub =>
    let (r, st) := freshReg "fsub" st
    emitCheckFinite r (emitLine s!"  {r} = fsub double {lhs}, {rhs}" st)
  | .floatMul =>
    let (r, st) := freshReg "fmul" st
    emitCheckFinite r (emitLine s!"  {r} = fmul double {lhs}, {rhs}" st)
  | .floatDiv =>
    let (r, st) := freshReg "fdiv" st
    emitCheckFinite r (emitLine s!"  {r} = fdiv double {lhs}, {rhs}" st)
  | .floatLt =>
    let (r, st) := freshReg "fcmp" st
    (r, emitLine s!"  {r} = fcmp olt double {lhs}, {rhs}" st)
  | .floatLe =>
    let (r, st) := freshReg "fcmp" st
    (r, emitLine s!"  {r} = fcmp ole double {lhs}, {rhs}" st)
  | .floatGt =>
    let (r, st) := freshReg "fcmp" st
    (r, emitLine s!"  {r} = fcmp ogt double {lhs}, {rhs}" st)
  | .floatGe =>
    let (r, st) := freshReg "fcmp" st
    (r, emitLine s!"  {r} = fcmp oge double {lhs}, {rhs}" st)
  | .floatCompare =>
    let (ltR, st) := freshReg "flt" st
    let (eqR, st) := freshReg "feq" st
    let st := emitLine s!"  {ltR} = fcmp olt double {lhs}, {rhs}" st
    let st := emitLine s!"  {eqR} = fcmp oeq double {lhs}, {rhs}" st
    emitOrderingFromPreds ltR eqR st
  | .byteAdd => emitOverflowBin "llvm.uadd.with.overflow.i8" "i8" "@.str.trap.bovf" lhs rhs st
  | .byteSub => emitOverflowBin "llvm.usub.with.overflow.i8" "i8" "@.str.trap.bovf" lhs rhs st
  | .byteCompare =>
    let (ltR, st) := freshReg "blt" st
    let (eqR, st) := freshReg "beq" st
    let st := emitLine s!"  {ltR} = icmp ult i8 {lhs}, {rhs}" st
    let st := emitLine s!"  {eqR} = icmp eq i8 {lhs}, {rhs}" st
    emitOrderingFromPreds ltR eqR st
  | .charCompare =>
    let (ltR, st) := freshReg "clt" st
    let (eqR, st) := freshReg "ceq" st
    let st := emitLine s!"  {ltR} = icmp ult i32 {lhs}, {rhs}" st
    let st := emitLine s!"  {eqR} = icmp eq i32 {lhs}, {rhs}" st
    emitOrderingFromPreds ltR eqR st
  | .boolCompare =>
    let (ltR, st) := freshReg "blt" st
    let (eqR, st) := freshReg "beq" st
    let st := emitLine s!"  {ltR} = icmp ult i1 {lhs}, {rhs}" st
    let st := emitLine s!"  {eqR} = icmp eq i1 {lhs}, {rhs}" st
    emitOrderingFromPreds ltR eqR st
  | .unitCompare => ("1", st)
  | .eqInt =>
    let (r, st) := freshReg "cmp" st
    (r, emitLine s!"  {r} = icmp eq i64 {lhs}, {rhs}" st)
  | .neqInt =>
    let (r, st) := freshReg "cmp" st
    (r, emitLine s!"  {r} = icmp ne i64 {lhs}, {rhs}" st)
  | .eqByte =>
    let (r, st) := freshReg "cmp" st
    (r, emitLine s!"  {r} = icmp eq i8 {lhs}, {rhs}" st)
  | .neqByte =>
    let (r, st) := freshReg "cmp" st
    (r, emitLine s!"  {r} = icmp ne i8 {lhs}, {rhs}" st)
  | .eqFloat =>
    let (r, st) := freshReg "cmp" st
    (r, emitLine s!"  {r} = fcmp oeq double {lhs}, {rhs}" st)
  | .neqFloat =>
    let (r, st) := freshReg "cmp" st
    (r, emitLine s!"  {r} = fcmp one double {lhs}, {rhs}" st)
  | .eqBool =>
    let (r, st) := freshReg "cmp" st
    (r, emitLine s!"  {r} = icmp eq i1 {lhs}, {rhs}" st)
  | .neqBool =>
    let (r, st) := freshReg "cmp" st
    (r, emitLine s!"  {r} = icmp ne i1 {lhs}, {rhs}" st)
  | .eqChar =>
    let (r, st) := freshReg "cmp" st
    (r, emitLine s!"  {r} = icmp eq i32 {lhs}, {rhs}" st)
  | .neqChar =>
    let (r, st) := freshReg "cmp" st
    (r, emitLine s!"  {r} = icmp ne i32 {lhs}, {rhs}" st)
  | .eqString =>
    let (r, st) := freshReg "seq" st
    (r, emitLine s!"  {r} = call zeroext i1 @xylem_str_eq(ptr {lhs}, ptr {rhs})" st)
  | .neqString =>
    let (eqR, st) := freshReg "seq" st
    let (r, st) := freshReg "sneq" st
    let st := emitLine s!"  {eqR} = call zeroext i1 @xylem_str_eq(ptr {lhs}, ptr {rhs})" st
    (r, emitLine s!"  {r} = xor i1 {eqR}, true" st)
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
  | .stringAppend =>
    let (r, st) := freshReg "sapp" st
    (r, emitLine s!"  {r} = call ptr @xylem_str_append(ptr {lhs}, ptr {rhs})" st)
  | .stringCompare =>
    let (r, st) := freshReg "scmp" st
    (r, emitLine s!"  {r} = call i32 @xylem_str_cmp(ptr {lhs}, ptr {rhs})" st)
  | .stringByteAt =>
    let (r, st) := freshReg "sba" st
    (r, emitLine s!"  {r} = call i8 @xylem_str_byte_at(ptr {lhs}, i64 {rhs})" st)
  | .arrayGet =>
    let elemLlvm := llvmTy prog resTy
    let (slot, st) := freshReg "aslot" st
    let (val, st) := freshReg "aget" st
    let st := emitLine s!"  {slot} = call ptr @xylem_arr_slot_ptr(ptr {lhs}, i64 {rhs})" st
    let st := emitLine s!"  {val} = load {elemLlvm}, ptr {slot}" st
    (val, st)
  | .arrayPush =>
    let elemLlvm := llvmTy prog rhsTy
    let (slot, st) := freshReg "pslot" st
    let st := emitLine s!"  {slot} = call ptr @xylem_arr_push_slot(ptr {lhs})" st
    let st := emitLine s!"  store {elemLlvm} {rhs}, ptr {slot}" st
    (lhs, st)
  | .arrayAppend =>
    let (r, st) := freshReg "aapp" st
    (r, emitLine s!"  {r} = call ptr @xylem_arr_append(ptr {lhs}, ptr {rhs})" st)
  | .arenaAlloc =>
    let elemLlvm := llvmTy prog rhsTy
    let _ := lhsTy
    let (idPtr, st) := freshReg "aidp" st
    let (slot, st) := freshReg "aslot" st
    let (idVal, st) := freshReg "aid" st
    let st := emitLine s!"  {idPtr} = alloca i64" st
    let st := emitLine s!"  {slot} = call ptr @xylem_arena_alloc_slot(ptr {lhs}, ptr {idPtr})" st
    let st := emitLine s!"  store {elemLlvm} {rhs}, ptr {slot}" st
    let st := emitLine s!"  {idVal} = load i64, ptr {idPtr}" st
    emitMakePair "ptr" lhs "i64" idVal st
  | .arenaGet =>
    let elemLlvm := llvmTy prog resTy
    let (slot, st) := freshReg "agslot" st
    let (val, st) := freshReg "arget" st
    let st := emitLine s!"  {slot} = call ptr @xylem_arena_slot_ptr(ptr {lhs}, i64 {rhs})" st
    let st := emitLine s!"  {val} = load {elemLlvm}, ptr {slot}" st
    (val, st)
  | .consolePrint =>
    let st := emitLine s!"  call void @xylem_console_print(ptr {rhs})" st
    (lhs, st)
  | .consolePrintInt =>
    let st := emitLine s!"  call void @xylem_console_print_int(i64 {rhs})" st
    (lhs, st)
  | .fileWrite =>
    let (errVal, st) := freshReg "werr" st
    let st := emitLine s!"  {errVal} = call i64 @xylem_file_write(ptr {lhs}, ptr {rhs})" st
    let resName := match resTy with | .tuple [_, .adt n] => n | _ => "Result$$2_Int_Unit"
    let (resPtr, st) := emitResultUnitFromErr prog resName errVal st
    emitMakePair "ptr" lhs "ptr" resPtr st

private def trapGlobalFor : TrapReason -> String
  | .intOverflow => "@.str.trap.ovf"
  | .divByZero => "@.str.trap.div0"
  | .nonFiniteFloat => "@.str.trap.nan"
  | .byteOverflow => "@.str.trap.bovf"
  | .indexOutOfBounds => "@.str.trap.oob"
  | .unreachable => "@.str.trap.unreach"

private def dummyValFor (llvmT : String) : String :=
  if llvmT == "ptr" then "null"
  else if llvmT == "double" then "0x0000000000000000"
  else if llvmT == "i1" then "false"
  else "0"

private def ffiParamTyStr (prog : CoreProgram) (t : Ty) : String :=
  match t.unborrow with
  | .bool => "i1 zeroext"
  | other => llvmTy prog other

private def ffiRetTyStr (prog : CoreProgram) (t : Ty) : String :=
  match t.unborrow with
  | .unit => "void"
  | .bool => "zeroext i1"
  | other => llvmTy prog other

private def emitExpr (fuel : Nat) (prog : CoreProgram) (strTbl : StrTable) (vmap : VarMap)
    (isTail : Bool) (expr : CoreExpr) (st : EmitState) : String × EmitState :=
  match fuel with
  | 0 => ("0", emitLine "  ; internal emit fuel exhausted" st)
  | fuel' + 1 =>
    match expr with
    | .atom a => (renderAtom vmap a, st)
    | .stringLit s =>
      let (gName, byteLen) := lookupStrGlobal s strTbl
      let (r, st) := freshReg "str" st
      (r, emitLine s!"  {r} = call ptr @xylem_str_from_lit(ptr {gName}, i64 {byteLen})" st)
    | .unary op arg resTy =>
      emitUnaryOp prog op (renderAtom vmap arg) resTy st
    | .binary op lhs rhs resTy =>
      emitBinOp prog op (renderAtom vmap lhs) (renderAtom vmap rhs) lhs.ty rhs.ty resTy st
    | .callDirect fnName args retTy =>
      let argStrs := args.map (fun a => s!"{llvmTy prog a.ty} {renderAtom vmap a}")
      let (r, st) := freshReg "call" st
      let tailPrefix := if isTail then "tail " else ""
      let callLine := s!"  {r} = {tailPrefix}call {llvmTy prog retTy} {llvmFnName fnName}({String.intercalate ", " argStrs})"
      (r, emitLine callLine st)
    | .callForeign cSymbol args retTy =>
      let argStrs := args.map (fun a => s!"{ffiParamTyStr prog a.ty} {renderAtom vmap a}")
      match retTy.unborrow with
      | .unit =>
        let st := emitLine s!"  call void @{cSymbol}({String.intercalate ", " argStrs})" st
        ("0", st)
      | _ =>
        let (r, st) := freshReg "ffi" st
        let st := emitLine s!"  {r} = call {ffiRetTyStr prog retTy} @{cSymbol}({String.intercalate ", " argStrs})" st
        (r, st)
    | .makeClosure cloFnName captures _ =>
      let (envPtr, st1) :=
        if captures.isEmpty then
          ("null", st)
        else
          let capFieldTys := captures.map (fun a => llvmTy prog a.ty)
          let envStructTy := llvmStructTy capFieldTys
          let (mem, s0) := emitAllocStruct envStructTy st
          let (_, sEnd) :=
            captures.foldl
              (fun (idx, s) a =>
                (idx + 1, emitStoreField envStructTy mem idx (llvmTy prog a.ty) (renderAtom vmap a) s))
              (0, s0)
          (mem, sEnd)
      let cloStructTy := "{ ptr, ptr }"
      let (cloMem, st2) := emitAllocStruct cloStructTy st1
      let st3 := emitStoreField cloStructTy cloMem 0 "ptr" (llvmVtabName cloFnName) st2
      let st4 := emitStoreField cloStructTy cloMem 1 "ptr" envPtr st3
      (cloMem, st4)
    | .callClosure callee args retTy =>
      let cloPtr := renderAtom vmap callee
      let cloStructTy := "{ ptr, ptr }"
      let vtabStructTy := "{ ptr, ptr, ptr }"
      let (vtabPtr, st1) := emitLoadField cloStructTy cloPtr 0 "ptr" st
      let (envPtr, st2) := emitLoadField cloStructTy cloPtr 1 "ptr" st1
      let (fnPtr, st3) := emitLoadField vtabStructTy vtabPtr 0 "ptr" st2
      let argStrs := ("ptr " ++ envPtr) :: args.map (fun a => s!"{llvmTy prog a.ty} {renderAtom vmap a}")
      let (r, st4) := freshReg "icall" st3
      let callLine := s!"  {r} = call {llvmTy prog retTy} {fnPtr}({String.intercalate ", " argStrs})"
      (r, emitLine callLine st4)
    | .makeTuple elems _ =>
      let elemTys := elems.map (fun a => llvmTy prog a.ty)
      let structTy := llvmStructTy elemTys
      let (mem, st0) := emitAllocStruct structTy st
      let (_, stEnd) :=
        elems.foldl
          (fun (idx, s) a =>
            (idx + 1, emitStoreField structTy mem idx (llvmTy prog a.ty) (renderAtom vmap a) s))
          (0, st0)
      (mem, stEnd)
    | .tupleProj target idx resTy =>
      let elemTys :=
        match target.ty.unborrow with
        | .tuple ts => ts.map (llvmTy prog)
        | _ => [llvmTy prog resTy]
      let structTy := llvmStructTy elemTys
      emitLoadField structTy (renderAtom vmap target) idx (llvmTy prog resTy) st
    | .makeRecord _ fields _ =>
      let fieldTys := fields.map (fun a => llvmTy prog a.ty)
      let structTy := llvmStructTy fieldTys
      let (mem, st0) := emitAllocStruct structTy st
      let (_, stEnd) :=
        fields.foldl
          (fun (idx, s) a =>
            (idx + 1, emitStoreField structTy mem idx (llvmTy prog a.ty) (renderAtom vmap a) s))
          (0, st0)
      (mem, stEnd)
    | .recordProj target monoName idx resTy =>
      let fieldTys :=
        match findMonoRecord prog monoName with
        | some r => r.fields.map (fun (_, t) => llvmTy prog t)
        | none => [llvmTy prog resTy]
      let structTy := llvmStructTy fieldTys
      emitLoadField structTy (renderAtom vmap target) idx (llvmTy prog resTy) st
    | .recordSetInPlace target monoName idx val resTy =>
      let fieldTys :=
        match findMonoRecord prog monoName with
        | some r => r.fields.map (fun (_, t) => llvmTy prog t)
        | none => [llvmTy prog val.ty]
      let structTy := llvmStructTy fieldTys
      let tStr := renderAtom vmap target
      let _ := resTy
      let st1 := emitStoreField structTy tStr idx (llvmTy prog val.ty) (renderAtom vmap val) st
      (tStr, st1)
    | .makeCtor monoName tag fields _ =>
      let pairs := fields.map (fun a => (llvmTy prog a.ty, renderAtom vmap a))
      emitMakeCtor prog monoName tag pairs st
    | .ctorTag target monoName =>
      let tStr := renderAtom vmap target
      match findMonoAdt prog monoName with
      | some madt =>
        match madt.repr with
        | .fieldlessEnum =>
          let (r, st) := freshReg "tag" st
          (r, emitLine s!"  {r} = zext i32 {tStr} to i64" st)
        | .unboxedWrapper _ => ("0", st)
        | .boxedTagged =>
          let (t32, st1) := freshReg "tag32" st
          let (t64, st2) := freshReg "tag" st1
          let st3 := emitLine s!"  {t32} = load i32, ptr {tStr}" st2
          (t64, emitLine s!"  {t64} = zext i32 {t32} to i64" st3)
      | none => ("0", st)
    | .ctorProj target monoName tag idx resTy =>
      let tStr := renderAtom vmap target
      match findMonoAdt prog monoName with
      | some madt =>
        match madt.repr with
        | .fieldlessEnum => (dummyValFor (llvmTy prog resTy), st)
        | .unboxedWrapper _ => (tStr, st)
        | .boxedTagged =>
          let fieldTys :=
            match madt.ctors.find? (fun c => c.tag == tag) with
            | some c => c.fields.map (llvmTy prog)
            | none => [llvmTy prog resTy]
          let structTy := llvmStructTy ("i32" :: fieldTys)
          emitLoadField structTy tStr (idx + 1) (llvmTy prog resTy) st
      | none => (dummyValFor (llvmTy prog resTy), st)
    | .makeArray elems elemTy =>
      let elemLlvm := llvmTy prog elemTy
      let (esz, st) := emitSizeOf elemLlvm st
      let (arr, st) := freshReg "arr" st
      let st := emitLine s!"  {arr} = call ptr @xylem_arr_new(i64 {esz}, i64 {elems.length})" st
      let stEnd := elems.foldl (fun s a =>
        let (slot, s1) := freshReg "eslot" s
        let s2 := emitLine s!"  {slot} = call ptr @xylem_arr_push_slot(ptr {arr})" s1
        emitLine s!"  store {elemLlvm} {renderAtom vmap a}, ptr {slot}" s2) st
      (arr, stEnd)
    | .arraySet arr idx val elemTy =>
      let arrStr := renderAtom vmap arr
      let elemLlvm := llvmTy prog elemTy
      let (slot, st) := freshReg "sslot" st
      let st := emitLine s!"  {slot} = call ptr @xylem_arr_slot_ptr(ptr {arrStr}, i64 {renderAtom vmap idx})" st
      let st :=
        if prog.needsDrop elemTy then
          let (oldV, s1) := freshReg "oldel" st
          let s2 := emitLine s!"  {oldV} = load {elemLlvm}, ptr {slot}" s1
          emitLine s!"  call void {llvmDropName elemTy}({elemLlvm} {oldV})" s2
        else st
      let st := emitLine s!"  store {elemLlvm} {renderAtom vmap val}, ptr {slot}" st
      (arrStr, st)
    | .arraySwap arr iAtom jAtom _ =>
      let arrStr := renderAtom vmap arr
      let st := emitLine s!"  call void @xylem_arr_swap(ptr {arrStr}, i64 {renderAtom vmap iAtom}, i64 {renderAtom vmap jAtom})" st
      (arrStr, st)
    | .borrowVal target _ =>
      (renderAtom vmap target, st)
    | .takeOwned target _ =>
      (renderAtom vmap target, st)
    | .cloneVal target ty =>
      let ownedTy := ty.unborrow
      let srcStr := renderAtom vmap target
      if prog.needsDrop ownedTy then
        let lt := llvmTy prog ownedTy
        let (r, st) := freshReg "cln" st
        (r, emitLine s!"  {r} = call {lt} {llvmCloneName ownedTy}({lt} {srcStr})" st)
      else
        (srcStr, st)
    | .dropVal target ty =>
      let ownedTy := ty.unborrow
      if prog.needsDrop ownedTy then
        let lt := llvmTy prog ownedTy
        let st := emitLine s!"  call void {llvmDropName ownedTy}({lt} {renderAtom vmap target})" st
        ("0", st)
      else
        ("0", st)
    | .freeShallow target =>
      let st := emitLine s!"  call void @xylem_free(ptr {renderAtom vmap target})" st
      ("0", st)
    | .letVal name _ rhs body =>
      let (rhsReg, st1) := emitExpr fuel' prog strTbl vmap false rhs st
      emitExpr fuel' prog strTbl ((name, rhsReg) :: vmap) isTail body st1
    | .caseBool scrut onTrue onFalse resTy =>
      let scrutStr := renderAtom vmap scrut
      let (thenLbl, st) := freshLbl "then" st
      let (elseLbl, st) := freshLbl "else" st
      let (mergeLbl, st) := freshLbl "merge" st
      let st := emitLine s!"  br i1 {scrutStr}, label %{thenLbl}, label %{elseLbl}" st
      let st := emitLabel thenLbl st
      let (thenVal, st) := emitExpr fuel' prog strTbl vmap false onTrue st
      let thenEnd := st.currentBlock
      let st := emitLine s!"  br label %{mergeLbl}" st
      let st := emitLabel elseLbl st
      let (elseVal, st) := emitExpr fuel' prog strTbl vmap false onFalse st
      let elseEnd := st.currentBlock
      let st := emitLine s!"  br label %{mergeLbl}" st
      let st := emitLabel mergeLbl st
      let (phiReg, st) := freshReg "phi" st
      let st := emitLine s!"  {phiReg} = phi {llvmTy prog resTy} [ {thenVal}, %{thenEnd} ], [ {elseVal}, %{elseEnd} ]" st
      (phiReg, st)
    | .caseInt scrut branches defaultBranch resTy =>
      match branches with
      | [] => emitExpr fuel' prog strTbl vmap isTail defaultBranch st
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
            let (bVal, st') := emitExpr fuel' prog strTbl vmap false brExpr st
            let endBlk := st'.currentBlock
            st := emitLine s!"  br label %{mergeLbl}" st'
            phiEntries := phiEntries ++ [(bVal, endBlk)]
          st := emitLabel defLbl st
          let (defVal, st') := emitExpr fuel' prog strTbl vmap false defaultBranch st
          let defEnd := st'.currentBlock
          st := emitLine s!"  br label %{mergeLbl}" st'
          phiEntries := phiEntries ++ [(defVal, defEnd)]
          st := emitLabel mergeLbl st
          let (phiReg, st') := freshReg "phi" st
          let phiStr := String.intercalate ", "
            (phiEntries.map (fun (v, blk) => s!"[ {v}, %{blk} ]"))
          st := emitLine s!"  {phiReg} = phi {llvmTy prog resTy} {phiStr}" st'
          return (phiReg, st)
    | .trap reason resTy =>
      let (trapLbl, st1) := freshLbl "trap_unreach" st
      let (contLbl, st2) := freshLbl "after_trap" st1
      let st3 := emitLine s!"  br label %{trapLbl}" st2
      let st4 := emitLabel trapLbl st3
      let st5 := emitTrapBranch (trapGlobalFor reason) st4
      let st6 := emitLabel contLbl st5
      (dummyValFor (llvmTy prog resTy), st6)

/-! Collect string literals and drop/clone types exhaustively across the whole `CoreProgram`. -/
private def collectExprMeta (fuel : Nat) (strs : List String) (dropTys cloneTys : List Ty)
    (e : CoreExpr) : List String × List Ty × List Ty :=
  match fuel with
  | 0 => (strs, dropTys, cloneTys)
  | fuel' + 1 =>
    let addStr (s : String) (acc : List String) := if acc.contains s then acc else acc ++ [s]
    let addTy (t : Ty) (acc : List Ty) :=
      let u := t.unborrow
      if acc.contains u then acc else acc ++ [u]
    match e with
    | .stringLit s => (addStr s strs, dropTys, cloneTys)
    | .dropVal _ ty => (strs, addTy ty dropTys, cloneTys)
    | .cloneVal _ ty => (strs, dropTys, addTy ty cloneTys)
    | .arraySet _ _ _ ety => (strs, addTy ety dropTys, cloneTys)
    | .letVal _ _ rhs body =>
      let (s1, d1, c1) := collectExprMeta fuel' strs dropTys cloneTys rhs
      collectExprMeta fuel' s1 d1 c1 body
    | .caseBool _ onT onF _ =>
      let (s1, d1, c1) := collectExprMeta fuel' strs dropTys cloneTys onT
      collectExprMeta fuel' s1 d1 c1 onF
    | .caseInt _ brs defB _ =>
      let (s1, d1, c1) := brs.foldl (fun (sa, da, ca) (_, be) => collectExprMeta fuel' sa da ca be) (strs, dropTys, cloneTys)
      collectExprMeta fuel' s1 d1 c1 defB
    | .atom _ | .unary _ _ _ | .binary _ _ _ _ | .callDirect _ _ _ | .callForeign _ _ _
    | .makeClosure _ _ _ | .callClosure _ _ _ | .makeTuple _ _ | .tupleProj _ _ _
    | .makeRecord _ _ _ | .recordProj _ _ _ _ | .recordSetInPlace _ _ _ _ _
    | .makeCtor _ _ _ _ | .ctorTag _ _ | .ctorProj _ _ _ _ _
    | .makeArray _ _ | .arraySwap _ _ _ _ | .borrowVal _ _ | .takeOwned _ _
    | .freeShallow _ | .trap _ _ =>
      (strs, dropTys, cloneTys)

private def expandTransitiveTys (prog : CoreProgram) (seeds : List Ty) : List Ty :=
  let rec go (fuel : Nat) (work : List Ty) (done : List Ty) : List Ty :=
    match fuel with
    | 0 => done
    | fuel' + 1 =>
      match work with
      | [] => done
      | t :: rest =>
        let u := t.unborrow
        if !prog.needsDrop u || done.any (fun x => mangleLlvmTy x == mangleLlvmTy u) then
          go fuel' rest done
        else
          let children : List Ty :=
            match u with
            | .array e | .arena e => [e]
            | .tuple es => es
            | .record mn =>
              match findMonoRecord prog mn with
              | some r => r.fields.map Prod.snd
              | none => []
            | .adt mn =>
              match findMonoAdt prog mn with
              | some a =>
                match a.repr with
                | .fieldlessEnum => []
                | .unboxedWrapper inner => [inner]
                | .boxedTagged => a.ctors.foldl (fun acc c => acc ++ c.fields) []
              | none => []
            | .string | .fn _ _ | .int | .byte | .float | .bool | .char | .unit
            | .console | .file | .borrow _ => []
          go fuel' (children ++ rest) (done ++ [u])
  go 512 seeds []

private def emitDropHelper (prog : CoreProgram) (ty : Ty) : String :=
  let u := ty.unborrow
  let lt := llvmTy prog u
  let header := s!"define void {llvmDropName u}({lt} %v) \{"
  let st0 : EmitState := { nextId := 0, currentBlock := "entry", lines := ["entry:", header] }
  let stEnd : EmitState :=
    match u with
    | .string =>
      emitLine "  call void @xylem_str_free(ptr %v)" st0
    | .array elemTy =>
      let st1 :=
        if prog.needsDrop elemTy then
          let elemLlvm := llvmTy prog elemTy
          let (lenR, s) := freshReg "len" st0
          let (loopLbl, s) := freshLbl "arr_drop_loop" s
          let (bodyLbl, s) := freshLbl "arr_drop_body" s
          let (doneLbl, s) := freshLbl "arr_drop_done" s
          let (iPhi, s) := freshReg "i" s
          let (condR, s) := freshReg "cond" s
          let (slotR, s) := freshReg "slot" s
          let (elR, s) := freshReg "el" s
          let (nextI, s) := freshReg "ni" s
          let s := emitLine s!"  {lenR} = call i64 @xylem_arr_len(ptr %v)" s
          let s := emitLine s!"  br label %{loopLbl}" s
          let s := emitLabel loopLbl s
          let s := emitLine s!"  {iPhi} = phi i64 [ 0, %entry ], [ {nextI}, %{bodyLbl} ]" s
          let s := emitLine s!"  {condR} = icmp slt i64 {iPhi}, {lenR}" s
          let s := emitLine s!"  br i1 {condR}, label %{bodyLbl}, label %{doneLbl}" s
          let s := emitLabel bodyLbl s
          let s := emitLine s!"  {slotR} = call ptr @xylem_arr_slot_ptr(ptr %v, i64 {iPhi})" s
          let s := emitLine s!"  {elR} = load {elemLlvm}, ptr {slotR}" s
          let s := emitLine s!"  call void {llvmDropName elemTy}({elemLlvm} {elR})" s
          let s := emitLine s!"  {nextI} = add i64 {iPhi}, 1" s
          let s := emitLine s!"  br label %{loopLbl}" s
          emitLabel doneLbl s
        else st0
      emitLine "  call void @xylem_arr_free(ptr %v)" st1
    | .arena elemTy =>
      let st1 :=
        if prog.needsDrop elemTy then
          let elemLlvm := llvmTy prog elemTy
          let (lenR, s) := freshReg "len" st0
          let (loopLbl, s) := freshLbl "arn_drop_loop" s
          let (bodyLbl, s) := freshLbl "arn_drop_body" s
          let (doneLbl, s) := freshLbl "arn_drop_done" s
          let (iPhi, s) := freshReg "i" s
          let (condR, s) := freshReg "cond" s
          let (slotR, s) := freshReg "slot" s
          let (elR, s) := freshReg "el" s
          let (nextI, s) := freshReg "ni" s
          let s := emitLine s!"  {lenR} = call i64 @xylem_arena_len(ptr %v)" s
          let s := emitLine s!"  br label %{loopLbl}" s
          let s := emitLabel loopLbl s
          let s := emitLine s!"  {iPhi} = phi i64 [ 0, %entry ], [ {nextI}, %{bodyLbl} ]" s
          let s := emitLine s!"  {condR} = icmp slt i64 {iPhi}, {lenR}" s
          let s := emitLine s!"  br i1 {condR}, label %{bodyLbl}, label %{doneLbl}" s
          let s := emitLabel bodyLbl s
          let s := emitLine s!"  {slotR} = call ptr @xylem_arena_slot_ptr(ptr %v, i64 {iPhi})" s
          let s := emitLine s!"  {elR} = load {elemLlvm}, ptr {slotR}" s
          let s := emitLine s!"  call void {llvmDropName elemTy}({elemLlvm} {elR})" s
          let s := emitLine s!"  {nextI} = add i64 {iPhi}, 1" s
          let s := emitLine s!"  br label %{loopLbl}" s
          emitLabel doneLbl s
        else st0
      emitLine "  call void @xylem_arena_free(ptr %v)" st1
    | .tuple es =>
      let structTy := llvmStructTy (es.map (llvmTy prog))
      let (_, st1) := es.foldl (fun (idx, s) ety =>
        if prog.needsDrop ety then
          let elt := llvmTy prog ety
          let (ev, s1) := emitLoadField structTy "%v" idx elt s
          (idx + 1, emitLine s!"  call void {llvmDropName ety}({elt} {ev})" s1)
        else (idx + 1, s)) (0, st0)
      emitLine "  call void @xylem_free(ptr %v)" st1
    | .record mn =>
      let fields := match findMonoRecord prog mn with | some r => r.fields | none => []
      let structTy := llvmStructTy (fields.map (fun (_, t) => llvmTy prog t))
      let (_, st1) := fields.foldl (fun (idx, s) (_, fty) =>
        if prog.needsDrop fty then
          let flt := llvmTy prog fty
          let (fv, s1) := emitLoadField structTy "%v" idx flt s
          (idx + 1, emitLine s!"  call void {llvmDropName fty}({flt} {fv})" s1)
        else (idx + 1, s)) (0, st0)
      emitLine "  call void @xylem_free(ptr %v)" st1
    | .adt mn =>
      match findMonoAdt prog mn with
      | some madt =>
        match madt.repr with
        | .fieldlessEnum => st0
        | .unboxedWrapper inner =>
          if prog.needsDrop inner then
            emitLine s!"  call void {llvmDropName inner}({llvmTy prog inner} %v)" st0
          else st0
        | .boxedTagged =>
          Id.run do
            let mut s := st0
            let (tagR, s1) := freshReg "dtag" s
            let (doneLbl, s2) := freshLbl "adt_drop_done" s1
            s := emitLine s!"  {tagR} = load i32, ptr %v" s2
            let mut lbls : List (MonoCtor × String) := []
            for c in madt.ctors do
              let (clbl, sc) := freshLbl s!"drop_c{c.tag}" s
              s := sc
              lbls := lbls ++ [(c, clbl)]
            let casesStr := String.intercalate " "
              (lbls.map (fun (c, l) => s!"i32 {c.tag}, label %{l}"))
            s := emitLine s!"  switch i32 {tagR}, label %{doneLbl} [ {casesStr} ]" s
            for (c, clbl) in lbls do
              s := emitLabel clbl s
              let structTy := llvmStructTy ("i32" :: c.fields.map (llvmTy prog))
              let mut idx : Nat := 1
              for fty in c.fields do
                if prog.needsDrop fty then
                  let flt := llvmTy prog fty
                  let (fv, s1) := emitLoadField structTy "%v" idx flt s
                  s := emitLine s!"  call void {llvmDropName fty}({flt} {fv})" s1
                idx := idx + 1
              s := emitLine s!"  br label %{doneLbl}" s
            s := emitLabel doneLbl s
            return emitLine "  call void @xylem_free(ptr %v)" s
      | none => emitLine "  call void @xylem_free(ptr %v)" st0
    | .fn _ _ =>
      let (vtab, s1) := emitLoadField "{ ptr, ptr }" "%v" 0 "ptr" st0
      let (env, s2) := emitLoadField "{ ptr, ptr }" "%v" 1 "ptr" s1
      let (dropFn, s3) := emitLoadField "{ ptr, ptr, ptr }" vtab 1 "ptr" s2
      let s4 := emitLine s!"  call void {dropFn}(ptr {env})" s3
      emitLine "  call void @xylem_free(ptr %v)" s4
    | .int | .byte | .float | .bool | .char | .unit | .console | .file | .borrow _ => st0
  let stFin := emitLine "}" (emitLine "  ret void" stEnd)
  String.intercalate "\n" stFin.lines.reverse

private def emitCloneHelper (prog : CoreProgram) (ty : Ty) : String :=
  let u := ty.unborrow
  let lt := llvmTy prog u
  let header := s!"define {lt} {llvmCloneName u}({lt} %v) \{"
  let st0 : EmitState := { nextId := 0, currentBlock := "entry", lines := ["entry:", header] }
  let (retV, stEnd) : String × EmitState :=
    match u with
    | .string =>
      let (r, s) := freshReg "sc" st0
      (r, emitLine s!"  {r} = call ptr @xylem_str_clone(ptr %v)" s)
    | .array elemTy =>
      if !prog.needsDrop elemTy then
        let (r, s) := freshReg "ac" st0
        (r, emitLine s!"  {r} = call ptr @xylem_arr_clone_raw(ptr %v)" s)
      else
        let elemLlvm := llvmTy prog elemTy
        let (lenR, s) := freshReg "len" st0
        let (esz, s) := emitSizeOf elemLlvm s
        let (dstR, s) := freshReg "dst" s
        let (loopLbl, s) := freshLbl "arr_cln_loop" s
        let (bodyLbl, s) := freshLbl "arr_cln_body" s
        let (doneLbl, s) := freshLbl "arr_cln_done" s
        let (iPhi, s) := freshReg "i" s
        let (condR, s) := freshReg "cond" s
        let (srcSlot, s) := freshReg "sslot" s
        let (elR, s) := freshReg "el" s
        let (clnR, s) := freshReg "cel" s
        let (dstSlot, s) := freshReg "dslot" s
        let (nextI, s) := freshReg "ni" s
        let s := emitLine s!"  {lenR} = call i64 @xylem_arr_len(ptr %v)" s
        let s := emitLine s!"  {dstR} = call ptr @xylem_arr_new(i64 {esz}, i64 {lenR})" s
        let s := emitLine s!"  br label %{loopLbl}" s
        let s := emitLabel loopLbl s
        let s := emitLine s!"  {iPhi} = phi i64 [ 0, %entry ], [ {nextI}, %{bodyLbl} ]" s
        let s := emitLine s!"  {condR} = icmp slt i64 {iPhi}, {lenR}" s
        let s := emitLine s!"  br i1 {condR}, label %{bodyLbl}, label %{doneLbl}" s
        let s := emitLabel bodyLbl s
        let s := emitLine s!"  {srcSlot} = call ptr @xylem_arr_slot_ptr(ptr %v, i64 {iPhi})" s
        let s := emitLine s!"  {elR} = load {elemLlvm}, ptr {srcSlot}" s
        let s := emitLine s!"  {clnR} = call {elemLlvm} {llvmCloneName elemTy}({elemLlvm} {elR})" s
        let s := emitLine s!"  {dstSlot} = call ptr @xylem_arr_push_slot(ptr {dstR})" s
        let s := emitLine s!"  store {elemLlvm} {clnR}, ptr {dstSlot}" s
        let s := emitLine s!"  {nextI} = add i64 {iPhi}, 1" s
        let s := emitLine s!"  br label %{loopLbl}" s
        (dstR, emitLabel doneLbl s)
    | .arena elemTy =>
      let elemLlvm := llvmTy prog elemTy
      let (lenR, s) := freshReg "len" st0
      let (esz, s) := emitSizeOf elemLlvm s
      let (dstR, s) := freshReg "dst" s
      let (dummyId, s) := freshReg "did" s
      let (loopLbl, s) := freshLbl "arn_cln_loop" s
      let (bodyLbl, s) := freshLbl "arn_cln_body" s
      let (doneLbl, s) := freshLbl "arn_cln_done" s
      let (iPhi, s) := freshReg "i" s
      let (condR, s) := freshReg "cond" s
      let (srcSlot, s) := freshReg "sslot" s
      let (elR, s) := freshReg "el" s
      let (dstSlot, s) := freshReg "dslot" s
      let (nextI, s) := freshReg "ni" s
      let s := emitLine s!"  {lenR} = call i64 @xylem_arena_len(ptr %v)" s
      let s := emitLine s!"  {dstR} = call ptr @xylem_arena_new(i64 {esz})" s
      let s := emitLine s!"  {dummyId} = alloca i64" s
      let s := emitLine s!"  br label %{loopLbl}" s
      let s := emitLabel loopLbl s
      let s := emitLine s!"  {iPhi} = phi i64 [ 0, %entry ], [ {nextI}, %{bodyLbl} ]" s
      let s := emitLine s!"  {condR} = icmp slt i64 {iPhi}, {lenR}" s
      let s := emitLine s!"  br i1 {condR}, label %{bodyLbl}, label %{doneLbl}" s
      let s := emitLabel bodyLbl s
      let s := emitLine s!"  {srcSlot} = call ptr @xylem_arena_slot_ptr(ptr %v, i64 {iPhi})" s
      let s := emitLine s!"  {elR} = load {elemLlvm}, ptr {srcSlot}" s
      let (valToStore, s) :=
        if prog.needsDrop elemTy then
          let (clnR, s1) := freshReg "cel" s
          (clnR, emitLine s!"  {clnR} = call {elemLlvm} {llvmCloneName elemTy}({elemLlvm} {elR})" s1)
        else (elR, s)
      let s := emitLine s!"  {dstSlot} = call ptr @xylem_arena_alloc_slot(ptr {dstR}, ptr {dummyId})" s
      let s := emitLine s!"  store {elemLlvm} {valToStore}, ptr {dstSlot}" s
      let s := emitLine s!"  {nextI} = add i64 {iPhi}, 1" s
      let s := emitLine s!"  br label %{loopLbl}" s
      (dstR, emitLabel doneLbl s)
    | .tuple es =>
      let structTy := llvmStructTy (es.map (llvmTy prog))
      let (dst, s0) := emitAllocStruct structTy st0
      let (_, sEnd) := es.foldl (fun (idx, s) ety =>
        let elt := llvmTy prog ety
        let (ev, s1) := emitLoadField structTy "%v" idx elt s
        let (cv, s2) :=
          if prog.needsDrop ety then
            let (r, sa) := freshReg "tc" s1
            (r, emitLine s!"  {r} = call {elt} {llvmCloneName ety}({elt} {ev})" sa)
          else (ev, s1)
        (idx + 1, emitStoreField structTy dst idx elt cv s2)) (0, s0)
      (dst, sEnd)
    | .record mn =>
      let fields := match findMonoRecord prog mn with | some r => r.fields | none => []
      let structTy := llvmStructTy (fields.map (fun (_, t) => llvmTy prog t))
      let (dst, s0) := emitAllocStruct structTy st0
      let (_, sEnd) := fields.foldl (fun (idx, s) (_, fty) =>
        let flt := llvmTy prog fty
        let (fv, s1) := emitLoadField structTy "%v" idx flt s
        let (cv, s2) :=
          if prog.needsDrop fty then
            let (r, sa) := freshReg "rc" s1
            (r, emitLine s!"  {r} = call {flt} {llvmCloneName fty}({flt} {fv})" sa)
          else (fv, s1)
        (idx + 1, emitStoreField structTy dst idx flt cv s2)) (0, s0)
      (dst, sEnd)
    | .adt mn =>
      match findMonoAdt prog mn with
      | some madt =>
        match madt.repr with
        | .fieldlessEnum => ("%v", st0)
        | .unboxedWrapper inner =>
          if prog.needsDrop inner then
            let (r, s) := freshReg "uc" st0
            (r, emitLine s!"  {r} = call {lt} {llvmCloneName inner}({lt} %v)" s)
          else ("%v", st0)
        | .boxedTagged =>
          Id.run do
            let mut s := st0
            let (tagR, s1) := freshReg "ctag" s
            let (defLbl, s2) := freshLbl "cln_def" s1
            let (mergeLbl, s3) := freshLbl "cln_merge" s2
            s := emitLine s!"  {tagR} = load i32, ptr %v" s3
            let mut lbls : List (MonoCtor × String) := []
            for c in madt.ctors do
              let (clbl, sc) := freshLbl s!"cln_c{c.tag}" s
              s := sc
              lbls := lbls ++ [(c, clbl)]
            let casesStr := String.intercalate " "
              (lbls.map (fun (c, l) => s!"i32 {c.tag}, label %{l}"))
            s := emitLine s!"  switch i32 {tagR}, label %{defLbl} [ {casesStr} ]" s
            let mut phiEntries : List (String × String) := []
            for (c, clbl) in lbls do
              s := emitLabel clbl s
              let structTy := llvmStructTy ("i32" :: c.fields.map (llvmTy prog))
              let (dst, s0) := emitAllocStruct structTy s
              s := emitStoreField structTy dst 0 "i32" (toString c.tag) s0
              let mut idx : Nat := 1
              for fty in c.fields do
                let flt := llvmTy prog fty
                let (fv, s1) := emitLoadField structTy "%v" idx flt s
                let (cv, s2) :=
                  if prog.needsDrop fty then
                    let (r, sa) := freshReg "fc" s1
                    (r, emitLine s!"  {r} = call {flt} {llvmCloneName fty}({flt} {fv})" sa)
                  else (fv, s1)
                s := emitStoreField structTy dst idx flt cv s2
                idx := idx + 1
              let endBlk := s.currentBlock
              s := emitLine s!"  br label %{mergeLbl}" s
              phiEntries := phiEntries ++ [(dst, endBlk)]
            s := emitLabel defLbl s
            s := emitTrapBranch "@.str.trap.ovf" s
            s := emitLabel mergeLbl s
            let (phiR, sFin) := freshReg "acln" s
            let phiStr := String.intercalate ", " (phiEntries.map (fun (v, b) => s!"[ {v}, %{b} ]"))
            s := emitLine s!"  {phiR} = phi ptr {phiStr}" sFin
            return (phiR, s)
      | none => ("%v", st0)
    | .fn _ _ =>
      let (vtab, s1) := emitLoadField "{ ptr, ptr }" "%v" 0 "ptr" st0
      let (env, s2) := emitLoadField "{ ptr, ptr }" "%v" 1 "ptr" s1
      let (clnFn, s3) := emitLoadField "{ ptr, ptr, ptr }" vtab 2 "ptr" s2
      let (newEnv, s4) := freshReg "cenv" s3
      let s5 := emitLine s!"  {newEnv} = call ptr {clnFn}(ptr {env})" s4
      let (newClo, s6) := emitAllocStruct "{ ptr, ptr }" s5
      let s7 := emitStoreField "{ ptr, ptr }" newClo 0 "ptr" vtab s6
      let s8 := emitStoreField "{ ptr, ptr }" newClo 1 "ptr" newEnv s7
      (newClo, s8)
    | .int | .byte | .float | .bool | .char | .unit | .console | .file | .borrow _ => ("%v", st0)
  let stFin := emitLine "}" (emitLine s!"  ret {lt} {retV}" stEnd)
  String.intercalate "\n" stFin.lines.reverse

private def emitClosureSupport (prog : CoreProgram) (clo : CoreClosureFn) : String :=
  let dropFnName := s!"@xy_drop_env_{clo.name}"
  let cloneFnName := s!"@xy_clone_env_{clo.name}"
  let dropBlock :=
    if clo.captures.isEmpty then
      s!"define void {dropFnName}(ptr %env) \{\nentry:\n  ret void\n}"
    else
      let envStructTy := llvmStructTy (clo.captures.map (fun (_, t) => llvmTy prog t))
      let st0 : EmitState := { nextId := 0, currentBlock := "entry", lines := ["entry:", s!"define void {dropFnName}(ptr %env) \{"] }
      let (_, st1) := clo.captures.foldl (fun (idx, s) (_, cty) =>
        if prog.needsDrop cty then
          let clt := llvmTy prog cty
          let (cv, s1) := emitLoadField envStructTy "%env" idx clt s
          (idx + 1, emitLine s!"  call void {llvmDropName cty}({clt} {cv})" s1)
        else (idx + 1, s)) (0, st0)
      let st2 := emitLine "  call void @xylem_free(ptr %env)" st1
      let st3 := emitLine "}" (emitLine "  ret void" st2)
      String.intercalate "\n" st3.lines.reverse
  let cloneBlock :=
    if clo.captures.isEmpty then
      s!"define ptr {cloneFnName}(ptr %env) \{\nentry:\n  ret ptr null\n}"
    else
      let envStructTy := llvmStructTy (clo.captures.map (fun (_, t) => llvmTy prog t))
      let st0 : EmitState := { nextId := 0, currentBlock := "entry", lines := ["entry:", s!"define ptr {cloneFnName}(ptr %env) \{"] }
      let (dst, s0) := emitAllocStruct envStructTy st0
      let (_, sEnd) := clo.captures.foldl (fun (idx, s) (_, cty) =>
        let clt := llvmTy prog cty
        let (cv, s1) := emitLoadField envStructTy "%env" idx clt s
        let (ncv, s2) :=
          if prog.needsDrop cty then
            let (r, sa) := freshReg "cc" s1
            (r, emitLine s!"  {r} = call {clt} {llvmCloneName cty}({clt} {cv})" sa)
          else (cv, s1)
        (idx + 1, emitStoreField envStructTy dst idx clt ncv s2)) (0, s0)
      let stFin := emitLine "}" (emitLine s!"  ret ptr {dst}" sEnd)
      String.intercalate "\n" stFin.lines.reverse
  let vtabLine :=
    s!"{llvmVtabName clo.name} = private constant \{ ptr, ptr, ptr } \{ ptr {llvmCloFnName clo.name}, ptr {dropFnName}, ptr {cloneFnName} }"
  String.intercalate "\n\n" [dropBlock, cloneBlock, vtabLine]

private def emitFunction (prog : CoreProgram) (strTbl : StrTable) (fn : CoreFn) : String :=
  let paramDefs := fn.params.map (fun (n, t) => s!"{llvmParamAttr prog t} {llvmParamName n}")
  let initMap : VarMap := fn.params.map (fun (n, _) => (n, llvmParamName n))
  let header := s!"define {llvmTy prog fn.retTy} {llvmFnName fn.name}({String.intercalate ", " paramDefs}) \{"
  let st0 : EmitState := { nextId := 0, currentBlock := "entry", lines := ["entry:", header] }
  let (retVal, st1) := emitExpr 4096 prog strTbl initMap true fn.body st0
  let st2 := emitLine s!"  ret {llvmTy prog fn.retTy} {retVal}" st1
  let st3 := emitLine "}" st2
  String.intercalate "\n" st3.lines.reverse

private def emitClosureFunction (prog : CoreProgram) (strTbl : StrTable) (clo : CoreClosureFn) : String :=
  let paramDefs :=
    "ptr %env_ptr" :: clo.params.map (fun (n, t) => s!"{llvmParamAttr prog t} {llvmParamName n}")
  let header := s!"define {llvmTy prog clo.retTy} {llvmCloFnName clo.name}({String.intercalate ", " paramDefs}) \{"
  let st0 : EmitState := { nextId := 0, currentBlock := "entry", lines := ["entry:", header] }
  let (capMap, st1) :=
    if clo.captures.isEmpty then
      ([], st0)
    else
      let envStructTy := llvmStructTy (clo.captures.map (fun (_, t) => llvmTy prog t))
      Id.run do
        let mut s := st0
        let mut cmap : VarMap := []
        let mut idx : Nat := 0
        for (cname, cty) in clo.captures do
          let (reg, s') := emitLoadField envStructTy "%env_ptr" idx (llvmTy prog cty) s
          cmap := (cname, reg) :: cmap
          s := s'
          idx := idx + 1
        return (cmap, s)
  let initMap : VarMap := clo.params.map (fun (n, _) => (n, llvmParamName n)) ++ capMap
  let (retVal, st2) := emitExpr 4096 prog strTbl initMap true clo.body st1
  let st3 := emitLine s!"  ret {llvmTy prog clo.retTy} {retVal}" st2
  let st4 := emitLine "}" st3
  String.intercalate "\n" st4.lines.reverse

private def emitMainWrapper (prog : CoreProgram) (mainFn : CoreFn) : String :=
  let bodyLines : List String :=
    match mainFn.params, mainFn.retTy with
    | [(_, .console)], .console =>
      [ "  %_c = call i8 @xy_fn_main(i8 0)"
      , "  call void @xylem_check_leaks_if_enabled()"
      , "  ret i32 0"
      ]
    | [], .int =>
      [ "  %res = call i64 @xy_fn_main()"
      , "  call void @xylem_print_i64(i64 %res)"
      , "  call void @xylem_check_leaks_if_enabled()"
      , "  ret i32 0"
      ]
    | [], .byte =>
      [ "  %res = call i8 @xy_fn_main()"
      , "  call void @xylem_print_byte(i8 %res)"
      , "  call void @xylem_check_leaks_if_enabled()"
      , "  ret i32 0"
      ]
    | [], .float =>
      [ "  %res = call double @xy_fn_main()"
      , "  call void @xylem_print_f64(double %res)"
      , "  call void @xylem_check_leaks_if_enabled()"
      , "  ret i32 0"
      ]
    | [], .bool =>
      [ "  %res = call i1 @xy_fn_main()"
      , "  call void @xylem_print_bool(i1 %res)"
      , "  call void @xylem_check_leaks_if_enabled()"
      , "  ret i32 0"
      ]
    | [], .char =>
      [ "  %res = call i32 @xy_fn_main()"
      , "  call void @xylem_print_char(i32 %res)"
      , "  call void @xylem_check_leaks_if_enabled()"
      , "  ret i32 0"
      ]
    | [], .string =>
      [ "  %res = call ptr @xy_fn_main()"
      , "  call void @xylem_print_str(ptr %res)"
      , "  call void @xylem_str_free(ptr %res)"
      , "  call void @xylem_check_leaks_if_enabled()"
      , "  ret i32 0"
      ]
    | [], .unit =>
      [ "  %res = call i8 @xy_fn_main()"
      , "  call void @xylem_print_unit()"
      , "  call void @xylem_check_leaks_if_enabled()"
      , "  ret i32 0"
      ]
    | [], otherTy =>
      let rty := llvmTy prog otherTy
      let dropLine :=
        if prog.needsDrop otherTy then [s!"  call void {llvmDropName otherTy}({rty} %_res)"]
        else []
      [ s!"  %_res = call {rty} @xy_fn_main()" ]
      ++ dropLine
      ++ [ "  call void @xylem_print_unit()"
         , "  call void @xylem_check_leaks_if_enabled()"
         , "  ret i32 0"
         ]
    | _, _ =>
      [ "  call void @xylem_trap(ptr @.str.trap.ovf)"
      , "  unreachable"
      ]
  String.intercalate "\n"
    ([ "define i32 @main() {"
     , "entry:"
     ] ++ bodyLines ++ [ "}" ])

/-- Emit a complete standalone LLVM IR module (`.ll`) from a Milestone 3 `CoreProgram`. -/
def emitLlvmModule (prog : CoreProgram) (includeMainWrapper : Bool := true) : String :=
  -- 1. Collect all string literals + drop/clone seed types across functions, closures, and main.
  let (rawStrs, rawDrops, rawClones) := Id.run do
    let mut ss : List String := []
    let mut ds : List Ty := []
    let mut cs : List Ty := []
    for f in prog.functions do
      let (s1, d1, c1) := collectExprMeta 8192 ss ds cs f.body
      ss := s1; ds := d1; cs := c1
    for c in prog.closures do
      let (s1, d1, c1) := collectExprMeta 8192 ss ds cs c.body
      ss := s1; ds := d1; cs := c1
      for (_, cty) in c.captures do
        if prog.needsDrop cty then
          if !ds.contains cty.unborrow then ds := ds ++ [cty.unborrow]
          if !cs.contains cty.unborrow then cs := cs ++ [cty.unborrow]
    if let some mf := prog.functions.find? (fun f => f.name == "main") then
      if prog.needsDrop mf.retTy && mf.retTy != .string then
        ds := ds ++ [mf.retTy.unborrow]
    return (ss, ds, cs)

  let strTbl : StrTable :=
    (List.range rawStrs.length).zip rawStrs |>.map fun (idx, s) =>
      (s, s!"@.str.lit.{idx}", s.toUTF8.size)

  let strGlobalLines : List String :=
    strTbl.map fun (s, gName, byteLen) =>
      s!"{gName} = private unnamed_addr constant [{byteLen + 1} x i8] {formatLlvmBytes s.toUTF8}"

  let foreignDeclLines : List String :=
    prog.foreigns.map fun ff =>
      let ps := ff.paramTys.map (ffiParamTyStr prog)
      s!"declare {ffiRetTyStr prog ff.retTy} @{ff.cSymbol}({String.intercalate ", " ps})"

  let allDropTys := expandTransitiveTys prog rawDrops
  let allCloneTys := expandTransitiveTys prog rawClones

  let preamble : List String :=
    [ s!"; Xylem compiled module: {prog.moduleName} (layer: {prog.layer.name})"
    , "@.str.trap.ovf = private unnamed_addr constant [17 x i8] c\"integer overflow\\00\""
    , "@.str.trap.div0 = private unnamed_addr constant [17 x i8] c\"division by zero\\00\""
    , "@.str.trap.nan = private unnamed_addr constant [17 x i8] c\"non-finite float\\00\""
    , "@.str.trap.bovf = private unnamed_addr constant [14 x i8] c\"byte overflow\\00\""
    , "@.str.trap.oob = private unnamed_addr constant [20 x i8] c\"index out of bounds\\00\""
    , "@.str.trap.unreach = private unnamed_addr constant [20 x i8] c\"unreachable pattern\\00\""
    ]
    ++ strGlobalLines
    ++ [ ""
       , "declare void @xylem_trap(ptr) noreturn"
       , "declare ptr @xylem_alloc(i64)"
       , "declare void @xylem_free(ptr)"
       , "declare void @xylem_check_leaks_if_enabled()"
       , "declare void @xylem_print_i64(i64)"
       , "declare void @xylem_print_byte(i8)"
       , "declare void @xylem_print_f64(double)"
       , "declare void @xylem_print_bool(i1)"
       , "declare void @xylem_print_char(i32)"
       , "declare void @xylem_print_str(ptr)"
       , "declare void @xylem_print_unit()"
       , "declare ptr @xylem_str_from_lit(ptr, i64)"
       , "declare ptr @xylem_str_clone(ptr)"
       , "declare void @xylem_str_free(ptr)"
       , "declare i64 @xylem_str_len(ptr)"
       , "declare ptr @xylem_str_append(ptr, ptr)"
       , "declare ptr @xylem_str_from_int(i64)"
       , "declare zeroext i1 @xylem_str_eq(ptr, ptr)"
       , "declare i32 @xylem_str_cmp(ptr, ptr)"
       , "declare i8 @xylem_str_byte_at(ptr, i64)"
       , "declare ptr @xylem_str_from_utf8_arr(ptr, ptr)"
       , "declare ptr @xylem_arr_new(i64, i64)"
       , "declare i64 @xylem_arr_len(ptr)"
       , "declare ptr @xylem_arr_slot_ptr(ptr, i64)"
       , "declare ptr @xylem_arr_push_slot(ptr)"
       , "declare void @xylem_arr_swap(ptr, i64, i64)"
       , "declare ptr @xylem_arr_append(ptr, ptr)"
       , "declare ptr @xylem_arr_clone_raw(ptr)"
       , "declare void @xylem_arr_free(ptr)"
       , "declare ptr @xylem_arena_new(i64)"
       , "declare i64 @xylem_arena_len(ptr)"
       , "declare ptr @xylem_arena_alloc_slot(ptr, ptr)"
       , "declare ptr @xylem_arena_slot_ptr(ptr, i64)"
       , "declare void @xylem_arena_free(ptr)"
       , "declare void @xylem_console_print(ptr)"
       , "declare void @xylem_console_print_int(i64)"
       , "declare ptr @xylem_file_open_write(ptr, ptr)"
       , "declare ptr @xylem_file_open_read(ptr, ptr)"
       , "declare i64 @xylem_file_write(ptr, ptr)"
       , "declare ptr @xylem_file_read_all(ptr, ptr)"
       , "declare i64 @xylem_file_close(ptr)"
       , "declare { i64, i1 } @llvm.sadd.with.overflow.i64(i64, i64)"
       , "declare { i64, i1 } @llvm.ssub.with.overflow.i64(i64, i64)"
       , "declare { i64, i1 } @llvm.smul.with.overflow.i64(i64, i64)"
       , "declare { i8, i1 } @llvm.uadd.with.overflow.i8(i8, i8)"
       , "declare { i8, i1 } @llvm.usub.with.overflow.i8(i8, i8)"
       , "declare double @llvm.fabs.f64(double)"
       , "declare double @llvm.sqrt.f64(double)"
       ]
    ++ foreignDeclLines
    ++ [""]

  let dropBlocks := allDropTys.map (emitDropHelper prog)
  let cloneBlocks := allCloneTys.map (emitCloneHelper prog)
  let cloSupportBlocks := prog.closures.map (emitClosureSupport prog)
  let cloBlocks := prog.closures.map (emitClosureFunction prog strTbl)
  let fnBlocks := prog.functions.map (emitFunction prog strTbl)
  let mainBlock : List String :=
    if includeMainWrapper then
      match prog.functions.find? (fun f => f.name == "main") with
      | some mf => [emitMainWrapper prog mf]
      | none => []
    else []
  let allBlocks :=
    [String.intercalate "\n" preamble]
    ++ dropBlocks
    ++ cloneBlocks
    ++ cloSupportBlocks
    ++ cloBlocks
    ++ fnBlocks
    ++ mainBlock
  String.intercalate "\n\n" allBlocks ++ "\n"

end Xylem.Pure
