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

def hexDigit (n : Nat) : Char :=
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

def isLlvmPlainIdentChar (c : Char) : Bool :=
  ('a' <= c && c <= 'z') || ('A' <= c && c <= 'Z') || ('0' <= c && c <= '9')

def encodeLlvmChar (c : Char) : List Char :=
  if c == '_' then ['_', '_']
  else if c == '$' then ['_', 'M', '_']
  else if isLlvmPlainIdentChar c then [c]
  else
    let rec hexChars (k : Nat) (v : Nat) (acc : List Char) : List Char :=
      match k with
      | 0 => acc
      | k' + 1 => hexChars k' (v / 16) (hexDigit (v % 16) :: acc)
    '_' :: 'x' :: hexChars 6 c.toNat ['_']

/-- Injective, prefix-free encoding of arbitrary strings into `[A-Za-z0-9_]` LLVM symbol bodies.
    Preserves `$ -> _M_` on plain module-qualified names (`Unboxed$addId` -> `Unboxed_M_addId`)
    while escaping `_ -> __` so `A_M_B$f` and `A$B_M_f` can never collide. -/
def encodeLlvmIdent (s : String) : String :=
  String.ofList (s.toList.flatMap encodeLlvmChar)

mutual
  def mangleLlvmTyList : List Ty -> String
    | [] => ""
    | [t] => mangleLlvmTy t
    | t :: rest => mangleLlvmTy t ++ "_" ++ mangleLlvmTyList rest

  /-- Fuel-free, injective type mangler preserving inner `.borrow` tags (`Ref_`) so
      containers storing borrows (e.g. `(Int, &String)`, `Array (&String)`) NEVER collide
      with owned containers (`(Int, String)`, `Array String`) in `@xy_drop_*`/`@xy_clone_*` (`C4-S1-1`). -/
  def mangleLlvmTy : Ty -> String
    | .int => "Int"
    | .byte => "Byte"
    | .float => "Float"
    | .bool => "Bool"
    | .char => "Char"
    | .string => "String"
    | .unit => "Unit"
    | .console => "Console"
    | .file => "File"
    | .array e => "Arr_" ++ mangleLlvmTy e ++ "_E"
    | .arena e => "Arn_" ++ mangleLlvmTy e ++ "_E"
    | .borrow inner => "Ref_" ++ mangleLlvmTy inner
    | .tuple es => "Tup" ++ toString es.length ++ "_" ++ mangleLlvmTyList es ++ "_E"
    | .adt n =>
      let enc := encodeLlvmIdent n
      "Adt" ++ toString enc.length ++ "_" ++ enc
    | .record n =>
      let enc := encodeLlvmIdent n
      "Rec" ++ toString enc.length ++ "_" ++ enc
    | .fn ps r =>
      "Fn" ++ toString ps.length ++ "_" ++ mangleLlvmTyList ps ++ "_Ret_" ++ mangleLlvmTy r ++ "_E"
end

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
  s!"@xy_fn_{encodeLlvmIdent name}"

def llvmCloFnName (name : String) : String :=
  s!"@xy_clo_{encodeLlvmIdent name}"

def llvmVtabName (name : String) : String :=
  s!"@xy_vtab_{encodeLlvmIdent name}"

def llvmDropName (t : Ty) : String :=
  s!"@xy_drop_{mangleLlvmTy t.unborrow}"

def llvmCloneName (t : Ty) : String :=
  s!"@xy_clone_{mangleLlvmTy t.unborrow}"

def llvmParamName (name : String) : String :=
  s!"%p_{encodeLlvmIdent name}"

private def checkTyRepresentable (fuel : Nat) (unboxFuel : Nat)
    (unboxVisited boxedVisited : List String) (prog : CoreProgram) (t : Ty) :
    Except String Unit :=
  match fuel, unboxFuel with
  | 0, _ => .error "type nesting depth limit (64) exceeded during LLVM codegen"
  | _, 0 => .error "unboxed/borrow type depth limit (32) exceeded during LLVM codegen"
  | fuel' + 1, unboxFuel' + 1 =>
    match t with
    | .borrow inner => checkTyRepresentable fuel' unboxFuel' unboxVisited boxedVisited prog inner
    | .adt monoName =>
      match findMonoAdt prog monoName with
      | some madt =>
        match madt.repr with
        | .unboxedWrapper inner =>
          if unboxVisited.contains monoName then
            .error s!"cyclic unboxed ADT `{monoName}` in LLVM codegen"
          else
            checkTyRepresentable fuel' unboxFuel' (monoName :: unboxVisited) boxedVisited prog inner
        | .fieldlessEnum => .ok ()
        | .boxedTagged =>
          let tag := "adt:" ++ monoName
          if boxedVisited.contains tag then .ok ()
          else
            let bv' := tag :: boxedVisited
            madt.ctors.forM fun c =>
              c.fields.forM (checkTyRepresentable fuel' 32 [] bv' prog)
      | none => .error s!"unknown monomorphic ADT `{monoName}` in LLVM codegen"
    | .record monoName =>
      match findMonoRecord prog monoName with
      | some mrec =>
        let tag := "rec:" ++ monoName
        if boxedVisited.contains tag then .ok ()
        else
          let bv' := tag :: boxedVisited
          mrec.fields.forM (fun (_, fty) => checkTyRepresentable fuel' 32 [] bv' prog fty)
      | none => .error s!"unknown monomorphic record `{monoName}` in LLVM codegen"
    | .array e | .arena e => checkTyRepresentable fuel' 32 [] boxedVisited prog e
    | .tuple es => es.forM (checkTyRepresentable fuel' 32 [] boxedVisited prog)
    | .fn ps r => do
      ps.forM (checkTyRepresentable fuel' 32 [] boxedVisited prog)
      checkTyRepresentable fuel' 32 [] boxedVisited prog r
    | .int | .byte | .float | .bool | .char | .string | .unit | .console | .file => .ok ()

private def llvmTyChecked (prog : CoreProgram) (t : Ty) : Except String String := do
  checkTyRepresentable 64 32 [] [] prog t
  .ok (llvmTy prog t)

mutual
  private def llvmBranchesDepth : List (Int × CoreExpr) -> Nat
    | [] => 0
    | (_, br) :: rest => max (llvmExprDepth br) (llvmBranchesDepth rest)

  private def llvmExprDepth : CoreExpr -> Nat
    | .letVal _ _ rhs body => 1 + max (llvmExprDepth rhs) (llvmExprDepth body)
    | .caseBool _ onT onF _ => 1 + max (llvmExprDepth onT) (llvmExprDepth onF)
    | .caseInt _ brs defBr _ => 1 + max (llvmBranchesDepth brs) (llvmExprDepth defBr)
    | _ => 1
end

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

private def lookupVar (name : String) : VarMap -> Except String String
  | [] => .error s!"unbound Core IR variable `{name}` during LLVM codegen"
  | (k, v) :: rest => if k == name then .ok v else lookupVar name rest

private def lookupStrGlobal (s : String) : StrTable -> Except String (String × Nat)
  | [] => .error "missing string literal global during LLVM codegen"
  | (k, g, len) :: rest => if k == s then .ok (g, len) else lookupStrGlobal s rest

private def renderAtom (vmap : VarMap) : Atom -> Except String String
  | .intLit n => .ok (toString n)
  | .byteLit n => .ok (toString n)
  | .floatLit f => .ok (formatLlvmDouble f)
  | .boolLit true => .ok "true"
  | .boolLit false => .ok "false"
  | .charLit c => .ok (toString c.toNat)
  | .unitLit => .ok "0"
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

/-- Validate that a `Char` returned across the C FFI boundary is a valid Unicode scalar value
    (`0..0x10FFFF` excluding UTF-16 surrogates `0xD800..0xDFFF`). -/
private def emitCheckCharScalar (valReg : String) (st : EmitState) : String × EmitState :=
  let (leMax, st) := freshReg "cle" st
  let (geSur, st) := freshReg "cs1" st
  let (leSur, st) := freshReg "cs2" st
  let (isSur, st) := freshReg "csur" st
  let (notSur, st) := freshReg "cnsur" st
  let (okCond, st) := freshReg "cok" st
  let (trapLbl, st) := freshLbl "trap_char" st
  let (okLbl, st) := freshLbl "ok_char" st
  let st := emitLine s!"  {leMax} = icmp ule i32 {valReg}, 1114111" st
  let st := emitLine s!"  {geSur} = icmp uge i32 {valReg}, 55296" st
  let st := emitLine s!"  {leSur} = icmp ule i32 {valReg}, 57343" st
  let st := emitLine s!"  {isSur} = and i1 {geSur}, {leSur}" st
  let st := emitLine s!"  {notSur} = xor i1 {isSur}, true" st
  let st := emitLine s!"  {okCond} = and i1 {leMax}, {notSur}" st
  let st := emitLine s!"  br i1 {okCond}, label %{okLbl}, label %{trapLbl}" st
  let st := emitLabel trapLbl st
  let st := emitTrapBranch "@.str.trap.char" st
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
    (fieldStrs : List (String × String)) (st : EmitState) : Except String (String × EmitState) :=
  match findMonoAdt prog monoName with
  | some madt =>
    match madt.repr with
    | .fieldlessEnum => .ok (toString tag, st)
    | .unboxedWrapper _ =>
      match fieldStrs with
      | [(_, v)] => .ok (v, st)
      | _ => .error s!"unboxed wrapper `{monoName}` expects exactly 1 field, got {fieldStrs.length}"
    | .boxedTagged =>
      let structTy := llvmStructTy ("i32" :: fieldStrs.map Prod.fst)
      let (mem, st0) := emitAllocStruct structTy st
      let st1 := emitStoreField structTy mem 0 "i32" (toString tag) st0
      let (_, stEnd) :=
        fieldStrs.foldl
          (fun (idx, s) (fty, fval) => (idx + 1, emitStoreField structTy mem idx fty fval s))
          (1, st1)
      .ok (mem, stEnd)
  | none => .error s!"unknown monomorphic ADT `{monoName}` in constructor emission"

private def emitMakePair (ty0 val0 ty1 val1 : String) (st : EmitState) : String × EmitState :=
  let structTy := llvmStructTy [ty0, ty1]
  let (mem, st0) := emitAllocStruct structTy st
  let st1 := emitStoreField structTy mem 0 ty0 val0 st0
  let st2 := emitStoreField structTy mem 1 ty1 val1 st1
  (mem, st2)

/-- Emit `Result Int <okTy>` construction from a C call returning `ptr` + out-param `errCode`. -/
private def emitResultPtrFromOutErr (prog : CoreProgram) (resMonoName : String)
    (okPtrReg errCodeReg : String) (errIsNegOneForOk : Bool) (st : EmitState) :
    Except String (String × EmitState) := do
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
  let (okBox, st) <- emitMakeCtor prog resMonoName 1 [("ptr", okPtrReg)] st
  let okEnd := st.currentBlock
  let st := emitLine s!"  br label %{mergeLbl}" st
  let st := emitLabel errLbl st
  let (errBox, st) <- emitMakeCtor prog resMonoName 0 [("i64", errCodeReg)] st
  let errEnd := st.currentBlock
  let st := emitLine s!"  br label %{mergeLbl}" st
  let st := emitLabel mergeLbl st
  let (phiR, st) := freshReg "resphi" st
  let st := emitLine s!"  {phiR} = phi ptr [ {okBox}, %{okEnd} ], [ {errBox}, %{errEnd} ]" st
  .ok (phiR, st)

/-- Emit `Result Int <okTy>` where `okPtrReg != null` signals `Ok` and `okPtrReg == null` signals `Err errCodeReg`
    (allowing both positive POSIX `errno` and negative UTF-8 error codes without collision). -/
private def emitResultPtrNonNull (prog : CoreProgram) (resMonoName : String)
    (okPtrReg errCodeReg : String) (st : EmitState) :
    Except String (String × EmitState) := do
  let (isOk, st) := freshReg "rok" st
  let (okLbl, st) := freshLbl "res_ok" st
  let (errLbl, st) := freshLbl "res_err" st
  let (mergeLbl, st) := freshLbl "res_merge" st
  let st := emitLine s!"  {isOk} = icmp ne ptr {okPtrReg}, null" st
  let st := emitLine s!"  br i1 {isOk}, label %{okLbl}, label %{errLbl}" st
  let st := emitLabel okLbl st
  let (okBox, st) <- emitMakeCtor prog resMonoName 1 [("ptr", okPtrReg)] st
  let okEnd := st.currentBlock
  let st := emitLine s!"  br label %{mergeLbl}" st
  let st := emitLabel errLbl st
  let (errBox, st) <- emitMakeCtor prog resMonoName 0 [("i64", errCodeReg)] st
  let errEnd := st.currentBlock
  let st := emitLine s!"  br label %{mergeLbl}" st
  let st := emitLabel mergeLbl st
  let (phiR, st) := freshReg "resphi" st
  let st := emitLine s!"  {phiR} = phi ptr [ {okBox}, %{okEnd} ], [ {errBox}, %{errEnd} ]" st
  .ok (phiR, st)

/-- Emit `Result Int Unit` from an `i64` error code (`0` = `Ok ()`, non-zero = `Err code`). -/
private def emitResultUnitFromErr (prog : CoreProgram) (resMonoName errCodeReg : String)
    (st : EmitState) : Except String (String × EmitState) := do
  let (isOk, st) := freshReg "ruok" st
  let (okLbl, st) := freshLbl "ru_ok" st
  let (errLbl, st) := freshLbl "ru_err" st
  let (mergeLbl, st) := freshLbl "ru_merge" st
  let st := emitLine s!"  {isOk} = icmp eq i64 {errCodeReg}, 0" st
  let st := emitLine s!"  br i1 {isOk}, label %{okLbl}, label %{errLbl}" st
  let st := emitLabel okLbl st
  let (okBox, st) <- emitMakeCtor prog resMonoName 1 [("i8", "0")] st
  let okEnd := st.currentBlock
  let st := emitLine s!"  br label %{mergeLbl}" st
  let st := emitLabel errLbl st
  let (errBox, st) <- emitMakeCtor prog resMonoName 0 [("i64", errCodeReg)] st
  let errEnd := st.currentBlock
  let st := emitLine s!"  br label %{mergeLbl}" st
  let st := emitLabel mergeLbl st
  let (phiR, st) := freshReg "ruphi" st
  let st := emitLine s!"  {phiR} = phi ptr [ {okBox}, %{okEnd} ], [ {errBox}, %{errEnd} ]" st
  .ok (phiR, st)

private def emitUnaryOp (prog : CoreProgram) (op : CoreUnOp) (aStr : String) (resTy : Ty)
    (st : EmitState) : Except String (String × EmitState) :=
  match op with
  | .neg => .ok (emitOverflowBin "llvm.ssub.with.overflow.i64" "i64" "@.str.trap.ovf" "0" aStr st)
  | .not =>
    let (r, st) := freshReg "not" st
    .ok (r, emitLine s!"  {r} = xor i1 {aStr}, true" st)
  | .floatNeg =>
    let (r, st) := freshReg "fneg" st
    let st := emitLine s!"  {r} = fneg double {aStr}" st
    .ok (emitCheckFinite r st)
  | .floatAbs =>
    let (r, st) := freshReg "fabs" st
    let st := emitLine s!"  {r} = call double @llvm.fabs.f64(double {aStr})" st
    .ok (emitCheckFinite r st)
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
    .ok (emitCheckFinite r st)
  | .floatFromInt =>
    let (r, st) := freshReg "sitofp" st
    .ok (r, emitLine s!"  {r} = sitofp i64 {aStr} to double" st)
  | .byteToInt =>
    let (r, st) := freshReg "b2i" st
    .ok (r, emitLine s!"  {r} = zext i8 {aStr} to i64" st)
  | .charToInt =>
    let (r, st) := freshReg "c2i" st
    .ok (r, emitLine s!"  {r} = zext i32 {aStr} to i64" st)
  | .byteFromInt => do
    let mbName <- match resTy with | .adt n => .ok n | _ => .error "unexpected return type for Byte.fromInt"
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
    let (jPtr, st) <- emitMakeCtor prog mbName 1 [("i8", bVal)] st
    let justEnd := st.currentBlock
    let st := emitLine s!"  br label %{mergeLbl}" st
    let st := emitLabel nothLbl st
    let (nPtr, st) <- emitMakeCtor prog mbName 0 [] st
    let nothEnd := st.currentBlock
    let st := emitLine s!"  br label %{mergeLbl}" st
    let st := emitLabel mergeLbl st
    let (phiR, st) := freshReg "mb" st
    let st := emitLine s!"  {phiR} = phi ptr [ {jPtr}, %{justEnd} ], [ {nPtr}, %{nothEnd} ]" st
    .ok (phiR, st)
  | .charFromInt => do
    let mcName <- match resTy with | .adt n => .ok n | _ => .error "unexpected return type for Char.fromInt"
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
    let (jPtr, st) <- emitMakeCtor prog mcName 1 [("i32", cVal)] st
    let justEnd := st.currentBlock
    let st := emitLine s!"  br label %{mergeLbl}" st
    let st := emitLabel nothLbl st
    let (nPtr, st) <- emitMakeCtor prog mcName 0 [] st
    let nothEnd := st.currentBlock
    let st := emitLine s!"  br label %{mergeLbl}" st
    let st := emitLabel mergeLbl st
    let (phiR, st) := freshReg "mc" st
    let st := emitLine s!"  {phiR} = phi ptr [ {jPtr}, %{justEnd} ], [ {nPtr}, %{nothEnd} ]" st
    .ok (phiR, st)
  | .stringLength =>
    let (r, st) := freshReg "slen" st
    .ok (r, emitLine s!"  {r} = call i64 @xylem_str_len(ptr {aStr})" st)
  | .stringFromInt =>
    let (r, st) := freshReg "sfi" st
    .ok (r, emitLine s!"  {r} = call ptr @xylem_str_from_int(i64 {aStr})" st)
  | .stringFromUtf8 => do
    let resName <- match resTy with | .adt n => .ok n | _ => .error "unexpected return type for String.fromUtf8"
    let (errSlot, st) := freshReg "uerrp" st
    let (sPtr, st) := freshReg "ustr" st
    let (errVal, st) := freshReg "uerr" st
    let st := emitLine s!"  {errSlot} = alloca i64" st
    let st := emitLine s!"  {sPtr} = call ptr @xylem_str_from_utf8_arr(ptr {aStr}, ptr {errSlot})" st
    let st := emitLine s!"  {errVal} = load i64, ptr {errSlot}" st
    emitResultPtrFromOutErr prog resName sPtr errVal true st
  | .arrayLength =>
    let (r, st) := freshReg "alen" st
    .ok (r, emitLine s!"  {r} = call i64 @xylem_arr_len(ptr {aStr})" st)
  | .arenaNew => do
    let elemTy <- match resTy with | .arena e => .ok e | _ => .error "unexpected return type for Arena.new"
    let elemLlvm <- llvmTyChecked prog elemTy
    let (esz, st) := emitSizeOf elemLlvm st
    let (r, st) := freshReg "arn" st
    .ok (r, emitLine s!"  {r} = call ptr @xylem_arena_new(i64 {esz})" st)
  | .arenaLen =>
    let (r, st) := freshReg "arnlen" st
    .ok (r, emitLine s!"  {r} = call i64 @xylem_arena_len(ptr {aStr})" st)
  | .fileOpenWrite => do
    let resName <- match resTy with | .adt n => .ok n | _ => .error "unexpected return type for File.openWrite"
    let (errSlot, st) := freshReg "ferrp" st
    let (fp, st) := freshReg "fp" st
    let (errVal, st) := freshReg "ferr" st
    let st := emitLine s!"  {errSlot} = alloca i64" st
    let st := emitLine s!"  {fp} = call ptr @xylem_file_open_write(ptr {aStr}, ptr {errSlot})" st
    let st := emitLine s!"  {errVal} = load i64, ptr {errSlot}" st
    emitResultPtrFromOutErr prog resName fp errVal false st
  | .fileOpenRead => do
    let resName <- match resTy with | .adt n => .ok n | _ => .error "unexpected return type for File.openRead"
    let (errSlot, st) := freshReg "ferrp" st
    let (fp, st) := freshReg "fp" st
    let (errVal, st) := freshReg "ferr" st
    let st := emitLine s!"  {errSlot} = alloca i64" st
    let st := emitLine s!"  {fp} = call ptr @xylem_file_open_read(ptr {aStr}, ptr {errSlot})" st
    let st := emitLine s!"  {errVal} = load i64, ptr {errSlot}" st
    emitResultPtrFromOutErr prog resName fp errVal false st
  | .fileReadAll => do
    let resName <- match resTy with | .tuple [_, .adt n] => .ok n | _ => .error "unexpected return type for File.readAll"
    let (errSlot, st) := freshReg "rerrp" st
    let (sPtr, st) := freshReg "rstr" st
    let (errVal, st) := freshReg "rerr" st
    let st := emitLine s!"  {errSlot} = alloca i64" st
    let st := emitLine s!"  {sPtr} = call ptr @xylem_file_read_all(ptr {aStr}, ptr {errSlot})" st
    let st := emitLine s!"  {errVal} = load i64, ptr {errSlot}" st
    let (resPtr, st) <- emitResultPtrNonNull prog resName sPtr errVal st
    .ok (emitMakePair "ptr" aStr "ptr" resPtr st)
  | .fileClose => do
    let resName <- match resTy with | .adt n => .ok n | _ => .error "unexpected return type for File.close"
    let (errVal, st) := freshReg "cerr" st
    let st := emitLine s!"  {errVal} = call i64 @xylem_file_close(ptr {aStr})" st
    emitResultUnitFromErr prog resName errVal st

private def emitBinOp (prog : CoreProgram) (op : CoreBinOp) (lhs rhs : String)
    (lhsTy rhsTy resTy : Ty) (st : EmitState) : Except String (String × EmitState) :=
  match op with
  | .add => .ok (emitOverflowBin "llvm.sadd.with.overflow.i64" "i64" "@.str.trap.ovf" lhs rhs st)
  | .sub => .ok (emitOverflowBin "llvm.ssub.with.overflow.i64" "i64" "@.str.trap.ovf" lhs rhs st)
  | .mul => .ok (emitOverflowBin "llvm.smul.with.overflow.i64" "i64" "@.str.trap.ovf" lhs rhs st)
  | .div => .ok (emitEuclidDivMod false lhs rhs st)
  | .mod => .ok (emitEuclidDivMod true lhs rhs st)
  | .intQuot =>
    let st := emitDivModGuard lhs rhs st
    let (r, st) := freshReg "quot" st
    .ok (r, emitLine s!"  {r} = sdiv i64 {lhs}, {rhs}" st)
  | .intRem =>
    let st := emitDivModGuard lhs rhs st
    let (r, st) := freshReg "rem" st
    .ok (r, emitLine s!"  {r} = srem i64 {lhs}, {rhs}" st)
  | .intCompare =>
    let (ltR, st) := freshReg "ilt" st
    let (eqR, st) := freshReg "ieq" st
    let st := emitLine s!"  {ltR} = icmp slt i64 {lhs}, {rhs}" st
    let st := emitLine s!"  {eqR} = icmp eq i64 {lhs}, {rhs}" st
    .ok (emitOrderingFromPreds ltR eqR st)
  | .floatAdd =>
    let (r, st) := freshReg "fadd" st
    .ok (emitCheckFinite r (emitLine s!"  {r} = fadd double {lhs}, {rhs}" st))
  | .floatSub =>
    let (r, st) := freshReg "fsub" st
    .ok (emitCheckFinite r (emitLine s!"  {r} = fsub double {lhs}, {rhs}" st))
  | .floatMul =>
    let (r, st) := freshReg "fmul" st
    .ok (emitCheckFinite r (emitLine s!"  {r} = fmul double {lhs}, {rhs}" st))
  | .floatDiv =>
    let (r, st) := freshReg "fdiv" st
    .ok (emitCheckFinite r (emitLine s!"  {r} = fdiv double {lhs}, {rhs}" st))
  | .floatLt =>
    let (r, st) := freshReg "fcmp" st
    .ok (r, emitLine s!"  {r} = fcmp olt double {lhs}, {rhs}" st)
  | .floatLe =>
    let (r, st) := freshReg "fcmp" st
    .ok (r, emitLine s!"  {r} = fcmp ole double {lhs}, {rhs}" st)
  | .floatGt =>
    let (r, st) := freshReg "fcmp" st
    .ok (r, emitLine s!"  {r} = fcmp ogt double {lhs}, {rhs}" st)
  | .floatGe =>
    let (r, st) := freshReg "fcmp" st
    .ok (r, emitLine s!"  {r} = fcmp oge double {lhs}, {rhs}" st)
  | .floatCompare =>
    let (ltR, st) := freshReg "flt" st
    let (eqR, st) := freshReg "feq" st
    let st := emitLine s!"  {ltR} = fcmp olt double {lhs}, {rhs}" st
    let st := emitLine s!"  {eqR} = fcmp oeq double {lhs}, {rhs}" st
    .ok (emitOrderingFromPreds ltR eqR st)
  | .byteAdd => .ok (emitOverflowBin "llvm.uadd.with.overflow.i8" "i8" "@.str.trap.bovf" lhs rhs st)
  | .byteSub => .ok (emitOverflowBin "llvm.usub.with.overflow.i8" "i8" "@.str.trap.bovf" lhs rhs st)
  | .byteCompare =>
    let (ltR, st) := freshReg "blt" st
    let (eqR, st) := freshReg "beq" st
    let st := emitLine s!"  {ltR} = icmp ult i8 {lhs}, {rhs}" st
    let st := emitLine s!"  {eqR} = icmp eq i8 {lhs}, {rhs}" st
    .ok (emitOrderingFromPreds ltR eqR st)
  | .charCompare =>
    let (ltR, st) := freshReg "clt" st
    let (eqR, st) := freshReg "ceq" st
    let st := emitLine s!"  {ltR} = icmp ult i32 {lhs}, {rhs}" st
    let st := emitLine s!"  {eqR} = icmp eq i32 {lhs}, {rhs}" st
    .ok (emitOrderingFromPreds ltR eqR st)
  | .boolCompare =>
    let (ltR, st) := freshReg "blt" st
    let (eqR, st) := freshReg "beq" st
    let st := emitLine s!"  {ltR} = icmp ult i1 {lhs}, {rhs}" st
    let st := emitLine s!"  {eqR} = icmp eq i1 {lhs}, {rhs}" st
    .ok (emitOrderingFromPreds ltR eqR st)
  | .unitCompare => .ok ("1", st)
  | .eqInt =>
    let (r, st) := freshReg "cmp" st
    .ok (r, emitLine s!"  {r} = icmp eq i64 {lhs}, {rhs}" st)
  | .neqInt =>
    let (r, st) := freshReg "cmp" st
    .ok (r, emitLine s!"  {r} = icmp ne i64 {lhs}, {rhs}" st)
  | .eqByte =>
    let (r, st) := freshReg "cmp" st
    .ok (r, emitLine s!"  {r} = icmp eq i8 {lhs}, {rhs}" st)
  | .neqByte =>
    let (r, st) := freshReg "cmp" st
    .ok (r, emitLine s!"  {r} = icmp ne i8 {lhs}, {rhs}" st)
  | .eqFloat =>
    let (r, st) := freshReg "cmp" st
    .ok (r, emitLine s!"  {r} = fcmp oeq double {lhs}, {rhs}" st)
  | .neqFloat =>
    let (r, st) := freshReg "cmp" st
    .ok (r, emitLine s!"  {r} = fcmp one double {lhs}, {rhs}" st)
  | .eqBool =>
    let (r, st) := freshReg "cmp" st
    .ok (r, emitLine s!"  {r} = icmp eq i1 {lhs}, {rhs}" st)
  | .neqBool =>
    let (r, st) := freshReg "cmp" st
    .ok (r, emitLine s!"  {r} = icmp ne i1 {lhs}, {rhs}" st)
  | .eqChar =>
    let (r, st) := freshReg "cmp" st
    .ok (r, emitLine s!"  {r} = icmp eq i32 {lhs}, {rhs}" st)
  | .neqChar =>
    let (r, st) := freshReg "cmp" st
    .ok (r, emitLine s!"  {r} = icmp ne i32 {lhs}, {rhs}" st)
  | .eqString =>
    let (r, st) := freshReg "seq" st
    .ok (r, emitLine s!"  {r} = call zeroext i1 @xylem_str_eq(ptr {lhs}, ptr {rhs})" st)
  | .neqString =>
    let (eqR, st) := freshReg "seq" st
    let (r, st) := freshReg "sneq" st
    let st := emitLine s!"  {eqR} = call zeroext i1 @xylem_str_eq(ptr {lhs}, ptr {rhs})" st
    .ok (r, emitLine s!"  {r} = xor i1 {eqR}, true" st)
  | .eqUnit => .ok ("true", st)
  | .neqUnit => .ok ("false", st)
  | .lt =>
    let (r, st) := freshReg "cmp" st
    .ok (r, emitLine s!"  {r} = icmp slt i64 {lhs}, {rhs}" st)
  | .le =>
    let (r, st) := freshReg "cmp" st
    .ok (r, emitLine s!"  {r} = icmp sle i64 {lhs}, {rhs}" st)
  | .gt =>
    let (r, st) := freshReg "cmp" st
    .ok (r, emitLine s!"  {r} = icmp sgt i64 {lhs}, {rhs}" st)
  | .ge =>
    let (r, st) := freshReg "cmp" st
    .ok (r, emitLine s!"  {r} = icmp sge i64 {lhs}, {rhs}" st)
  | .stringAppend =>
    let (r, st) := freshReg "sapp" st
    .ok (r, emitLine s!"  {r} = call ptr @xylem_str_append(ptr {lhs}, ptr {rhs})" st)
  | .stringCompare =>
    let (r, st) := freshReg "scmp" st
    .ok (r, emitLine s!"  {r} = call i32 @xylem_str_cmp(ptr {lhs}, ptr {rhs})" st)
  | .stringByteAt =>
    let (r, st) := freshReg "sba" st
    .ok (r, emitLine s!"  {r} = call zeroext i8 @xylem_str_byte_at(ptr {lhs}, i64 {rhs})" st)
  | .arrayGet => do
    let elemLlvm <- llvmTyChecked prog resTy
    let (slot, st) := freshReg "aslot" st
    let (val, st) := freshReg "aget" st
    let st := emitLine s!"  {slot} = call ptr @xylem_arr_slot_ptr(ptr {lhs}, i64 {rhs})" st
    let st := emitLine s!"  {val} = load {elemLlvm}, ptr {slot}" st
    .ok (val, st)
  | .arrayPush => do
    let elemLlvm <- llvmTyChecked prog rhsTy
    let (slot, st) := freshReg "pslot" st
    let st := emitLine s!"  {slot} = call ptr @xylem_arr_push_slot(ptr {lhs})" st
    let st := emitLine s!"  store {elemLlvm} {rhs}, ptr {slot}" st
    .ok (lhs, st)
  | .arrayAppend =>
    let (r, st) := freshReg "aapp" st
    .ok (r, emitLine s!"  {r} = call ptr @xylem_arr_append(ptr {lhs}, ptr {rhs})" st)
  | .arenaAlloc => do
    let elemLlvm <- llvmTyChecked prog rhsTy
    let _ := lhsTy
    let (idPtr, st) := freshReg "aidp" st
    let (slot, st) := freshReg "aslot" st
    let (idVal, st) := freshReg "aid" st
    let st := emitLine s!"  {idPtr} = alloca i64" st
    let st := emitLine s!"  {slot} = call ptr @xylem_arena_alloc_slot(ptr {lhs}, ptr {idPtr})" st
    let st := emitLine s!"  store {elemLlvm} {rhs}, ptr {slot}" st
    let st := emitLine s!"  {idVal} = load i64, ptr {idPtr}" st
    .ok (emitMakePair "ptr" lhs "i64" idVal st)
  | .arenaGet => do
    let elemLlvm <- llvmTyChecked prog resTy
    let (slot, st) := freshReg "agslot" st
    let (val, st) := freshReg "arget" st
    let st := emitLine s!"  {slot} = call ptr @xylem_arena_slot_ptr(ptr {lhs}, i64 {rhs})" st
    let st := emitLine s!"  {val} = load {elemLlvm}, ptr {slot}" st
    .ok (val, st)
  | .consolePrint =>
    let st := emitLine s!"  call void @xylem_console_print(ptr {rhs})" st
    .ok (lhs, st)
  | .consolePrintInt =>
    let st := emitLine s!"  call void @xylem_console_print_int(i64 {rhs})" st
    .ok (lhs, st)
  | .fileWrite => do
    let (errVal, st) := freshReg "werr" st
    let st := emitLine s!"  {errVal} = call i64 @xylem_file_write(ptr {lhs}, ptr {rhs})" st
    let resName <- match resTy with | .tuple [_, .adt n] => .ok n | _ => .error "unexpected return type for File.write"
    let (resPtr, st) <- emitResultUnitFromErr prog resName errVal st
    .ok (emitMakePair "ptr" lhs "ptr" resPtr st)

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
  | .byte => "i8 zeroext"
  | other => llvmTy prog other

private def ffiRetTyStr (prog : CoreProgram) (t : Ty) : String :=
  match t.unborrow with
  | .unit => "void"
  | .bool => "zeroext i1"
  | .byte => "zeroext i8"
  | other => llvmTy prog other

private def dedupIntBranches (brs : List (Int × CoreExpr)) : List (Int × CoreExpr) :=
  let rec go (seen : List Int) : List (Int × CoreExpr) -> List (Int × CoreExpr)
    | [] => []
    | (k, e) :: rest =>
      if seen.contains k then go seen rest
      else (k, e) :: go (k :: seen) rest
  go [] brs

private def emitExpr (fuel : Nat) (prog : CoreProgram) (strTbl : StrTable) (vmap : VarMap)
    (isTail : Bool) (expr : CoreExpr) (st : EmitState) : Except String (String × EmitState) :=
  match fuel with
  | 0 => .error "LLVM emission recursion depth limit exceeded"
  | fuel' + 1 =>
    match expr with
    | .atom a => do
      let s <- renderAtom vmap a
      .ok (s, st)
    | .stringLit s => do
      let (gName, byteLen) <- lookupStrGlobal s strTbl
      let (r, st) := freshReg "str" st
      .ok (r, emitLine s!"  {r} = call ptr @xylem_str_from_lit(ptr {gName}, i64 {byteLen})" st)
    | .unary op arg resTy => do
      let aStr <- renderAtom vmap arg
      emitUnaryOp prog op aStr resTy st
    | .binary op lhs rhs resTy => do
      let lStr <- renderAtom vmap lhs
      let rStr <- renderAtom vmap rhs
      emitBinOp prog op lStr rStr lhs.ty rhs.ty resTy st
    | .callDirect fnName args retTy => do
      let retLlvm <- llvmTyChecked prog retTy
      let argStrs <- args.mapM fun a => do
        let aty <- llvmTyChecked prog a.ty
        let av <- renderAtom vmap a
        .ok s!"{aty} {av}"
      let (r, st) := freshReg "call" st
      let tailPrefix := if isTail then "tail " else ""
      let callLine := s!"  {r} = {tailPrefix}call {retLlvm} {llvmFnName fnName}({String.intercalate ", " argStrs})"
      .ok (r, emitLine callLine st)
    | .callForeign cSymbol args retTy => do
      let _ <- llvmTyChecked prog retTy
      let isZeroArgUnit :=
        match args with
        | [a] => a.ty.unborrow == Ty.unit
        | _ => false
      let argStrs <-
        if isZeroArgUnit then .ok []
        else
          args.mapM fun (a : Atom) => do
            let _ <- llvmTyChecked prog a.ty
            let av <- renderAtom vmap a
            .ok s!"{ffiParamTyStr prog a.ty} {av}"
      match retTy.unborrow with
      | .unit =>
        let st := emitLine s!"  call void @{cSymbol}({String.intercalate ", " argStrs})" st
        .ok ("0", st)
      | .float =>
        let (r, st) := freshReg "ffi" st
        let st := emitLine s!"  {r} = call {ffiRetTyStr prog retTy} @{cSymbol}({String.intercalate ", " argStrs})" st
        .ok (emitCheckFinite r st)
      | .char =>
        let (r, st) := freshReg "ffi" st
        let st := emitLine s!"  {r} = call {ffiRetTyStr prog retTy} @{cSymbol}({String.intercalate ", " argStrs})" st
        .ok (emitCheckCharScalar r st)
      | _ =>
        let (r, st) := freshReg "ffi" st
        let st := emitLine s!"  {r} = call {ffiRetTyStr prog retTy} @{cSymbol}({String.intercalate ", " argStrs})" st
        .ok (r, st)
    | .makeClosure cloFnName captures _ => do
      let (envPtr, st1) <-
        if captures.isEmpty then
          .ok ("null", st)
        else do
          let capPairs <- captures.mapM fun a => do
            let aty <- llvmTyChecked prog a.ty
            let av <- renderAtom vmap a
            .ok (aty, av)
          let envStructTy := llvmStructTy (capPairs.map Prod.fst)
          let (mem, s0) := emitAllocStruct envStructTy st
          let (_, sEnd) :=
            capPairs.foldl
              (fun (idx, s) (aty, av) =>
                (idx + 1, emitStoreField envStructTy mem idx aty av s))
              (0, s0)
          .ok (mem, sEnd)
      let cloStructTy := "{ ptr, ptr }"
      let (cloMem, st2) := emitAllocStruct cloStructTy st1
      let st3 := emitStoreField cloStructTy cloMem 0 "ptr" (llvmVtabName cloFnName) st2
      let st4 := emitStoreField cloStructTy cloMem 1 "ptr" envPtr st3
      .ok (cloMem, st4)
    | .callClosure callee args retTy => do
      let retLlvm <- llvmTyChecked prog retTy
      let cloPtr <- renderAtom vmap callee
      let cloStructTy := "{ ptr, ptr }"
      let vtabStructTy := "{ ptr, ptr, ptr }"
      let (vtabPtr, st1) := emitLoadField cloStructTy cloPtr 0 "ptr" st
      let (envPtr, st2) := emitLoadField cloStructTy cloPtr 1 "ptr" st1
      let (fnPtr, st3) := emitLoadField vtabStructTy vtabPtr 0 "ptr" st2
      let renderedArgs <- args.mapM fun a => do
        let aty <- llvmTyChecked prog a.ty
        let av <- renderAtom vmap a
        .ok s!"{aty} {av}"
      let argStrs := ("ptr " ++ envPtr) :: renderedArgs
      let (r, st4) := freshReg "icall" st3
      let callLine := s!"  {r} = call {retLlvm} {fnPtr}({String.intercalate ", " argStrs})"
      .ok (r, emitLine callLine st4)
    | .makeTuple elems _ => do
      let elemPairs <- elems.mapM fun a => do
        let aty <- llvmTyChecked prog a.ty
        let av <- renderAtom vmap a
        .ok (aty, av)
      let structTy := llvmStructTy (elemPairs.map Prod.fst)
      let (mem, st0) := emitAllocStruct structTy st
      let (_, stEnd) :=
        elemPairs.foldl
          (fun (idx, s) (aty, av) =>
            (idx + 1, emitStoreField structTy mem idx aty av s))
          (0, st0)
      .ok (mem, stEnd)
    | .tupleProj target idx resTy => do
      let resLlvm <- llvmTyChecked prog resTy
      let elemTys <-
        match target.ty.unborrow with
        | .tuple ts => ts.mapM (llvmTyChecked prog)
        | _ => .error "tupleProj applied to non-tuple target in LLVM codegen"
      let structTy := llvmStructTy elemTys
      let tStr <- renderAtom vmap target
      .ok (emitLoadField structTy tStr idx resLlvm st)
    | .makeRecord _ fields _ => do
      let fieldPairs <- fields.mapM fun a => do
        let aty <- llvmTyChecked prog a.ty
        let av <- renderAtom vmap a
        .ok (aty, av)
      let structTy := llvmStructTy (fieldPairs.map Prod.fst)
      let (mem, st0) := emitAllocStruct structTy st
      let (_, stEnd) :=
        fieldPairs.foldl
          (fun (idx, s) (aty, av) =>
            (idx + 1, emitStoreField structTy mem idx aty av s))
          (0, st0)
      .ok (mem, stEnd)
    | .recordProj target monoName idx resTy => do
      let resLlvm <- llvmTyChecked prog resTy
      let fieldTys <-
        match findMonoRecord prog monoName with
        | some r => r.fields.mapM (fun (_, t) => llvmTyChecked prog t)
        | none => .error s!"unknown monomorphic record `{monoName}` in recordProj"
      let structTy := llvmStructTy fieldTys
      let tStr <- renderAtom vmap target
      .ok (emitLoadField structTy tStr idx resLlvm st)
    | .recordSetInPlace target monoName idx val _ => do
      let valLlvm <- llvmTyChecked prog val.ty
      let fieldTys <-
        match findMonoRecord prog monoName with
        | some r => r.fields.mapM (fun (_, t) => llvmTyChecked prog t)
        | none => .error s!"unknown monomorphic record `{monoName}` in recordSetInPlace"
      let structTy := llvmStructTy fieldTys
      let tStr <- renderAtom vmap target
      let vStr <- renderAtom vmap val
      let st1 := emitStoreField structTy tStr idx valLlvm vStr st
      .ok (tStr, st1)
    | .makeCtor monoName tag fields _ => do
      let pairs <- fields.mapM fun a => do
        let aty <- llvmTyChecked prog a.ty
        let av <- renderAtom vmap a
        .ok (aty, av)
      emitMakeCtor prog monoName tag pairs st
    | .ctorTag target monoName => do
      let tStr <- renderAtom vmap target
      match findMonoAdt prog monoName with
      | some madt =>
        match madt.repr with
        | .fieldlessEnum =>
          let (r, st) := freshReg "tag" st
          .ok (r, emitLine s!"  {r} = zext i32 {tStr} to i64" st)
        | .unboxedWrapper _ => .ok ("0", st)
        | .boxedTagged =>
          let (t32, st1) := freshReg "tag32" st
          let (t64, st2) := freshReg "tag" st1
          let st3 := emitLine s!"  {t32} = load i32, ptr {tStr}" st2
          .ok (t64, emitLine s!"  {t64} = zext i32 {t32} to i64" st3)
      | none => .error s!"unknown monomorphic ADT `{monoName}` in ctorTag"
    | .ctorProj target monoName tag idx resTy => do
      let resLlvm <- llvmTyChecked prog resTy
      let tStr <- renderAtom vmap target
      match findMonoAdt prog monoName with
      | some madt =>
        match madt.repr with
        | .fieldlessEnum => .error s!"ctorProj on fieldless enum `{monoName}`"
        | .unboxedWrapper _ => .ok (tStr, st)
        | .boxedTagged =>
          let fieldTys <-
            match madt.ctors.find? (fun c => c.tag == tag) with
            | some c => c.fields.mapM (llvmTyChecked prog)
            | none => .error s!"unknown constructor tag {tag} on ADT `{monoName}`"
          let structTy := llvmStructTy ("i32" :: fieldTys)
          .ok (emitLoadField structTy tStr (idx + 1) resLlvm st)
      | none => .error s!"unknown monomorphic ADT `{monoName}` in ctorProj"
    | .makeArray elems elemTy => do
      let elemLlvm <- llvmTyChecked prog elemTy
      let elemVals <- elems.mapM (renderAtom vmap)
      let (esz, st) := emitSizeOf elemLlvm st
      let (arr, st) := freshReg "arr" st
      let st := emitLine s!"  {arr} = call ptr @xylem_arr_new(i64 {esz}, i64 {elems.length})" st
      let stEnd := elemVals.foldl (fun s av =>
        let (slot, s1) := freshReg "eslot" s
        let s2 := emitLine s!"  {slot} = call ptr @xylem_arr_push_slot(ptr {arr})" s1
        emitLine s!"  store {elemLlvm} {av}, ptr {slot}" s2) st
      .ok (arr, stEnd)
    | .arraySet arr idx val elemTy => do
      let arrStr <- renderAtom vmap arr
      let idxStr <- renderAtom vmap idx
      let valStr <- renderAtom vmap val
      let elemLlvm <- llvmTyChecked prog elemTy
      let (slot, st) := freshReg "sslot" st
      let st := emitLine s!"  {slot} = call ptr @xylem_arr_slot_ptr(ptr {arrStr}, i64 {idxStr})" st
      let st :=
        if prog.needsDrop elemTy then
          let (oldV, s1) := freshReg "oldel" st
          let s2 := emitLine s!"  {oldV} = load {elemLlvm}, ptr {slot}" s1
          emitLine s!"  call void {llvmDropName elemTy}({elemLlvm} {oldV})" s2
        else st
      let st := emitLine s!"  store {elemLlvm} {valStr}, ptr {slot}" st
      .ok (arrStr, st)
    | .arraySwap arr iAtom jAtom _ => do
      let arrStr <- renderAtom vmap arr
      let iStr <- renderAtom vmap iAtom
      let jStr <- renderAtom vmap jAtom
      let st := emitLine s!"  call void @xylem_arr_swap(ptr {arrStr}, i64 {iStr}, i64 {jStr})" st
      .ok (arrStr, st)
    | .borrowVal target _ => do
      let tStr <- renderAtom vmap target
      .ok (tStr, st)
    | .takeOwned target _ => do
      let tStr <- renderAtom vmap target
      .ok (tStr, st)
    | .cloneVal target ty => do
      let ownedTy := ty.unborrow
      let srcStr <- renderAtom vmap target
      if prog.needsDrop ownedTy then
        let lt <- llvmTyChecked prog ownedTy
        let (r, st) := freshReg "cln" st
        .ok (r, emitLine s!"  {r} = call {lt} {llvmCloneName ownedTy}({lt} {srcStr})" st)
      else
        .ok (srcStr, st)
    | .dropVal target ty => do
      let ownedTy := ty.unborrow
      let tStr <- renderAtom vmap target
      if prog.needsDrop ownedTy then
        let lt <- llvmTyChecked prog ownedTy
        let st := emitLine s!"  call void {llvmDropName ownedTy}({lt} {tStr})" st
        .ok ("0", st)
      else
        .ok ("0", st)
    | .freeShallow target => do
      let tStr <- renderAtom vmap target
      let st := emitLine s!"  call void @xylem_free(ptr {tStr})" st
      .ok ("0", st)
    | .letVal name _ rhs body => do
      let (rhsReg, st1) <- emitExpr fuel' prog strTbl vmap false rhs st
      emitExpr fuel' prog strTbl ((name, rhsReg) :: vmap) isTail body st1
    | .caseBool scrut onTrue onFalse resTy => do
      let resLlvm <- llvmTyChecked prog resTy
      let scrutStr <- renderAtom vmap scrut
      let (thenLbl, st) := freshLbl "then" st
      let (elseLbl, st) := freshLbl "else" st
      let (mergeLbl, st) := freshLbl "merge" st
      let st := emitLine s!"  br i1 {scrutStr}, label %{thenLbl}, label %{elseLbl}" st
      let st := emitLabel thenLbl st
      let (thenVal, st) <- emitExpr fuel' prog strTbl vmap false onTrue st
      let thenEnd := st.currentBlock
      let st := emitLine s!"  br label %{mergeLbl}" st
      let st := emitLabel elseLbl st
      let (elseVal, st) <- emitExpr fuel' prog strTbl vmap false onFalse st
      let elseEnd := st.currentBlock
      let st := emitLine s!"  br label %{mergeLbl}" st
      let st := emitLabel mergeLbl st
      let (phiReg, st) := freshReg "phi" st
      let st := emitLine s!"  {phiReg} = phi {resLlvm} [ {thenVal}, %{thenEnd} ], [ {elseVal}, %{elseEnd} ]" st
      .ok (phiReg, st)
    | .caseInt scrut branches defaultBranch resTy => do
      let uniqueBranches := dedupIntBranches branches
      match uniqueBranches with
      | [] => emitExpr fuel' prog strTbl vmap isTail defaultBranch st
      | _ =>
        let resLlvm <- llvmTyChecked prog resTy
        let scrutStr <- renderAtom vmap scrut
        let (defLbl, st0) := freshLbl "sw_def" st
        let (mergeLbl, st1) := freshLbl "sw_merge" st0
        let mut st := st1
        let mut labeledBranches : List (Int × String × CoreExpr) := []
        for (k, brExpr) in uniqueBranches do
          let (lbl, st') := freshLbl "sw_arm" st
          st := st'
          labeledBranches := labeledBranches ++ [(k, lbl, brExpr)]
        let casesStr := String.intercalate " "
          (labeledBranches.map (fun (k, lbl, _) => s!"i64 {k}, label %{lbl}"))
        st := emitLine s!"  switch i64 {scrutStr}, label %{defLbl} [ {casesStr} ]" st
        let mut phiEntries : List (String × String) := []
        for (_, lbl, brExpr) in labeledBranches do
          st := emitLabel lbl st
          let (bVal, st') <- emitExpr fuel' prog strTbl vmap false brExpr st
          let endBlk := st'.currentBlock
          st := emitLine s!"  br label %{mergeLbl}" st'
          phiEntries := phiEntries ++ [(bVal, endBlk)]
        st := emitLabel defLbl st
        let (defVal, st') <- emitExpr fuel' prog strTbl vmap false defaultBranch st
        let defEnd := st'.currentBlock
        st := emitLine s!"  br label %{mergeLbl}" st'
        phiEntries := phiEntries ++ [(defVal, defEnd)]
        st := emitLabel mergeLbl st
        let (phiReg, st') := freshReg "phi" st
        let phiStr := String.intercalate ", "
          (phiEntries.map (fun (v, blk) => s!"[ {v}, %{blk} ]"))
        st := emitLine s!"  {phiReg} = phi {resLlvm} {phiStr}" st'
        .ok (phiReg, st)
    | .trap reason resTy => do
      let resLlvm <- llvmTyChecked prog resTy
      let (trapLbl, st1) := freshLbl "trap_unreach" st
      let (contLbl, st2) := freshLbl "after_trap" st1
      let st3 := emitLine s!"  br label %{trapLbl}" st2
      let st4 := emitLabel trapLbl st3
      let st5 := emitTrapBranch (trapGlobalFor reason) st4
      let st6 := emitLabel contLbl st5
      .ok (dummyValFor resLlvm, st6)

/-! Collect string literals and drop/clone types exhaustively across the whole `CoreProgram`. -/
private def collectExprMeta (fuel : Nat) (strs : List String) (dropTys cloneTys : List Ty)
    (e : CoreExpr) : Except String (List String × List Ty × List Ty) :=
  match fuel with
  | 0 => .error "LLVM metadata collection recursion depth limit exceeded"
  | fuel' + 1 =>
    let addStr (s : String) (acc : List String) := if acc.contains s then acc else acc ++ [s]
    let addTy (t : Ty) (acc : List Ty) :=
      let u := t.unborrow
      if acc.contains u then acc else acc ++ [u]
    match e with
    | .stringLit s => .ok (addStr s strs, dropTys, cloneTys)
    | .dropVal _ ty => .ok (strs, addTy ty dropTys, cloneTys)
    | .cloneVal _ ty => .ok (strs, dropTys, addTy ty cloneTys)
    | .arraySet _ _ _ ety => .ok (strs, addTy ety dropTys, cloneTys)
    | .letVal _ _ rhs body => do
      let (s1, d1, c1) <- collectExprMeta fuel' strs dropTys cloneTys rhs
      collectExprMeta fuel' s1 d1 c1 body
    | .caseBool _ onT onF _ => do
      let (s1, d1, c1) <- collectExprMeta fuel' strs dropTys cloneTys onT
      collectExprMeta fuel' s1 d1 c1 onF
    | .caseInt _ brs defB _ => do
      let (s1, d1, c1) <- brs.foldlM (fun (sa, da, ca) (_, be) => collectExprMeta fuel' sa da ca be) (strs, dropTys, cloneTys)
      collectExprMeta fuel' s1 d1 c1 defB
    | .atom _ | .unary _ _ _ | .binary _ _ _ _ | .callDirect _ _ _ | .callForeign _ _ _
    | .makeClosure _ _ _ | .callClosure _ _ _ | .makeTuple _ _ | .tupleProj _ _ _
    | .makeRecord _ _ _ | .recordProj _ _ _ _ | .recordSetInPlace _ _ _ _ _
    | .makeCtor _ _ _ _ | .ctorTag _ _ | .ctorProj _ _ _ _ _
    | .makeArray _ _ | .arraySwap _ _ _ _ | .borrowVal _ _ | .takeOwned _ _
    | .freeShallow _ | .trap _ _ =>
      .ok (strs, dropTys, cloneTys)

private def expandTransitiveTys (prog : CoreProgram) (seeds : List Ty) : Except String (List Ty) :=
  let rec go (fuel : Nat) (work : List Ty) (done : List Ty) : Except String (List Ty) :=
    match fuel with
    | 0 =>
      match work with
      | [] => .ok done
      | _ => .error "transitive drop/clone type expansion limit (1024) exceeded in LLVM codegen"
    | fuel' + 1 =>
      match work with
      | [] => .ok done
      | t :: rest =>
        let u := t.unborrow
        if !prog.needsDrop u || done.any (fun x => mangleLlvmTy x == mangleLlvmTy u) then
          go fuel' rest done
        else
          let children? : Except String (List Ty) :=
            match u with
            | .array e | .arena e => .ok [e]
            | .tuple es => .ok es
            | .record mn =>
              match findMonoRecord prog mn with
              | some r => .ok (r.fields.map Prod.snd)
              | none => .error s!"unknown monomorphic record `{mn}` during drop/clone expansion"
            | .adt mn =>
              match findMonoAdt prog mn with
              | some a =>
                match a.repr with
                | .fieldlessEnum => .ok []
                | .unboxedWrapper inner => .ok [inner]
                | .boxedTagged => .ok (a.ctors.foldl (fun acc c => acc ++ c.fields) [])
              | none => .error s!"unknown monomorphic ADT `{mn}` during drop/clone expansion"
            | .string | .fn _ _ | .int | .byte | .float | .bool | .char | .unit
            | .console | .file | .borrow _ => .ok []
          match children? with
          | .error err => .error err
          | .ok children => go fuel' (children ++ rest) (done ++ [u])
  go 1024 seeds []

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
            s := emitTrapBranch "@.str.trap.unreach" s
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
  let encName := encodeLlvmIdent clo.name
  let dropFnName := s!"@xy_drop_env_{encName}"
  let cloneFnName := s!"@xy_clone_env_{encName}"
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

private def emitFunction (prog : CoreProgram) (strTbl : StrTable) (fn : CoreFn) : Except String String := do
  let _ <- llvmTyChecked prog fn.retTy
  for (_, t) in fn.params do
    let _ <- llvmTyChecked prog t
  let paramDefs := fn.params.map (fun (n, t) => s!"{llvmParamAttr prog t} {llvmParamName n}")
  let initMap : VarMap := fn.params.map (fun (n, _) => (n, llvmParamName n))
  let header := s!"define {llvmTy prog fn.retTy} {llvmFnName fn.name}({String.intercalate ", " paramDefs}) \{"
  let st0 : EmitState := { nextId := 0, currentBlock := "entry", lines := ["entry:", header] }
  let (retVal, st1) <- emitExpr (llvmExprDepth fn.body + 1) prog strTbl initMap true fn.body st0
  let st2 := emitLine s!"  ret {llvmTy prog fn.retTy} {retVal}" st1
  let st3 := emitLine "}" st2
  .ok (String.intercalate "\n" st3.lines.reverse)

private def emitClosureFunction (prog : CoreProgram) (strTbl : StrTable) (clo : CoreClosureFn) :
    Except String String := do
  let _ <- llvmTyChecked prog clo.retTy
  for (_, t) in clo.params do
    let _ <- llvmTyChecked prog t
  for (_, t) in clo.captures do
    let _ <- llvmTyChecked prog t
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
  let (retVal, st2) <- emitExpr (llvmExprDepth clo.body + 1) prog strTbl initMap true clo.body st1
  let st3 := emitLine s!"  ret {llvmTy prog clo.retTy} {retVal}" st2
  let st4 := emitLine "}" st3
  .ok (String.intercalate "\n" st4.lines.reverse)

private def emitMainWrapper (mainFn : CoreFn) : Except String String := do
  let bodyLines : List String <-
    match mainFn.params, mainFn.retTy with
    | [(_, .console)], .console =>
      .ok
        [ "  %_c = call i8 @xy_fn_main(i8 0)"
        , "  call void @xylem_check_leaks_if_enabled()"
        , "  ret i32 0"
        ]
    | [], .int =>
      .ok
        [ "  %res = call i64 @xy_fn_main()"
        , "  call void @xylem_print_i64(i64 %res)"
        , "  call void @xylem_check_leaks_if_enabled()"
        , "  ret i32 0"
        ]
    | [], .byte =>
      .ok
        [ "  %res = call i8 @xy_fn_main()"
        , "  call void @xylem_print_byte(i8 zeroext %res)"
        , "  call void @xylem_check_leaks_if_enabled()"
        , "  ret i32 0"
        ]
    | [], .float =>
      .ok
        [ "  %res = call double @xy_fn_main()"
        , "  call void @xylem_print_f64(double %res)"
        , "  call void @xylem_check_leaks_if_enabled()"
        , "  ret i32 0"
        ]
    | [], .bool =>
      .ok
        [ "  %res = call i1 @xy_fn_main()"
        , "  call void @xylem_print_bool(i1 zeroext %res)"
        , "  call void @xylem_check_leaks_if_enabled()"
        , "  ret i32 0"
        ]
    | [], .char =>
      .ok
        [ "  %res = call i32 @xy_fn_main()"
        , "  call void @xylem_print_char(i32 %res)"
        , "  call void @xylem_check_leaks_if_enabled()"
        , "  ret i32 0"
        ]
    | [], .string =>
      .ok
        [ "  %res = call ptr @xy_fn_main()"
        , "  call void @xylem_print_str(ptr %res)"
        , "  call void @xylem_str_free(ptr %res)"
        , "  call void @xylem_check_leaks_if_enabled()"
        , "  ret i32 0"
        ]
    | [], .unit =>
      .ok
        [ "  %res = call i8 @xy_fn_main()"
        , "  call void @xylem_print_unit()"
        , "  call void @xylem_check_leaks_if_enabled()"
        , "  ret i32 0"
        ]
    | [], otherTy =>
      .error s!"unsupported `main` return type `{repr otherTy}` for native entry wrapper (expected Int, Byte, Float, Bool, Char, String, Unit, or Console -> Console)"
    | _, _ =>
      .ok
        [ "  call void @xylem_trap(ptr @.str.trap.main)"
        , "  unreachable"
        ]
  .ok <| String.intercalate "\n"
    ([ "define i32 @main() {"
     , "entry:"
     ] ++ bodyLines ++ [ "}" ])

/-- Emit a complete standalone LLVM IR module (`.ll`) from a Milestone 3 `CoreProgram`.
    Fails closed (`.error`) if expression depth, type nesting, metadata expansion, or
    variable/string resolution limits are exceeded. -/
def emitLlvmModule (prog : CoreProgram) (includeMainWrapper : Bool := true) : Except String String := do
  -- 1. Collect all string literals + drop/clone seed types across functions, closures, and main.
  let mut ss : List String := []
  let mut ds : List Ty := []
  let mut cs : List Ty := []
  for f in prog.functions do
    let (s1, d1, c1) <- collectExprMeta (llvmExprDepth f.body + 1) ss ds cs f.body
    ss := s1; ds := d1; cs := c1
  for c in prog.closures do
    let (s1, d1, c1) <- collectExprMeta (llvmExprDepth c.body + 1) ss ds cs c.body
    ss := s1; ds := d1; cs := c1
    for (_, cty) in c.captures do
      if prog.needsDrop cty then
        if !ds.contains cty.unborrow then ds := ds ++ [cty.unborrow]
        if !cs.contains cty.unborrow then cs := cs ++ [cty.unborrow]
  if let some mf := prog.functions.find? (fun f => f.name == "main") then
    if prog.needsDrop mf.retTy && mf.retTy != .string then
      ds := ds ++ [mf.retTy.unborrow]

  let strTbl : StrTable :=
    (List.range ss.length).zip ss |>.map fun (idx, s) =>
      (s, s!"@.str.lit.{idx}", s.toUTF8.size)

  let strGlobalLines : List String :=
    strTbl.map fun (s, gName, byteLen) =>
      s!"{gName} = private unnamed_addr constant [{byteLen + 1} x i8] {formatLlvmBytes s.toUTF8}"

  let foreignDeclLines : List String <-
    prog.foreigns.mapM fun ff => do
      for pt in ff.paramTys do
        let _ <- llvmTyChecked prog pt
      let _ <- llvmTyChecked prog ff.retTy
      let ps :=
        match ff.paramTys with
        | [.unit] => []
        | pts => pts.map (ffiParamTyStr prog)
      .ok s!"declare {ffiRetTyStr prog ff.retTy} @{ff.cSymbol}({String.intercalate ", " ps})"

  for a in prog.adts do
    let _ <- llvmTyChecked prog (.adt a.monoName)
  for r in prog.records do
    let _ <- llvmTyChecked prog (.record r.monoName)

  let allDropTys <- expandTransitiveTys prog ds
  let allCloneTys <- expandTransitiveTys prog cs
  for dt in allDropTys do
    let _ <- llvmTyChecked prog dt
  for ct in allCloneTys do
    let _ <- llvmTyChecked prog ct

  let preamble : List String :=
    [ s!"; Xylem compiled module: {prog.moduleName} (layer: {prog.layer.name})"
    , "@.str.trap.ovf = private unnamed_addr constant [17 x i8] c\"integer overflow\\00\""
    , "@.str.trap.div0 = private unnamed_addr constant [17 x i8] c\"division by zero\\00\""
    , "@.str.trap.nan = private unnamed_addr constant [17 x i8] c\"non-finite float\\00\""
    , "@.str.trap.bovf = private unnamed_addr constant [14 x i8] c\"byte overflow\\00\""
    , "@.str.trap.oob = private unnamed_addr constant [20 x i8] c\"index out of bounds\\00\""
    , "@.str.trap.unreach = private unnamed_addr constant [20 x i8] c\"unreachable pattern\\00\""
    , "@.str.trap.char = private unnamed_addr constant [23 x i8] c\"invalid unicode scalar\\00\""
    , "@.str.trap.main = private unnamed_addr constant [25 x i8] c\"invalid main entry point\\00\""
    ]
    ++ strGlobalLines
    ++ [ ""
       , "declare void @xylem_trap(ptr) noreturn"
       , "declare ptr @xylem_alloc(i64)"
       , "declare void @xylem_free(ptr)"
       , "declare void @xylem_check_leaks_if_enabled()"
       , "declare void @xylem_print_i64(i64)"
       , "declare void @xylem_print_byte(i8 zeroext)"
       , "declare void @xylem_print_f64(double)"
       , "declare void @xylem_print_bool(i1 zeroext)"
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
       , "declare zeroext i8 @xylem_str_byte_at(ptr, i64)"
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
  let cloBlocks <- prog.closures.mapM (emitClosureFunction prog strTbl)
  let fnBlocks <- prog.functions.mapM (emitFunction prog strTbl)
  let mainBlock : List String <-
    if includeMainWrapper then
      match prog.functions.find? (fun f => f.name == "main") with
      | some mf => do
        let w <- emitMainWrapper mf
        .ok [w]
      | none => .ok []
    else .ok []
  let allBlocks :=
    [String.intercalate "\n" preamble]
    ++ dropBlocks
    ++ cloneBlocks
    ++ cloSupportBlocks
    ++ cloBlocks
    ++ fnBlocks
    ++ mainBlock
  .ok (String.intercalate "\n\n" allBlocks ++ "\n")

end Xylem.Pure
