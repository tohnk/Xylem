import Xylem.Core.CoreIr

namespace Xylem.Pure

open Xylem.Core

/-!
Layer 2 textual LLVM IR (`.ll`) emitter for Milestone 2 Monomorphic ANF Core IR.
- Exhaustively matches every `CoreExpr`, `CoreBinOp`, `CoreUnOp`, `Atom`, `Ty`, and `AdtRepr`.
- Emits zero-cost unboxed representations for single-constructor single-field ADTs
  and bare `i32` tags for fieldless enums.
- Emits ABI-exact struct sizes via `getelementptr <Struct>, ptr null, i32 1` + `@xylem_alloc`.
- Emits bit-exact IEEE 754 `0x<16 hex>` constants and ordered finiteness checks (`|x| < +Inf`)
  for finite-only `Float`, plus checked `u8` overflow for `Byte` and Unicode validation for `Char`.
- Emits uniform `{ ptr fn_ptr, ptr env_ptr }` closures for lambdas and first-class functions.
-/

private def hexDigit (n : Nat) : Char :=
  match n % 16 with
  | 0 => '0' | 1 => '1' | 2 => '2' | 3 => '3'
  | 4 => '4' | 5 => '5' | 6 => '6' | 7 => '7'
  | 8 => '8' | 9 => '9' | 10 => 'A' | 11 => 'B'
  | 12 => 'C' | 13 => 'D' | 14 => 'E' | _ => 'F'

/-- Format a Lean `Float` as an exact 16-digit LLVM hex double constant (`0x...`). -/
private def formatLlvmDouble (f : Float) : String :=
  let bits : Nat := f.toBits.toNat
  let rec go (k : Nat) (v : Nat) (acc : List Char) : List Char :=
    match k with
    | 0 => acc
    | k' + 1 => go k' (v / 16) (hexDigit (v % 16) :: acc)
  "0x" ++ String.ofList (go 16 bits [])

private def findMonoAdt (prog : CoreProgram) (monoName : String) : Option MonoAdt :=
  prog.adts.find? (fun a => a.monoName == monoName)

private def findMonoRecord (prog : CoreProgram) (monoName : String) : Option MonoRecord :=
  prog.records.find? (fun r => r.monoName == monoName)

private def llvmTy (prog : CoreProgram) : Ty -> String :=
  let rec go (fuel : Nat) (t : Ty) : String :=
    match fuel with
    | 0 => "ptr"
    | fuel' + 1 =>
      match t with
      | .int => "i64"
      | .byte => "i8"
      | .float => "double"
      | .bool => "i1"
      | .char => "i32"
      | .unit => "i8"
      | .tuple _ => "ptr"
      | .record _ => "ptr"
      | .fn _ _ => "ptr"
      | .adt monoName =>
        match findMonoAdt prog monoName with
        | some madt =>
          match madt.repr with
          | .fieldlessEnum => "i32"
          | .unboxedWrapper inner => go fuel' inner
          | .boxedTagged => "ptr"
        | none => "ptr"
  go 32

private def llvmStructTy (fieldTys : List String) : String :=
  if fieldTys.isEmpty then "{ i8 }"
  else "{ " ++ String.intercalate ", " fieldTys ++ " }"

private def llvmFnName (name : String) : String :=
  s!"@xy_fn_{name}"

private def llvmCloFnName (name : String) : String :=
  s!"@xy_clo_{name}"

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
  | .byteLit n => toString n
  | .floatLit f => formatLlvmDouble f
  | .boolLit true => "true"
  | .boolLit false => "false"
  | .charLit c => toString c.toNat
  | .unitLit => "0"
  | .var name _ => lookupVar name vmap

private def emitAllocStruct (structTy : String) (st : EmitState) : String × EmitState :=
  let (szPtr, st) := freshReg "szp" st
  let (sz, st) := freshReg "sz" st
  let (mem, st) := freshReg "mem" st
  let st := emitLine s!"  {szPtr} = getelementptr {structTy}, ptr null, i32 1" st
  let st := emitLine s!"  {sz} = ptrtoint ptr {szPtr} to i64" st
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

/-- Verify a `double` result is finite (`|val| < +Inf`, ordered so `NaN` and `±Inf` both fail). -/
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

/-- Emit three-way `Ordering` (`i32`: `LT=0, EQ=1, GT=2`) from two comparison predicates `isLt`, `isEq`. -/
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

private def emitBinOp (op : CoreBinOp) (lhs rhs : String) (st : EmitState) :
    String × EmitState :=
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
  | .unitCompare => ("1", st) -- EQ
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

private def trapGlobalFor : TrapReason -> String
  | .intOverflow => "@.str.trap.ovf"
  | .divByZero => "@.str.trap.div0"
  | .nonFiniteFloat => "@.str.trap.nan"
  | .byteOverflow => "@.str.trap.bovf"

private def dummyValFor (llvmT : String) : String :=
  if llvmT == "ptr" then "null"
  else if llvmT == "double" then "0x0000000000000000"
  else if llvmT == "i1" then "false"
  else "0"

private def emitExpr (fuel : Nat) (prog : CoreProgram) (vmap : VarMap) (isTail : Bool)
    (expr : CoreExpr) (st : EmitState) : String × EmitState :=
  match fuel with
  | 0 => ("0", emitLine "  ; internal emit fuel exhausted" st)
  | fuel' + 1 =>
    match expr with
    | .atom a => (renderAtom vmap a, st)
    | .unary op arg resTy =>
      emitUnaryOp prog op (renderAtom vmap arg) resTy st
    | .binary op lhs rhs _ =>
      emitBinOp op (renderAtom vmap lhs) (renderAtom vmap rhs) st
    | .callDirect fnName args retTy =>
      let argStrs := args.map (fun a => s!"{llvmTy prog a.ty} {renderAtom vmap a}")
      let (r, st) := freshReg "call" st
      let tailPrefix := if isTail then "tail " else ""
      let callLine := s!"  {r} = {tailPrefix}call {llvmTy prog retTy} {llvmFnName fnName}({String.intercalate ", " argStrs})"
      (r, emitLine callLine st)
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
      let st3 := emitStoreField cloStructTy cloMem 0 "ptr" (llvmCloFnName cloFnName) st2
      let st4 := emitStoreField cloStructTy cloMem 1 "ptr" envPtr st3
      (cloMem, st4)
    | .callClosure callee args retTy =>
      let cloPtr := renderAtom vmap callee
      let cloStructTy := "{ ptr, ptr }"
      let (fnPtr, st1) := emitLoadField cloStructTy cloPtr 0 "ptr" st
      let (envPtr, st2) := emitLoadField cloStructTy cloPtr 1 "ptr" st1
      let argStrs := ("ptr " ++ envPtr) :: args.map (fun a => s!"{llvmTy prog a.ty} {renderAtom vmap a}")
      let (r, st3) := freshReg "icall" st2
      let callLine := s!"  {r} = call {llvmTy prog retTy} {fnPtr}({String.intercalate ", " argStrs})"
      (r, emitLine callLine st3)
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
        match target.ty with
        | .tuple ts => ts.map (llvmTy prog)
        | _ => [llvmTy prog resTy]
      let structTy := llvmStructTy elemTys
      emitLoadField structTy (renderAtom vmap target) idx (llvmTy prog resTy) st
    | .makeRecord monoName fields _ =>
      let fieldTys := fields.map (fun a => llvmTy prog a.ty)
      let structTy := llvmStructTy fieldTys
      let (mem, st0) := emitAllocStruct structTy st
      let (_, stEnd) :=
        fields.foldl
          (fun (idx, s) a =>
            (idx + 1, emitStoreField structTy mem idx (llvmTy prog a.ty) (renderAtom vmap a) s))
          (0, st0)
      let _ := monoName
      (mem, stEnd)
    | .recordProj target monoName idx resTy =>
      let fieldTys :=
        match findMonoRecord prog monoName with
        | some r => r.fields.map (fun (_, t) => llvmTy prog t)
        | none => [llvmTy prog resTy]
      let structTy := llvmStructTy fieldTys
      emitLoadField structTy (renderAtom vmap target) idx (llvmTy prog resTy) st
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
    | .letVal name _ rhs body =>
      let (rhsReg, st1) := emitExpr fuel' prog vmap false rhs st
      emitExpr fuel' prog ((name, rhsReg) :: vmap) isTail body st1
    | .caseBool scrut onTrue onFalse resTy =>
      let scrutStr := renderAtom vmap scrut
      let (thenLbl, st) := freshLbl "then" st
      let (elseLbl, st) := freshLbl "else" st
      let (mergeLbl, st) := freshLbl "merge" st
      let st := emitLine s!"  br i1 {scrutStr}, label %{thenLbl}, label %{elseLbl}" st
      let st := emitLabel thenLbl st
      let (thenVal, st) := emitExpr fuel' prog vmap false onTrue st
      let thenEnd := st.currentBlock
      let st := emitLine s!"  br label %{mergeLbl}" st
      let st := emitLabel elseLbl st
      let (elseVal, st) := emitExpr fuel' prog vmap false onFalse st
      let elseEnd := st.currentBlock
      let st := emitLine s!"  br label %{mergeLbl}" st
      let st := emitLabel mergeLbl st
      let (phiReg, st) := freshReg "phi" st
      let st := emitLine s!"  {phiReg} = phi {llvmTy prog resTy} [ {thenVal}, %{thenEnd} ], [ {elseVal}, %{elseEnd} ]" st
      (phiReg, st)
    | .caseInt scrut branches defaultBranch resTy =>
      match branches with
      | [] => emitExpr fuel' prog vmap isTail defaultBranch st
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
            let (bVal, st') := emitExpr fuel' prog vmap false brExpr st
            let endBlk := st'.currentBlock
            st := emitLine s!"  br label %{mergeLbl}" st'
            phiEntries := phiEntries ++ [(bVal, endBlk)]
          st := emitLabel defLbl st
          let (defVal, st') := emitExpr fuel' prog vmap false defaultBranch st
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

private def emitFunction (prog : CoreProgram) (fn : CoreFn) : String :=
  let paramDefs := fn.params.map (fun (n, t) => s!"{llvmTy prog t} {llvmParamName n}")
  let initMap : VarMap := fn.params.map (fun (n, _) => (n, llvmParamName n))
  let header := s!"define {llvmTy prog fn.retTy} {llvmFnName fn.name}({String.intercalate ", " paramDefs}) \{"
  let st0 : EmitState := { nextId := 0, currentBlock := "entry", lines := ["entry:", header] }
  let (retVal, st1) := emitExpr 4096 prog initMap true fn.body st0
  let st2 := emitLine s!"  ret {llvmTy prog fn.retTy} {retVal}" st1
  let st3 := emitLine "}" st2
  String.intercalate "\n" st3.lines.reverse

private def emitClosureFunction (prog : CoreProgram) (clo : CoreClosureFn) : String :=
  let paramDefs :=
    "ptr %env_ptr" :: clo.params.map (fun (n, t) => s!"{llvmTy prog t} {llvmParamName n}")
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
  let (retVal, st2) := emitExpr 4096 prog initMap true clo.body st1
  let st3 := emitLine s!"  ret {llvmTy prog clo.retTy} {retVal}" st2
  let st4 := emitLine "}" st3
  String.intercalate "\n" st4.lines.reverse

private def emitMainWrapper (prog : CoreProgram) (mainFn : CoreFn) : String :=
  let bodyLines : List String :=
    match mainFn.retTy with
    | .int =>
      [ "  %res = call i64 @xy_fn_main()"
      , "  call void @xylem_print_i64(i64 %res)"
      , "  ret i32 0"
      ]
    | .byte =>
      [ "  %res = call i8 @xy_fn_main()"
      , "  call void @xylem_print_byte(i8 %res)"
      , "  ret i32 0"
      ]
    | .float =>
      [ "  %res = call double @xy_fn_main()"
      , "  call void @xylem_print_f64(double %res)"
      , "  ret i32 0"
      ]
    | .bool =>
      [ "  %res = call i1 @xy_fn_main()"
      , "  call void @xylem_print_bool(i1 %res)"
      , "  ret i32 0"
      ]
    | .char =>
      [ "  %res = call i32 @xy_fn_main()"
      , "  call void @xylem_print_char(i32 %res)"
      , "  ret i32 0"
      ]
    | .unit =>
      [ "  %res = call i8 @xy_fn_main()"
      , "  call void @xylem_print_unit()"
      , "  ret i32 0"
      ]
    | _ =>
      let rty := llvmTy prog mainFn.retTy
      [ s!"  %_res = call {rty} @xy_fn_main()"
      , "  call void @xylem_print_unit()"
      , "  ret i32 0"
      ]
  String.intercalate "\n"
    ([ "define i32 @main() {"
     , "entry:"
     ] ++ bodyLines ++ [ "}" ])

/-- Emit a complete standalone LLVM IR module (`.ll`) from a Milestone 2 `CoreProgram`. -/
def emitLlvmModule (prog : CoreProgram) (includeMainWrapper : Bool := true) : String :=
  let preamble : List String :=
    [ s!"; Xylem compiled module: {prog.moduleName} (layer: {prog.layer.name})"
    , "@.str.trap.ovf = private unnamed_addr constant [17 x i8] c\"integer overflow\\00\""
    , "@.str.trap.div0 = private unnamed_addr constant [17 x i8] c\"division by zero\\00\""
    , "@.str.trap.nan = private unnamed_addr constant [17 x i8] c\"non-finite float\\00\""
    , "@.str.trap.bovf = private unnamed_addr constant [14 x i8] c\"byte overflow\\00\""
    , ""
    , "declare void @xylem_trap(ptr) noreturn"
    , "declare ptr @xylem_alloc(i64)"
    , "declare void @xylem_print_i64(i64)"
    , "declare void @xylem_print_byte(i8)"
    , "declare void @xylem_print_f64(double)"
    , "declare void @xylem_print_bool(i1)"
    , "declare void @xylem_print_char(i32)"
    , "declare void @xylem_print_unit()"
    , "declare { i64, i1 } @llvm.sadd.with.overflow.i64(i64, i64)"
    , "declare { i64, i1 } @llvm.ssub.with.overflow.i64(i64, i64)"
    , "declare { i64, i1 } @llvm.smul.with.overflow.i64(i64, i64)"
    , "declare { i8, i1 } @llvm.uadd.with.overflow.i8(i8, i8)"
    , "declare { i8, i1 } @llvm.usub.with.overflow.i8(i8, i8)"
    , "declare double @llvm.fabs.f64(double)"
    , "declare double @llvm.sqrt.f64(double)"
    , ""
    ]
  let cloBlocks := prog.closures.map (emitClosureFunction prog)
  let fnBlocks := prog.functions.map (emitFunction prog)
  let mainBlock : List String :=
    if includeMainWrapper then
      match prog.functions.find? (fun f => f.name == "main" && f.params.isEmpty) with
      | some mf => [emitMainWrapper prog mf]
      | none => []
    else []
  String.intercalate "\n\n" (String.intercalate "\n" preamble :: (cloBlocks ++ fnBlocks ++ mainBlock)) ++ "\n"

end Xylem.Pure
