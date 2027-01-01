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
    | .int32 => "Int32"
    | .uint32 => "UInt32"
    | .uint64 => "UInt64"
    | .byte => "Byte"
    | .float => "Float"
    | .float32 => "Float32"
    | .vec2 => "Vec2"
    | .vec3 => "Vec3"
    | .vec4 => "Vec4"
    | .bool => "Bool"
    | .char => "Char"
    | .string => "String"
    | .unit => "Unit"
    | .console => "Console"
    | .file => "File"
    | .array e => "Arr_" ++ mangleLlvmTy e ++ "_E"
    | .slice e => "Slc_" ++ mangleLlvmTy e ++ "_E"
    | .strSlice => "StrSlc"
    | .box e => "Box_" ++ mangleLlvmTy e ++ "_E"
    | .arena e => "Arn_" ++ mangleLlvmTy e ++ "_E"
    | .arenaId e => "ArnId_" ++ mangleLlvmTy e ++ "_E"
    | .slotMap e => "SM_" ++ mangleLlvmTy e ++ "_E"
    | .slotId e => "SMId_" ++ mangleLlvmTy e ++ "_E"
    | .compactSlotMap e => "CSM_" ++ mangleLlvmTy e ++ "_E"
    | .compactSlotId e => "CSMId_" ++ mangleLlvmTy e ++ "_E"
    | .secondaryMap k v => "SecM_" ++ mangleLlvmTy k ++ "_To_" ++ mangleLlvmTy v ++ "_E"
    | .gcArena e => "GcA_" ++ mangleLlvmTy e ++ "_E"
    | .gcId e => "GcId_" ++ mangleLlvmTy e ++ "_E"
    | .scope => "Scope"
    | .sender e => "Snd_" ++ mangleLlvmTy e ++ "_E"
    | .receiver e => "Rcv_" ++ mangleLlvmTy e ++ "_E"
    | .reply e => "Rep_" ++ mangleLlvmTy e ++ "_E"
    | .awaiter e => "Awt_" ++ mangleLlvmTy e ++ "_E"
    | .reqSender q r => "ReqS_" ++ mangleLlvmTy q ++ "_To_" ++ mangleLlvmTy r ++ "_E"
    | .reqReceiver q r => "ReqR_" ++ mangleLlvmTy q ++ "_To_" ++ mangleLlvmTy r ++ "_E"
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

def llvmStructTy (fieldTys : List String) : String :=
  if fieldTys.isEmpty then "{ i8 }"
  else "{ " ++ String.intercalate ", " fieldTys ++ " }"

def alignUp (offset align : Nat) : Nat :=
  if align <= 1 then offset
  else ((offset + align - 1) / align) * align

def structAbiLayout (layouts : List (Nat × Nat)) : Nat × Nat :=
  if layouts.isEmpty then (1, 1)
  else
    let (off, maxAl) := layouts.foldl (fun (cur, ma) (sz, al) =>
      let al' := max 1 al
      (alignUp cur al' + sz, max ma al')) (0, 1)
    (max 1 (alignUp off maxAl), maxAl)

/-- Deterministic LP64 (AArch64 / x86-64) ABI `(size, align)` calculator for inline unboxed LLVM types. -/
def tyAbiLayout (fuel : Nat) (prog : CoreProgram) (t : Ty) : Nat × Nat :=
  match fuel with
  | 0 => (8, 8)
  | fuel' + 1 =>
    match t with
    | .bool | .byte | .unit | .console => (1, 1)
    | .int32 | .uint32 | .float32 | .char => (4, 4)
    | .int | .uint64 | .float | .string | .file | .scope
    | .array _ | .box _ | .arena _ | .arenaId _
    | .slotMap _ | .compactSlotMap _ | .compactSlotId _
    | .secondaryMap _ _ | .gcArena _ | .gcId _
    | .sender _ | .receiver _ | .reply _ | .awaiter _
    | .reqSender _ _ | .reqReceiver _ _ | .fn _ _ => (8, 8)
    | .slotId _ | .slice _ | .strSlice => (16, 8)
    | .vec2 => (8, 8)
    | .vec3 | .vec4 => (16, 16)
    | .borrow inner => tyAbiLayout fuel' prog inner
    | .tuple es => structAbiLayout (es.map (tyAbiLayout fuel' prog))
    | .record mn =>
      match findMonoRecord prog mn with
      | some r => structAbiLayout (r.fields.map (fun (_, ft) => tyAbiLayout fuel' prog ft))
      | none => (8, 8)
    | .adt mn =>
      match findMonoAdt prog mn with
      | some madt =>
        match madt.repr with
        | .fieldlessEnum => (4, 4)
        | .unboxedWrapper inner => tyAbiLayout fuel' prog inner
        | .unboxedTagged =>
          match madt.ctors with
          | [single] => structAbiLayout (single.fields.map (tyAbiLayout fuel' prog))
          | _ =>
            let (maxSz, maxAl) := madt.ctors.foldl (fun (ms, ma) c =>
              if c.fields.isEmpty then (ms, ma)
              else
                let (cs, ca) := structAbiLayout (c.fields.map (tyAbiLayout fuel' prog))
                (max ms cs, max ma ca)) (1, 1)
            let (carSz, carAl) :=
              if maxAl <= 1 then (max 1 maxSz, 1)
              else if maxAl <= 4 then (((maxSz + 3) / 4) * 4, 4)
              else if maxAl <= 8 then (((maxSz + 7) / 8) * 8, 8)
              else (((maxSz + 15) / 16) * 16, 16)
            structAbiLayout [(4, 4), (carSz, carAl)]
      | none => (8, 8)

def adtPayloadCarrier (fuel : Nat) (prog : CoreProgram) (madt : MonoAdt) : String :=
  let (maxSz, maxAl) := madt.ctors.foldl (fun (ms, ma) c =>
    if c.fields.isEmpty then (ms, ma)
    else
      let (cs, ca) := structAbiLayout (c.fields.map (tyAbiLayout fuel prog))
      (max ms cs, max ma ca)) (1, 1)
  if maxAl <= 1 then s!"[{max 1 maxSz} x i8]"
  else if maxAl <= 4 then s!"[{max 1 ((maxSz + 3) / 4)} x i32]"
  else if maxAl <= 8 then s!"[{max 1 ((maxSz + 7) / 8)} x i64]"
  else s!"[{max 1 ((maxSz + 15) / 16)} x <4 x i32>]"

def llvmTyLoop (fuel : Nat) (prog : CoreProgram) (t : Ty) : String :=
  match fuel with
  | 0 => "ptr"
  | fuel' + 1 =>
    match t with
    | .int => "i64"
    | .int32 => "i32"
    | .uint32 => "i32"
    | .uint64 => "i64"
    | .byte => "i8"
    | .float => "double"
    | .float32 => "float"
    | .vec2 => "<2 x float>"
    | .vec3 => "<3 x float>"
    | .vec4 => "<4 x float>"
    | .bool => "i1"
    | .char => "i32"
    | .string => "ptr"
    | .unit => "i8"
    | .console => "i8"
    | .file => "ptr"
    | .array _ => "ptr"
    | .slice _ | .strSlice => "{ ptr, i64 }"
    | .box _ => "ptr"
    | .arena _ => "ptr"
    | .arenaId _ => "i64"
    | .slotMap _ => "ptr"
    | .slotId _ => "{ i64, i32, i32 }"
    | .compactSlotMap _ => "ptr"
    | .compactSlotId _ => "i64"
    | .secondaryMap _ _ => "ptr"
    | .gcArena _ => "ptr"
    | .gcId _ => "i64"
    | .scope => "ptr"
    | .sender _ | .receiver _ | .reply _ | .awaiter _
    | .reqSender _ _ | .reqReceiver _ _ => "ptr"
    | .borrow inner => llvmTyLoop fuel' prog inner
    | .tuple es => llvmStructTy (es.map (llvmTyLoop fuel' prog))
    | .record monoName =>
      match findMonoRecord prog monoName with
      | some mrec => llvmStructTy (mrec.fields.map (fun (_, ft) => llvmTyLoop fuel' prog ft))
      | none => "{ i8 }"
    | .fn _ _ => "ptr"
    | .adt monoName =>
      match findMonoAdt prog monoName with
      | some madt =>
        match madt.repr with
        | .fieldlessEnum => "i32"
        | .unboxedWrapper inner => llvmTyLoop fuel' prog inner
        | .unboxedTagged =>
          match madt.ctors with
          | [single] => llvmStructTy (single.fields.map (llvmTyLoop fuel' prog))
          | _ => s!"\{ i32, {adtPayloadCarrier fuel' prog madt} }"
      | none => "{ i8 }"

def llvmTy (prog : CoreProgram) (t : Ty) : String :=
  llvmTyLoop 32 prog t

/-- Exact LLVM heap-ownership predicate (Stage 5): returns `false` for all-scalar unboxed
    tuples, records, and non-recursive ADTs so they emit ZERO drop/clone/alloc/free code. -/
def tyOwnsHeap (prog : CoreProgram) (t : Ty) : Bool :=
  let rec go (fuel : Nat) (visited : List String) (ty : Ty) : Bool :=
    match fuel with
    | 0 => true -- fail-closed
    | fuel' + 1 =>
      match ty with
      | .int | .int32 | .uint32 | .uint64 | .byte | .float | .float32 | .vec2 | .vec3 | .vec4
      | .bool | .char | .unit | .console | .file
      | .slice _ | .strSlice
      | .arenaId _ | .slotId _ | .compactSlotId _ | .gcId _
      | .scope | .sender _ | .receiver _ | .reply _ | .awaiter _ | .reqSender _ _ | .reqReceiver _ _
      | .borrow _ => false
      | .string | .array _ | .box _ | .arena _ | .slotMap _ | .compactSlotMap _
      | .secondaryMap _ _ | .gcArena _ | .fn _ _ => true
      | .tuple es => es.any (go fuel' visited)
      | .record mn =>
        if visited.contains ("rec:" ++ mn) then true
        else
          match findMonoRecord prog mn with
          | some r => r.fields.any (fun (_, ft) => go fuel' (("rec:" ++ mn) :: visited) ft)
          | none => true
      | .adt mn =>
        if visited.contains ("adt:" ++ mn) then true
        else
          match findMonoAdt prog mn with
          | some madt =>
            match madt.repr with
            | .fieldlessEnum => false
            | .unboxedWrapper inner => go fuel' (("adt:" ++ mn) :: visited) inner
            | .unboxedTagged =>
              madt.ctors.any (fun c => c.fields.any (go fuel' (("adt:" ++ mn) :: visited)))
          | none => true
  go 128 [] t

def llvmFnName (name : String) : String :=
  s!"@xy_fn_{encodeLlvmIdent name}"

def llvmCloFnName (name : String) : String :=
  s!"@xy_clo_{encodeLlvmIdent name}"

def llvmVtabName (name : String) : String :=
  s!"@xy_vtab_{encodeLlvmIdent name}"

def llvmDropName (t : Ty) : String :=
  s!"@xy_drop_{mangleLlvmTy t.unborrow}"

def llvmDropSlotName (t : Ty) : String :=
  s!"@xy_drop_slot_{mangleLlvmTy t.unborrow}"

def llvmCloneName (t : Ty) : String :=
  s!"@xy_clone_{mangleLlvmTy t.unborrow}"

private def llvmParJoinThunkName (retTy : Ty) : String :=
  s!"@xy_par_join_thunk_{mangleLlvmTy retTy.unborrow}"

private def llvmParMapChunkName (inTy outTy : Ty) : String :=
  s!"@xy_par_map_chunk_{mangleLlvmTy inTy.unborrow}_{mangleLlvmTy outTy.unborrow}"

private def llvmTaskSpawnRunnerName (payloadTy fnTy : Ty) : String :=
  s!"@xy_task_spawn_runner_{mangleLlvmTy payloadTy.unborrow}_{mangleLlvmTy fnTy.unborrow}"

private def llvmTrapCatchRunnerName (argTy resTy : Ty) : String :=
  s!"@xy_trap_catch_runner_{mangleLlvmTy argTy.unborrow}_{mangleLlvmTy resTy.unborrow}"

def llvmParamName (name : String) : String :=
  s!"%p_{encodeLlvmIdent name}"

def checkTyRepresentable (fuel : Nat) (unboxFuel : Nat)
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
          let tag := "adt:" ++ monoName
          if unboxVisited.contains tag then
            .error s!"cyclic unboxed ADT `{monoName}` in LLVM codegen"
          else
            checkTyRepresentable fuel' unboxFuel' (tag :: unboxVisited) boxedVisited prog inner
        | .fieldlessEnum => .ok ()
        | .unboxedTagged =>
          let tag := "adt:" ++ monoName
          if unboxVisited.contains tag then
            .error s!"cyclic unboxed ADT `{monoName}` in LLVM codegen (wrap recursion in `Box`)"
          else
            let uv' := tag :: unboxVisited
            madt.ctors.forM fun c =>
              c.fields.forM (checkTyRepresentable fuel' unboxFuel' uv' boxedVisited prog)
      | none => .error s!"unknown monomorphic ADT `{monoName}` in LLVM codegen"
    | .record monoName =>
      match findMonoRecord prog monoName with
      | some mrec =>
        let tag := "rec:" ++ monoName
        if unboxVisited.contains tag then
          .error s!"cyclic unboxed record `{monoName}` in LLVM codegen (wrap recursion in `Box`)"
        else
          let uv' := tag :: unboxVisited
          mrec.fields.forM (fun (_, fty) => checkTyRepresentable fuel' unboxFuel' uv' boxedVisited prog fty)
      | none => .error s!"unknown monomorphic record `{monoName}` in LLVM codegen"
    | .box e =>
      if boxedVisited.contains ("box:" ++ mangleLlvmTy e) then .ok ()
      else checkTyRepresentable fuel' 32 [] (("box:" ++ mangleLlvmTy e) :: boxedVisited) prog e
    | .array e | .slice e | .arena e | .arenaId e | .slotMap e | .slotId e | .compactSlotMap e | .compactSlotId e
    | .gcArena e | .gcId e | .sender e | .receiver e | .reply e | .awaiter e =>
      if boxedVisited.contains ("con:" ++ mangleLlvmTy t) then .ok ()
      else checkTyRepresentable fuel' 32 [] (("con:" ++ mangleLlvmTy t) :: boxedVisited) prog e
    | .reqSender q r | .reqReceiver q r | .secondaryMap q r => do
      let tag := "con2:" ++ mangleLlvmTy t
      if boxedVisited.contains tag then .ok ()
      else
        let bv' := tag :: boxedVisited
        checkTyRepresentable fuel' 32 [] bv' prog q
        checkTyRepresentable fuel' 32 [] bv' prog r
    | .tuple es => es.forM (checkTyRepresentable fuel' unboxFuel' unboxVisited boxedVisited prog)
    | .fn ps r => do
      let tag := "fn:" ++ mangleLlvmTy t
      if boxedVisited.contains tag then .ok ()
      else
        let bv' := tag :: boxedVisited
        ps.forM (checkTyRepresentable fuel' 32 [] bv' prog)
        checkTyRepresentable fuel' 32 [] bv' prog r
    | .int | .int32 | .uint32 | .uint64 | .byte | .float | .float32
    | .vec2 | .vec3 | .vec4 | .bool | .char | .string | .strSlice | .unit | .console | .file | .scope => .ok ()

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
  entryAllocas : List String := []
  loopSelf : Option String := none

private def emitLine (line : String) (st : EmitState) : EmitState :=
  { st with lines := line :: st.lines }

private def emitLabel (lbl : String) (st : EmitState) : EmitState :=
  { st with currentBlock := lbl, lines := s!"{lbl}:" :: st.lines }

def formatFreshReg (pfx : String) (id : Nat) : String :=
  "%" ++ pfx ++ "." ++ toString id

def formatFreshLbl (pfx : String) (id : Nat) : String :=
  pfx ++ "." ++ toString id

private def freshReg (pfx : String) (st : EmitState) : String × EmitState :=
  (formatFreshReg pfx st.nextId, { st with nextId := st.nextId + 1 })

private def emitEntryAlloca (pfx llvmT : String) (st : EmitState) : String × EmitState :=
  let (r, st1) := freshReg pfx st
  (r, { st1 with entryAllocas := s!"  {r} = alloca {llvmT}" :: st1.entryAllocas })

private def finishFunctionLines (header : String) (st : EmitState) : String :=
  String.intercalate "\n" ([header, "entry:"] ++ st.entryAllocas.reverse ++ st.lines.reverse ++ ["}"])

private def freshLbl (pfx : String) (st : EmitState) : String × EmitState :=
  (formatFreshLbl pfx st.nextId, { st with nextId := st.nextId + 1 })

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
  | .int32Lit n => .ok (toString n)
  | .uint32Lit n => .ok (toString n)
  | .uint64Lit n => .ok (toString n)
  | .byteLit n => .ok (toString n)
  | .floatLit f => .ok (formatLlvmDouble f)
  | .float32Lit f => .ok (formatLlvmDouble f.toFloat)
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

/-- Inline load of `XyArray.len` (offset 0, verified by `_Static_assert` in `runtime/xylem_rt.c`). -/
private def emitArrLen (arrStr : String) (st : EmitState) : String × EmitState :=
  let (r, st) := freshReg "alen" st
  (r, emitLine s!"  {r} = load i64, ptr {arrStr}" st)

/-- Inline load of `XyArray.data` (offset 24 / field 3, verified by `_Static_assert` in `runtime/xylem_rt.c`).
    Only dereference the returned pointer when `len > 0` (i.e. `0 <= idx < len`). -/
private def emitArrDataPtrRaw (arrStr : String) (st : EmitState) : String × EmitState :=
  emitLoadField "{ i64, i64, i64, ptr }" arrStr 3 "ptr" st

private def emitTrapBranch (trapStrGlobal : String) (st : EmitState) : EmitState :=
  let st := emitLine s!"  call void @xylem_trap(ptr {trapStrGlobal})" st
  emitLine "  unreachable" st

/-- Inline bounds-checked `XyArray` element pointer (`icmp uge` catches both `idx < 0` and `idx >= len`
    in one instruction since `0 <= len <= INT64_MAX`), enabling LLVM LICM, BCE, and auto-vectorization. -/
private def emitInlineArrSlotPtr (arrStr idxStr elemLlvm : String) (st : EmitState) : String × EmitState :=
  let (lenR, st) := emitArrLen arrStr st
  let (oob, st) := freshReg "aoob" st
  let (trapLbl, st) := freshLbl "arr_trap" st
  let (okLbl, st) := freshLbl "arr_ok" st
  let st := emitLine s!"  {oob} = icmp uge i64 {idxStr}, {lenR}" st
  let st := emitLine s!"  br i1 {oob}, label %{trapLbl}, label %{okLbl}" st
  let st := emitLabel trapLbl st
  let st := emitTrapBranch "@.str.trap.oob" st
  let st := emitLabel okLbl st
  let (dataPtr, st) := emitArrDataPtrRaw arrStr st
  let (slot, st) := freshReg "aslot" st
  (slot, emitLine s!"  {slot} = getelementptr inbounds {elemLlvm}, ptr {dataPtr}, i64 {idxStr}" st)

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

private def emitCheckFiniteF32 (valReg : String) (st : EmitState) : String × EmitState :=
  let (absReg, st) := freshReg "fabsf" st
  let (finReg, st) := freshReg "finf" st
  let (trapLbl, st) := freshLbl "trap_nan" st
  let (okLbl, st) := freshLbl "ok_fin" st
  let st := emitLine s!"  {absReg} = call float @llvm.fabs.f32(float {valReg})" st
  let st := emitLine s!"  {finReg} = fcmp olt float {absReg}, 0x7FF0000000000000" st
  let st := emitLine s!"  br i1 {finReg}, label %{okLbl}, label %{trapLbl}" st
  let st := emitLabel trapLbl st
  let st := emitTrapBranch "@.str.trap.nan" st
  let st := emitLabel okLbl st
  (valReg, st)

private def vecLlvmTy (dim : Nat) : String :=
  s!"<{dim} x float>"

private def emitCheckFiniteVec (dim : Nat) (vecReg : String) (st : EmitState) : String × EmitState :=
  let vty := vecLlvmTy dim
  let checkLane (k : Nat) (s : EmitState) : String × EmitState :=
    let (el, s) := freshReg "vfel" s
    let (ab, s) := freshReg "vfab" s
    let (ok, s) := freshReg "vfok" s
    let s := emitLine s!"  {el} = extractelement {vty} {vecReg}, i32 {k}" s
    let s := emitLine s!"  {ab} = call float @llvm.fabs.f32(float {el})" s
    let s := emitLine s!"  {ok} = fcmp olt float {ab}, 0x7FF0000000000000" s
    (ok, s)
  let (allOk, st) :=
    (List.range dim).foldl
      (fun (acc : Option String × EmitState) k =>
        let (prev?, s) := acc
        let (okK, s) := checkLane k s
        match prev? with
        | none => (some okK, s)
        | some p =>
          let (comb, s) := freshReg "vfall" s
          (some comb, emitLine s!"  {comb} = and i1 {p}, {okK}" s))
      (none, st)
  let condReg := allOk.getD "true"
  let (trapLbl, st) := freshLbl "trap_vnan" st
  let (okLbl, st) := freshLbl "ok_vfin" st
  let st := emitLine s!"  br i1 {condReg}, label %{okLbl}, label %{trapLbl}" st
  let st := emitLabel trapLbl st
  let st := emitTrapBranch "@.str.trap.nan" st
  let st := emitLabel okLbl st
  (vecReg, st)

private def intWidthLlvm : IntWidth -> String
  | .i64 => "i64"
  | .i32 => "i32"
  | .u32 => "i32"
  | .u64 => "i64"
  | .u8 => "i8"

private def intWidthTrapStr : IntWidth -> String
  | .u8 => "@.str.trap.bovf"
  | _ => "@.str.trap.ovf"

private def intWidthSigned : IntWidth -> Bool
  | .i64 | .i32 => true
  | .u32 | .u64 | .u8 => false

private def floatMathUnCName (isF32 : Bool) (op : FloatMathUnOp) : String :=
  let pfx := if isF32 then "@xylem_f32_" else "@xylem_f64_"
  match op with
  | .sin => pfx ++ "sin"
  | .cos => pfx ++ "cos"
  | .tan => pfx ++ "tan"
  | .asin => pfx ++ "asin"
  | .acos => pfx ++ "acos"
  | .floor => pfx ++ "floor"
  | .ceil => pfx ++ "ceil"
  | .round => pfx ++ "round"
  | .exp => pfx ++ "exp"
  | .log => pfx ++ "log"

private def emitDivModGuardI32 (lhs rhs : String) (st : EmitState) : EmitState :=
  let (is0, st) := freshReg "is0" st
  let (trap0Lbl, st) := freshLbl "trap_div0" st
  let (chkOvfLbl, st) := freshLbl "chk_divovf" st
  let (isMin, st) := freshReg "ismin" st
  let (isM1, st) := freshReg "ism1" st
  let (isOvf, st) := freshReg "isovf" st
  let (trapOvfLbl, st) := freshLbl "trap_ovf" st
  let (doDivLbl, st) := freshLbl "do_div" st
  let st := emitLine s!"  {is0} = icmp eq i32 {rhs}, 0" st
  let st := emitLine s!"  br i1 {is0}, label %{trap0Lbl}, label %{chkOvfLbl}" st
  let st := emitLabel trap0Lbl st
  let st := emitTrapBranch "@.str.trap.div0" st
  let st := emitLabel chkOvfLbl st
  let st := emitLine s!"  {isMin} = icmp eq i32 {lhs}, -2147483648" st
  let st := emitLine s!"  {isM1} = icmp eq i32 {rhs}, -1" st
  let st := emitLine s!"  {isOvf} = and i1 {isMin}, {isM1}" st
  let st := emitLine s!"  br i1 {isOvf}, label %{trapOvfLbl}, label %{doDivLbl}" st
  let st := emitLabel trapOvfLbl st
  let st := emitTrapBranch "@.str.trap.ovf" st
  emitLabel doDivLbl st

private def emitEuclidDivModI32 (wantMod : Bool) (lhs rhs : String) (st : EmitState) :
    String × EmitState :=
  let st := emitDivModGuardI32 lhs rhs st
  let (q0, st) := freshReg "q0" st
  let (r0, st) := freshReg "r0" st
  let (rNeg, st) := freshReg "rneg" st
  let (bPos, st) := freshReg "bpos" st
  let st := emitLine s!"  {q0} = sdiv i32 {lhs}, {rhs}" st
  let st := emitLine s!"  {r0} = srem i32 {lhs}, {rhs}" st
  let st := emitLine s!"  {rNeg} = icmp slt i32 {r0}, 0" st
  let st := emitLine s!"  {bPos} = icmp sgt i32 {rhs}, 0" st
  if !wantMod then
    let (qDec, st) := freshReg "qdec" st
    let (qInc, st) := freshReg "qinc" st
    let (qAdj, st) := freshReg "qadj" st
    let (qRes, st) := freshReg "qres" st
    let st := emitLine s!"  {qDec} = sub i32 {q0}, 1" st
    let st := emitLine s!"  {qInc} = add i32 {q0}, 1" st
    let st := emitLine s!"  {qAdj} = select i1 {bPos}, i32 {qDec}, i32 {qInc}" st
    let st := emitLine s!"  {qRes} = select i1 {rNeg}, i32 {qAdj}, i32 {q0}" st
    (qRes, st)
  else
    let (rAdd, st) := freshReg "radd" st
    let (rSub, st) := freshReg "rsub" st
    let (rAdj, st) := freshReg "radj" st
    let (rRes, st) := freshReg "rres" st
    let st := emitLine s!"  {rAdd} = add i32 {r0}, {rhs}" st
    let st := emitLine s!"  {rSub} = sub i32 {r0}, {rhs}" st
    let st := emitLine s!"  {rAdj} = select i1 {bPos}, i32 {rAdd}, i32 {rSub}" st
    let st := emitLine s!"  {rRes} = select i1 {rNeg}, i32 {rAdj}, i32 {r0}" st
    (rRes, st)

private def emitUnsignedDivMod (wantMod : Bool) (tyStr lhs rhs : String) (st : EmitState) :
    String × EmitState :=
  let (is0, st) := freshReg "uis0" st
  let (trapLbl, st) := freshLbl "trap_udiv0" st
  let (okLbl, st) := freshLbl "do_udiv" st
  let st := emitLine s!"  {is0} = icmp eq {tyStr} {rhs}, 0" st
  let st := emitLine s!"  br i1 {is0}, label %{trapLbl}, label %{okLbl}" st
  let st := emitLabel trapLbl st
  let st := emitTrapBranch "@.str.trap.div0" st
  let st := emitLabel okLbl st
  let (r, st) := freshReg (if wantMod then "urem" else "udiv") st
  let instr := if wantMod then "urem" else "udiv"
  (r, emitLine s!"  {r} = {instr} {tyStr} {lhs}, {rhs}" st)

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

private def emitInsertFields (structTy : String) (fieldStrs : List (String × String))
    (st : EmitState) : String × EmitState :=
  if fieldStrs.isEmpty then
    ("zeroinitializer", st)
  else
    let (_, curVal, stEnd) :=
      fieldStrs.foldl
        (fun (idx, acc, s) (fty, fval) =>
          let (nv, s1) := freshReg "agg" s
          (idx + 1, nv, emitLine s!"  {nv} = insertvalue {structTy} {acc}, {fty} {fval}, {idx}" s1))
        (0, "undef", st)
    (curVal, stEnd)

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
    | .unboxedTagged =>
      match madt.ctors with
      | [_] =>
        let structTy := llvmStructTy (fieldStrs.map Prod.fst)
        .ok (emitInsertFields structTy fieldStrs st)
      | _ =>
        let adtTy := llvmTy prog (.adt monoName)
        let (slot, st0) := emitEntryAlloca "ctmp" adtTy st
        let st1 := emitLine s!"  store {adtTy} zeroinitializer, ptr {slot}" st0
        let st2 := emitLine s!"  store i32 {tag}, ptr {slot}" st1
        let st3 :=
          if fieldStrs.isEmpty then st2
          else
            let (payPtr, sA) := freshReg "cpay" st2
            let sB := emitLine s!"  {payPtr} = getelementptr inbounds {adtTy}, ptr {slot}, i32 0, i32 1" sA
            let payStructTy := llvmStructTy (fieldStrs.map Prod.fst)
            (fieldStrs.foldl
              (fun (idx, s) (fty, fval) => (idx + 1, emitStoreField payStructTy payPtr idx fty fval s))
              (0, sB)).2
        let (resVal, st4) := freshReg "cval" st3
        .ok (resVal, emitLine s!"  {resVal} = load {adtTy}, ptr {slot}" st4)
  | none => .error s!"unknown monomorphic ADT `{monoName}` in constructor emission"

private def emitMakePair (ty0 val0 ty1 val1 : String) (st : EmitState) : String × EmitState :=
  let structTy := llvmStructTy [ty0, ty1]
  let (r0, st1) := freshReg "pair0" st
  let (r1, st2) := freshReg "pair1" st1
  let st3 := emitLine s!"  {r0} = insertvalue {structTy} undef, {ty0} {val0}, 0" st2
  let st4 := emitLine s!"  {r1} = insertvalue {structTy} {r0}, {ty1} {val1}, 1" st3
  (r1, st4)

private def emitMakeTriple (ty0 val0 ty1 val1 ty2 val2 : String) (st : EmitState) : String × EmitState :=
  let structTy := llvmStructTy [ty0, ty1, ty2]
  let (r0, st1) := freshReg "trip0" st
  let (r1, st2) := freshReg "trip1" st1
  let (r2, st3) := freshReg "trip2" st2
  let st4 := emitLine s!"  {r0} = insertvalue {structTy} undef, {ty0} {val0}, 0" st3
  let st5 := emitLine s!"  {r1} = insertvalue {structTy} {r0}, {ty1} {val1}, 1" st4
  let st6 := emitLine s!"  {r2} = insertvalue {structTy} {r1}, {ty2} {val2}, 2" st5
  (r2, st6)

/-- Build a 3-constructor status ADT (`TryRecv a` or `RecvTimeout a`) from an `i32` status tag:
    `0` -> tag 0 (`TryOk`/`RecvOk`) loading payload from `outSlot`, `1` -> tag 1, `2` -> tag 2. -/
private def emitStatus3FromSlot (prog : CoreProgram) (adtName statusReg outSlot elemLlvm : String)
    (st : EmitState) : Except String (String × EmitState) := do
  let adtLlvm <- llvmTyChecked prog (.adt adtName)
  let (okLbl, st) := freshLbl "s3_ok" st
  let (midLbl, st) := freshLbl "s3_mid" st
  let (clsLbl, st) := freshLbl "s3_cls" st
  let (mergeLbl, st) := freshLbl "s3_merge" st
  let st := emitLine s!"  switch i32 {statusReg}, label %{clsLbl} [ i32 0, label %{okLbl}  i32 1, label %{midLbl} ]" st
  let st := emitLabel okLbl st
  let (valR, st) := freshReg "s3v" st
  let st := emitLine s!"  {valR} = load {elemLlvm}, ptr {outSlot}" st
  let (v0, st) <- emitMakeCtor prog adtName 0 [(elemLlvm, valR)] st
  let okEnd := st.currentBlock
  let st := emitLine s!"  br label %{mergeLbl}" st
  let st := emitLabel midLbl st
  let (v1, st) <- emitMakeCtor prog adtName 1 [] st
  let midEnd := st.currentBlock
  let st := emitLine s!"  br label %{mergeLbl}" st
  let st := emitLabel clsLbl st
  let (v2, st) <- emitMakeCtor prog adtName 2 [] st
  let clsEnd := st.currentBlock
  let st := emitLine s!"  br label %{mergeLbl}" st
  let st := emitLabel mergeLbl st
  let (phiR, st) := freshReg "s3phi" st
  let st := emitLine s!"  {phiR} = phi {adtLlvm} [ {v0}, %{okEnd} ], [ {v1}, %{midEnd} ], [ {v2}, %{clsEnd} ]" st
  .ok (phiR, st)

private def emitMakeSlotId (uid gen idx : String) (st : EmitState) : String × EmitState :=
  let (r0, st) := freshReg "sid0" st
  let (r1, st) := freshReg "sid1" st
  let (r2, st) := freshReg "sid2" st
  let st := emitLine s!"  {r0} = insertvalue \{ i64, i32, i32 } undef, i64 {uid}, 0" st
  let st := emitLine s!"  {r1} = insertvalue \{ i64, i32, i32 } {r0}, i32 {gen}, 1" st
  let st := emitLine s!"  {r2} = insertvalue \{ i64, i32, i32 } {r1}, i32 {idx}, 2" st
  (r2, st)

private def emitEqSlotId (neg : Bool) (lhs rhs : String) (st : EmitState) : String × EmitState :=
  let (lu, st) := freshReg "lu" st
  let (lg, st) := freshReg "lg" st
  let (li, st) := freshReg "li" st
  let (ru, st) := freshReg "ru" st
  let (rg, st) := freshReg "rg" st
  let (ri, st) := freshReg "ri" st
  let (eu, st) := freshReg "eu" st
  let (eg, st) := freshReg "eg" st
  let (ei, st) := freshReg "ei" st
  let (e1, st) := freshReg "e1" st
  let (eqR, st) := freshReg "sideq" st
  let st := emitLine s!"  {lu} = extractvalue \{ i64, i32, i32 } {lhs}, 0" st
  let st := emitLine s!"  {lg} = extractvalue \{ i64, i32, i32 } {lhs}, 1" st
  let st := emitLine s!"  {li} = extractvalue \{ i64, i32, i32 } {lhs}, 2" st
  let st := emitLine s!"  {ru} = extractvalue \{ i64, i32, i32 } {rhs}, 0" st
  let st := emitLine s!"  {rg} = extractvalue \{ i64, i32, i32 } {rhs}, 1" st
  let st := emitLine s!"  {ri} = extractvalue \{ i64, i32, i32 } {rhs}, 2" st
  let st := emitLine s!"  {eu} = icmp eq i64 {lu}, {ru}" st
  let st := emitLine s!"  {eg} = icmp eq i32 {lg}, {rg}" st
  let st := emitLine s!"  {ei} = icmp eq i32 {li}, {ri}" st
  let st := emitLine s!"  {e1} = and i1 {eu}, {eg}" st
  let st := emitLine s!"  {eqR} = and i1 {e1}, {ei}" st
  if neg then
    let (neqR, st) := freshReg "sidne" st
    (neqR, emitLine s!"  {neqR} = xor i1 {eqR}, true" st)
  else (eqR, st)

/-- Emit `Maybe a` from a boolean `okReg` and an out-slot `slotPtr` holding `elemLlvm` when true. -/
private def emitMaybeFromBoolSlot (prog : CoreProgram) (mbName okReg slotPtr elemLlvm : String)
    (st : EmitState) : Except String (String × EmitState) := do
  let mbLlvm <- llvmTyChecked prog (.adt mbName)
  let (justLbl, st) := freshLbl "mb_just" st
  let (nothLbl, st) := freshLbl "mb_noth" st
  let (mergeLbl, st) := freshLbl "mb_merge" st
  let st := emitLine s!"  br i1 {okReg}, label %{justLbl}, label %{nothLbl}" st
  let st := emitLabel justLbl st
  let (v, st) := freshReg "mbv" st
  let st := emitLine s!"  {v} = load {elemLlvm}, ptr {slotPtr}" st
  let (jVal, st) <- emitMakeCtor prog mbName 1 [(elemLlvm, v)] st
  let justEnd := st.currentBlock
  let st := emitLine s!"  br label %{mergeLbl}" st
  let st := emitLabel nothLbl st
  let (nVal, st) <- emitMakeCtor prog mbName 0 [] st
  let nothEnd := st.currentBlock
  let st := emitLine s!"  br label %{mergeLbl}" st
  let st := emitLabel mergeLbl st
  let (phiR, st) := freshReg "mbphi" st
  let st := emitLine s!"  {phiR} = phi {mbLlvm} [ {jVal}, %{justEnd} ], [ {nVal}, %{nothEnd} ]" st
  .ok (phiR, st)

/-- Emit `Maybe (&a)` from a nullable slot pointer (`null` => `Nothing`, non-null => `Just (*slotPtr)`). -/
private def emitMaybeFromNullableSlot (prog : CoreProgram) (mbName slotPtr elemLlvm : String)
    (st : EmitState) : Except String (String × EmitState) := do
  let (isOk, st) := freshReg "mbok" st
  let st := emitLine s!"  {isOk} = icmp ne ptr {slotPtr}, null" st
  emitMaybeFromBoolSlot prog mbName isOk slotPtr elemLlvm st

/-- Emit `Arena.next` / `SlotMap.next` / `CompactSlotMap.next`: `rtFn` receives the previous ID by pointer (null for
    `Nothing`) and writes the ID it finds to an out-slot. -/
private def emitContainerNext (prog : CoreProgram) (vmap : VarMap) (rtFn idLlvm : String)
    (smAtom prevAtom : Atom) (retTy : Ty) (st : EmitState) : Except String (String × EmitState) := do
  let mbName <-
    match retTy, prevAtom.ty.unborrow with
    | .adt n, .adt p => if n == p then .ok n else .error s!"`{rtFn}` takes and returns the same `Maybe` type"
    | _, _ => .error s!"unexpected types for `{rtFn}`"
  match findMonoAdt prog mbName with
  | some { repr := .unboxedTagged, ctors := [_, _], .. } =>
    let mbLlvm <- llvmTyChecked prog (.adt mbName)
    let smStr <- renderAtom vmap smAtom
    let prevStr <- renderAtom vmap prevAtom
    let (prevSlot, st) := emitEntryAlloca "nxprev" mbLlvm st
    let (outSlot, st) := emitEntryAlloca "nxout" idLlvm st
    let (tag, st) := freshReg "nxtag" st
    let (hasPrev, st) := freshReg "nxhas" st
    let (payPtr, st) := freshReg "nxpay" st
    let (idPtr, st) := freshReg "nxid" st
    let (okReg, st) := freshReg "nxok" st
    let st := emitLine s!"  store {mbLlvm} {prevStr}, ptr {prevSlot}" st
    let st := emitLine s!"  {tag} = extractvalue {mbLlvm} {prevStr}, 0" st
    let st := emitLine s!"  {hasPrev} = icmp eq i32 {tag}, 1" st
    let st := emitLine s!"  {payPtr} = getelementptr inbounds {mbLlvm}, ptr {prevSlot}, i32 0, i32 1" st
    let st := emitLine s!"  {idPtr} = select i1 {hasPrev}, ptr {payPtr}, ptr null" st
    let st := emitLine s!"  {okReg} = call zeroext i1 @{rtFn}(ptr {smStr}, ptr {idPtr}, ptr {outSlot})" st
    emitMaybeFromBoolSlot prog mbName okReg outSlot idLlvm st
  | _ => .error s!"unexpected `Maybe` layout for `{rtFn}`"

/-- Construct an unboxed `%adt.IoError` value from an internal runtime error code `i64`. -/
private def emitIoErrorFromCode (prog : CoreProgram) (errCodeReg : String) (st : EmitState) :
    Except String (String × String × EmitState) := do
  let ioAdtTy <- llvmTyChecked prog (.adt "IoError")
  let (paySlot, st) := emitEntryAlloca "ioepay" "i64" st
  let (tag64, st) := freshReg "ioetag64" st
  let st := emitLine s!"  {tag64} = call i64 @xylem_io_error_classify(i64 {errCodeReg}, ptr {paySlot})" st
  let (tag32, st) := freshReg "ioetag" st
  let st := emitLine s!"  {tag32} = trunc i64 {tag64} to i32" st
  let (payVal, st) := freshReg "ioepval" st
  let st := emitLine s!"  {payVal} = load i64, ptr {paySlot}" st
  let (slot, st) := emitEntryAlloca "ioetmp" ioAdtTy st
  let st := emitLine s!"  store {ioAdtTy} zeroinitializer, ptr {slot}" st
  let st := emitLine s!"  store i32 {tag32}, ptr {slot}" st
  let (payPtr, st) := freshReg "ioepptr" st
  let st := emitLine s!"  {payPtr} = getelementptr inbounds {ioAdtTy}, ptr {slot}, i32 0, i32 1" st
  let st := emitLine s!"  store i64 {payVal}, ptr {payPtr}" st
  let (resVal, st) := freshReg "ioeval" st
  let st := emitLine s!"  {resVal} = load {ioAdtTy}, ptr {slot}" st
  .ok (ioAdtTy, resVal, st)

/-- Emit `Result (Int | IoError) <okTy>` construction from a C call returning `ptr` + out-param `errCode`. -/
private def emitResultPtrFromOutErr (prog : CoreProgram) (resMonoName : String)
    (okPtrReg errCodeReg : String) (errIsNegOneForOk : Bool) (useIoError : Bool := false) (st : EmitState) :
    Except String (String × EmitState) := do
  let resLlvm <- llvmTyChecked prog (.adt resMonoName)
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
  let (okVal, st) <- emitMakeCtor prog resMonoName 1 [("ptr", okPtrReg)] st
  let okEnd := st.currentBlock
  let st := emitLine s!"  br label %{mergeLbl}" st
  let st := emitLabel errLbl st
  let (errVal, st) <-
    if useIoError then do
      let (ioTy, ioVal, st) <- emitIoErrorFromCode prog errCodeReg st
      emitMakeCtor prog resMonoName 0 [(ioTy, ioVal)] st
    else
      emitMakeCtor prog resMonoName 0 [("i64", errCodeReg)] st
  let errEnd := st.currentBlock
  let st := emitLine s!"  br label %{mergeLbl}" st
  let st := emitLabel mergeLbl st
  let (phiR, st) := freshReg "resphi" st
  let st := emitLine s!"  {phiR} = phi {resLlvm} [ {okVal}, %{okEnd} ], [ {errVal}, %{errEnd} ]" st
  .ok (phiR, st)

/-- Emit `Result (Int | IoError) <okTy>` where `okPtrReg != null` signals `Ok` and `okPtrReg == null` signals `Err`. -/
private def emitResultPtrNonNull (prog : CoreProgram) (resMonoName : String)
    (okPtrReg errCodeReg : String) (useIoError : Bool := false) (st : EmitState) :
    Except String (String × EmitState) := do
  let resLlvm <- llvmTyChecked prog (.adt resMonoName)
  let (isOk, st) := freshReg "rok" st
  let (okLbl, st) := freshLbl "res_ok" st
  let (errLbl, st) := freshLbl "res_err" st
  let (mergeLbl, st) := freshLbl "res_merge" st
  let st := emitLine s!"  {isOk} = icmp ne ptr {okPtrReg}, null" st
  let st := emitLine s!"  br i1 {isOk}, label %{okLbl}, label %{errLbl}" st
  let st := emitLabel okLbl st
  let (okVal, st) <- emitMakeCtor prog resMonoName 1 [("ptr", okPtrReg)] st
  let okEnd := st.currentBlock
  let st := emitLine s!"  br label %{mergeLbl}" st
  let st := emitLabel errLbl st
  let (errVal, st) <-
    if useIoError then do
      let (ioTy, ioVal, st) <- emitIoErrorFromCode prog errCodeReg st
      emitMakeCtor prog resMonoName 0 [(ioTy, ioVal)] st
    else
      emitMakeCtor prog resMonoName 0 [("i64", errCodeReg)] st
  let errEnd := st.currentBlock
  let st := emitLine s!"  br label %{mergeLbl}" st
  let st := emitLabel mergeLbl st
  let (phiR, st) := freshReg "resphi" st
  let st := emitLine s!"  {phiR} = phi {resLlvm} [ {okVal}, %{okEnd} ], [ {errVal}, %{errEnd} ]" st
  .ok (phiR, st)

/-- Emit `Result (Int | IoError) Unit` from an `i64` error code (`0` = `Ok ()`, non-zero = `Err ...`). -/
private def emitResultUnitFromErr (prog : CoreProgram) (resMonoName errCodeReg : String)
    (useIoError : Bool := false) (st : EmitState) : Except String (String × EmitState) := do
  let resLlvm <- llvmTyChecked prog (.adt resMonoName)
  let (isOk, st) := freshReg "ruok" st
  let (okLbl, st) := freshLbl "ru_ok" st
  let (errLbl, st) := freshLbl "ru_err" st
  let (mergeLbl, st) := freshLbl "ru_merge" st
  let st := emitLine s!"  {isOk} = icmp eq i64 {errCodeReg}, 0" st
  let st := emitLine s!"  br i1 {isOk}, label %{okLbl}, label %{errLbl}" st
  let st := emitLabel okLbl st
  let (okVal, st) <- emitMakeCtor prog resMonoName 1 [("i8", "0")] st
  let okEnd := st.currentBlock
  let st := emitLine s!"  br label %{mergeLbl}" st
  let st := emitLabel errLbl st
  let (errVal, st) <-
    if useIoError then do
      let (ioTy, ioVal, st) <- emitIoErrorFromCode prog errCodeReg st
      emitMakeCtor prog resMonoName 0 [(ioTy, ioVal)] st
    else
      emitMakeCtor prog resMonoName 0 [("i64", errCodeReg)] st
  let errEnd := st.currentBlock
  let st := emitLine s!"  br label %{mergeLbl}" st
  let st := emitLabel mergeLbl st
  let (phiR, st) := freshReg "ruphi" st
  let st := emitLine s!"  {phiR} = phi {resLlvm} [ {okVal}, %{okEnd} ], [ {errVal}, %{errEnd} ]" st
  .ok (phiR, st)

private def emitHashMix (hReg xReg : String) (st : EmitState) : String × EmitState :=
  let (xr, st) := freshReg "hmx" st
  let (mr, st) := freshReg "hmm" st
  let (sr, st) := freshReg "hms" st
  let (rr, st) := freshReg "hmr" st
  let st := emitLine s!"  {xr} = xor i64 {hReg}, {xReg}" st
  let st := emitLine s!"  {mr} = mul i64 {xr}, -7046029254386353131" st
  let st := emitLine s!"  {sr} = lshr i64 {mr}, 30" st
  let st := emitLine s!"  {rr} = xor i64 {mr}, {sr}" st
  (rr, st)

private def emitCanonF32Bits64 (fReg : String) (st : EmitState) : String × EmitState :=
  let (isZ, st) := freshReg "hfz" st
  let (cF, st) := freshReg "hfc" st
  let (b32, st) := freshReg "hfb" st
  let (b64, st) := freshReg "hfe" st
  let st := emitLine s!"  {isZ} = fcmp oeq float {fReg}, 0.0" st
  let st := emitLine s!"  {cF} = select i1 {isZ}, float 0.0, float {fReg}" st
  let st := emitLine s!"  {b32} = bitcast float {cF} to i32" st
  let st := emitLine s!"  {b64} = zext i32 {b32} to i64" st
  (b64, st)

private def emitUnaryOp (prog : CoreProgram) (op : CoreUnOp) (aStr : String) (argTy resTy : Ty)
    (st : EmitState) : Except String (String × EmitState) :=
  match op with
  | .neg => .ok (emitOverflowBin "llvm.ssub.with.overflow.i64" "i64" "@.str.trap.ovf" "0" aStr st)
  | .not =>
    let (r, st) := freshReg "not" st
    .ok (r, emitLine s!"  {r} = xor i1 {aStr}, true" st)
  | .assertCond =>
    let (okLbl, st) := freshLbl "assert_ok" st
    let (trapLbl, st) := freshLbl "assert_fail" st
    let st := emitLine s!"  br i1 {aStr}, label %{okLbl}, label %{trapLbl}" st
    let st := emitLabel trapLbl st
    let st := emitTrapBranch "@.str.trap.assert" st
    let st := emitLabel okLbl st
    .ok ("0", st)
  | .intConst w isMax =>
    let valStr :=
      match w, isMax with
      | .i64, false => "-9223372036854775808"
      | .i64, true => "9223372036854775807"
      | .i32, false => "-2147483648"
      | .i32, true => "2147483647"
      | .u32, false => "0"
      | .u32, true => "4294967295"
      | .u64, false => "0"
      | .u64, true => "18446744073709551615"
      | .u8, false => "0"
      | .u8, true => "255"
    .ok (valStr, st)
  | .intBitNot w =>
    let tyStr := intWidthLlvm w
    let (r, st) := freshReg "bnot" st
    .ok (r, emitLine s!"  {r} = xor {tyStr} {aStr}, -1" st)
  | .intCountOnes w =>
    let tyStr := intWidthLlvm w
    let (raw, st) := freshReg "popcnt" st
    let st := emitLine s!"  {raw} = call {tyStr} @llvm.ctpop.{tyStr}({tyStr} {aStr})" st
    if tyStr == "i64" then .ok (raw, st)
    else
      let (ext, st) := freshReg "popext" st
      .ok (ext, emitLine s!"  {ext} = zext {tyStr} {raw} to i64" st)
  | .intLeadingZeros w =>
    let tyStr := intWidthLlvm w
    let (raw, st) := freshReg "ctlz" st
    let st := emitLine s!"  {raw} = call {tyStr} @llvm.ctlz.{tyStr}({tyStr} {aStr}, i1 false)" st
    if tyStr == "i64" then .ok (raw, st)
    else
      let (ext, st) := freshReg "lzext" st
      .ok (ext, emitLine s!"  {ext} = zext {tyStr} {raw} to i64" st)
  | .intTrailingZeros w =>
    let tyStr := intWidthLlvm w
    let (raw, st) := freshReg "cttz" st
    let st := emitLine s!"  {raw} = call {tyStr} @llvm.cttz.{tyStr}({tyStr} {aStr}, i1 false)" st
    if tyStr == "i64" then .ok (raw, st)
    else
      let (ext, st) := freshReg "tzext" st
      .ok (ext, emitLine s!"  {ext} = zext {tyStr} {raw} to i64" st)
  | .int32Neg =>
    .ok (emitOverflowBin "llvm.ssub.with.overflow.i32" "i32" "@.str.trap.ovf" "0" aStr st)
  | .int32FromInt => do
    let mbName <- match resTy with | .adt n => .ok n | _ => .error "unexpected return type for Int32.fromInt"
    let mbLlvm <- llvmTyChecked prog (.adt mbName)
    let (geMin, st) := freshReg "i32ge" st
    let (leMax, st) := freshReg "i32le" st
    let (okCond, st) := freshReg "i32ok" st
    let (justLbl, st) := freshLbl "i32_just" st
    let (nothLbl, st) := freshLbl "i32_noth" st
    let (mergeLbl, st) := freshLbl "i32_merge" st
    let st := emitLine s!"  {geMin} = icmp sge i64 {aStr}, -2147483648" st
    let st := emitLine s!"  {leMax} = icmp sle i64 {aStr}, 2147483647" st
    let st := emitLine s!"  {okCond} = and i1 {geMin}, {leMax}" st
    let st := emitLine s!"  br i1 {okCond}, label %{justLbl}, label %{nothLbl}" st
    let st := emitLabel justLbl st
    let (v32, st) := freshReg "i32tr" st
    let st := emitLine s!"  {v32} = trunc i64 {aStr} to i32" st
    let (jPtr, st) <- emitMakeCtor prog mbName 1 [("i32", v32)] st
    let justEnd := st.currentBlock
    let st := emitLine s!"  br label %{mergeLbl}" st
    let st := emitLabel nothLbl st
    let (nPtr, st) <- emitMakeCtor prog mbName 0 [] st
    let nothEnd := st.currentBlock
    let st := emitLine s!"  br label %{mergeLbl}" st
    let st := emitLabel mergeLbl st
    let (phiR, st) := freshReg "mi32" st
    let st := emitLine s!"  {phiR} = phi {mbLlvm} [ {jPtr}, %{justEnd} ], [ {nPtr}, %{nothEnd} ]" st
    .ok (phiR, st)
  | .int32ToInt =>
    let (r, st) := freshReg "i32sext" st
    .ok (r, emitLine s!"  {r} = sext i32 {aStr} to i64" st)
  | .int32WrapFromInt | .uint32WrapFromInt =>
    let (r, st) := freshReg "w32tr" st
    .ok (r, emitLine s!"  {r} = trunc i64 {aStr} to i32" st)
  | .int32FromUInt32 | .uint32FromInt32 =>
    .ok (aStr, st)
  | .uint32FromInt => do
    let mbName <- match resTy with | .adt n => .ok n | _ => .error "unexpected return type for UInt32.fromInt"
    let mbLlvm <- llvmTyChecked prog (.adt mbName)
    let (ge0, st) := freshReg "u32ge" st
    let (leMax, st) := freshReg "u32le" st
    let (okCond, st) := freshReg "u32ok" st
    let (justLbl, st) := freshLbl "u32_just" st
    let (nothLbl, st) := freshLbl "u32_noth" st
    let (mergeLbl, st) := freshLbl "u32_merge" st
    let st := emitLine s!"  {ge0} = icmp sge i64 {aStr}, 0" st
    let st := emitLine s!"  {leMax} = icmp sle i64 {aStr}, 4294967295" st
    let st := emitLine s!"  {okCond} = and i1 {ge0}, {leMax}" st
    let st := emitLine s!"  br i1 {okCond}, label %{justLbl}, label %{nothLbl}" st
    let st := emitLabel justLbl st
    let (v32, st) := freshReg "u32tr" st
    let st := emitLine s!"  {v32} = trunc i64 {aStr} to i32" st
    let (jPtr, st) <- emitMakeCtor prog mbName 1 [("i32", v32)] st
    let justEnd := st.currentBlock
    let st := emitLine s!"  br label %{mergeLbl}" st
    let st := emitLabel nothLbl st
    let (nPtr, st) <- emitMakeCtor prog mbName 0 [] st
    let nothEnd := st.currentBlock
    let st := emitLine s!"  br label %{mergeLbl}" st
    let st := emitLabel mergeLbl st
    let (phiR, st) := freshReg "mu32" st
    let st := emitLine s!"  {phiR} = phi {mbLlvm} [ {jPtr}, %{justEnd} ], [ {nPtr}, %{nothEnd} ]" st
    .ok (phiR, st)
  | .uint32ToInt =>
    let (r, st) := freshReg "u32zext" st
    .ok (r, emitLine s!"  {r} = zext i32 {aStr} to i64" st)
  | .uint64FromInt => do
    let mbName <- match resTy with | .adt n => .ok n | _ => .error "unexpected return type for UInt64.fromInt"
    let mbLlvm <- llvmTyChecked prog (.adt mbName)
    let (okCond, st) := freshReg "u64ok" st
    let (justLbl, st) := freshLbl "u64_just" st
    let (nothLbl, st) := freshLbl "u64_noth" st
    let (mergeLbl, st) := freshLbl "u64_merge" st
    let st := emitLine s!"  {okCond} = icmp sge i64 {aStr}, 0" st
    let st := emitLine s!"  br i1 {okCond}, label %{justLbl}, label %{nothLbl}" st
    let st := emitLabel justLbl st
    let (jPtr, st) <- emitMakeCtor prog mbName 1 [("i64", aStr)] st
    let justEnd := st.currentBlock
    let st := emitLine s!"  br label %{mergeLbl}" st
    let st := emitLabel nothLbl st
    let (nPtr, st) <- emitMakeCtor prog mbName 0 [] st
    let nothEnd := st.currentBlock
    let st := emitLine s!"  br label %{mergeLbl}" st
    let st := emitLabel mergeLbl st
    let (phiR, st) := freshReg "mu64" st
    let st := emitLine s!"  {phiR} = phi {mbLlvm} [ {jPtr}, %{justEnd} ], [ {nPtr}, %{nothEnd} ]" st
    .ok (phiR, st)
  | .uint64ToInt => do
    let mbName <- match resTy with | .adt n => .ok n | _ => .error "unexpected return type for UInt64.toInt"
    let mbLlvm <- llvmTyChecked prog (.adt mbName)
    let (okCond, st) := freshReg "u64iok" st
    let (justLbl, st) := freshLbl "u64i_just" st
    let (nothLbl, st) := freshLbl "u64i_noth" st
    let (mergeLbl, st) := freshLbl "u64i_merge" st
    let st := emitLine s!"  {okCond} = icmp ule i64 {aStr}, 9223372036854775807" st
    let st := emitLine s!"  br i1 {okCond}, label %{justLbl}, label %{nothLbl}" st
    let st := emitLabel justLbl st
    let (jPtr, st) <- emitMakeCtor prog mbName 1 [("i64", aStr)] st
    let justEnd := st.currentBlock
    let st := emitLine s!"  br label %{mergeLbl}" st
    let st := emitLabel nothLbl st
    let (nPtr, st) <- emitMakeCtor prog mbName 0 [] st
    let nothEnd := st.currentBlock
    let st := emitLine s!"  br label %{mergeLbl}" st
    let st := emitLabel mergeLbl st
    let (phiR, st) := freshReg "mu64i" st
    let st := emitLine s!"  {phiR} = phi {mbLlvm} [ {jPtr}, %{justEnd} ], [ {nPtr}, %{nothEnd} ]" st
    .ok (phiR, st)
  | .uint64WrapFromInt | .uint64WrapToInt =>
    .ok (aStr, st)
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
  | .floatToFloat32 =>
    let (r, st) := freshReg "fptrunc" st
    let st := emitLine s!"  {r} = fptrunc double {aStr} to float" st
    .ok (emitCheckFiniteF32 r st)
  | .floatToInt => do
    let mbName <- match resTy with | .adt n => .ok n | _ => .error "unexpected return type for Float.toInt"
    let mbLlvm <- llvmTyChecked prog (.adt mbName)
    let (geMin, st) := freshReg "f2ige" st
    let (ltMax, st) := freshReg "f2ilt" st
    let (okCond, st) := freshReg "f2iok" st
    let (justLbl, st) := freshLbl "f2i_just" st
    let (nothLbl, st) := freshLbl "f2i_noth" st
    let (mergeLbl, st) := freshLbl "f2i_merge" st
    let st := emitLine s!"  {geMin} = fcmp oge double {aStr}, 0xC3E0000000000000" st
    let st := emitLine s!"  {ltMax} = fcmp olt double {aStr}, 0x43E0000000000000" st
    let st := emitLine s!"  {okCond} = and i1 {geMin}, {ltMax}" st
    let st := emitLine s!"  br i1 {okCond}, label %{justLbl}, label %{nothLbl}" st
    let st := emitLabel justLbl st
    let (iv, st) := freshReg "f2iv" st
    let st := emitLine s!"  {iv} = fptosi double {aStr} to i64" st
    let (jPtr, st) <- emitMakeCtor prog mbName 1 [("i64", iv)] st
    let justEnd := st.currentBlock
    let st := emitLine s!"  br label %{mergeLbl}" st
    let st := emitLabel nothLbl st
    let (nPtr, st) <- emitMakeCtor prog mbName 0 [] st
    let nothEnd := st.currentBlock
    let st := emitLine s!"  br label %{mergeLbl}" st
    let st := emitLabel mergeLbl st
    let (phiR, st) := freshReg "mf2i" st
    let st := emitLine s!"  {phiR} = phi {mbLlvm} [ {jPtr}, %{justEnd} ], [ {nPtr}, %{nothEnd} ]" st
    .ok (phiR, st)
  | .floatToBits =>
    -- `-0.0 == 0.0`, so both must give the same bits: adding 0.0 turns -0.0 into 0.0.
    let (z, st) := freshReg "f2bitsz" st
    let st := emitLine s!"  {z} = fadd double {aStr}, 0.0" st
    let (r, st) := freshReg "f2bits" st
    .ok (r, emitLine s!"  {r} = bitcast double {z} to i64" st)
  | .floatFromBits => do
    let mbName <- match resTy with | .adt n => .ok n | _ => .error "unexpected return type for Float.fromBits"
    let mbLlvm <- llvmTyChecked prog (.adt mbName)
    let (fv, st) := freshReg "fbval" st
    let (absV, st) := freshReg "fbabs" st
    let (okCond, st) := freshReg "fbok" st
    let (justLbl, st) := freshLbl "fb_just" st
    let (nothLbl, st) := freshLbl "fb_noth" st
    let (mergeLbl, st) := freshLbl "fb_merge" st
    let st := emitLine s!"  {fv} = bitcast i64 {aStr} to double" st
    let st := emitLine s!"  {absV} = call double @llvm.fabs.f64(double {fv})" st
    let st := emitLine s!"  {okCond} = fcmp olt double {absV}, 0x7FF0000000000000" st
    let st := emitLine s!"  br i1 {okCond}, label %{justLbl}, label %{nothLbl}" st
    let st := emitLabel justLbl st
    let (jPtr, st) <- emitMakeCtor prog mbName 1 [("double", fv)] st
    let justEnd := st.currentBlock
    let st := emitLine s!"  br label %{mergeLbl}" st
    let st := emitLabel nothLbl st
    let (nPtr, st) <- emitMakeCtor prog mbName 0 [] st
    let nothEnd := st.currentBlock
    let st := emitLine s!"  br label %{mergeLbl}" st
    let st := emitLabel mergeLbl st
    let (phiR, st) := freshReg "mfb" st
    let st := emitLine s!"  {phiR} = phi {mbLlvm} [ {jPtr}, %{justEnd} ], [ {nPtr}, %{nothEnd} ]" st
    .ok (phiR, st)
  | .float32Neg =>
    let (r, st) := freshReg "f32neg" st
    let st := emitLine s!"  {r} = fneg float {aStr}" st
    .ok (emitCheckFiniteF32 r st)
  | .float32Abs =>
    let (r, st) := freshReg "f32abs" st
    let st := emitLine s!"  {r} = call float @llvm.fabs.f32(float {aStr})" st
    .ok (emitCheckFiniteF32 r st)
  | .float32Sqrt =>
    let (isNeg, st) := freshReg "f32nchk" st
    let (trapLbl, st) := freshLbl "trap_f32sqrt" st
    let (okLbl, st) := freshLbl "ok_f32sqrt" st
    let st := emitLine s!"  {isNeg} = fcmp olt float {aStr}, 0x0000000000000000" st
    let st := emitLine s!"  br i1 {isNeg}, label %{trapLbl}, label %{okLbl}" st
    let st := emitLabel trapLbl st
    let st := emitTrapBranch "@.str.trap.nan" st
    let st := emitLabel okLbl st
    let (r, st) := freshReg "f32sqrt" st
    let st := emitLine s!"  {r} = call float @llvm.sqrt.f32(float {aStr})" st
    .ok (emitCheckFiniteF32 r st)
  | .float32FromInt =>
    let (r, st) := freshReg "i2f32" st
    let st := emitLine s!"  {r} = sitofp i64 {aStr} to float" st
    .ok (emitCheckFiniteF32 r st)
  | .float32ToFloat =>
    let (r, st) := freshReg "fpext" st
    .ok (r, emitLine s!"  {r} = fpext float {aStr} to double" st)
  | .float32ToInt => do
    let mbName <- match resTy with | .adt n => .ok n | _ => .error "unexpected return type for Float32.toInt"
    let mbLlvm <- llvmTyChecked prog (.adt mbName)
    let (geMin, st) := freshReg "f32ige" st
    let (ltMax, st) := freshReg "f32ilt" st
    let (okCond, st) := freshReg "f32iok" st
    let (justLbl, st) := freshLbl "f32i_just" st
    let (nothLbl, st) := freshLbl "f32i_noth" st
    let (mergeLbl, st) := freshLbl "f32i_merge" st
    let st := emitLine s!"  {geMin} = fcmp oge float {aStr}, 0xC3E0000000000000" st
    let st := emitLine s!"  {ltMax} = fcmp olt float {aStr}, 0x43E0000000000000" st
    let st := emitLine s!"  {okCond} = and i1 {geMin}, {ltMax}" st
    let st := emitLine s!"  br i1 {okCond}, label %{justLbl}, label %{nothLbl}" st
    let st := emitLabel justLbl st
    let (iv, st) := freshReg "f32iv" st
    let st := emitLine s!"  {iv} = fptosi float {aStr} to i64" st
    let (jPtr, st) <- emitMakeCtor prog mbName 1 [("i64", iv)] st
    let justEnd := st.currentBlock
    let st := emitLine s!"  br label %{mergeLbl}" st
    let st := emitLabel nothLbl st
    let (nPtr, st) <- emitMakeCtor prog mbName 0 [] st
    let nothEnd := st.currentBlock
    let st := emitLine s!"  br label %{mergeLbl}" st
    let st := emitLabel mergeLbl st
    let (phiR, st) := freshReg "mf32i" st
    let st := emitLine s!"  {phiR} = phi {mbLlvm} [ {jPtr}, %{justEnd} ], [ {nPtr}, %{nothEnd} ]" st
    .ok (phiR, st)
  | .float32ToBits =>
    let (z, st) := freshReg "f32bitsz" st
    let st := emitLine s!"  {z} = fadd float {aStr}, 0.0" st
    let (r, st) := freshReg "f32bits" st
    .ok (r, emitLine s!"  {r} = bitcast float {z} to i32" st)
  | .float32FromBits => do
    let mbName <- match resTy with | .adt n => .ok n | _ => .error "unexpected return type for Float32.fromBits"
    let mbLlvm <- llvmTyChecked prog (.adt mbName)
    let (fv, st) := freshReg "f32bval" st
    let (absV, st) := freshReg "f32babs" st
    let (okCond, st) := freshReg "f32bok" st
    let (justLbl, st) := freshLbl "f32b_just" st
    let (nothLbl, st) := freshLbl "f32b_noth" st
    let (mergeLbl, st) := freshLbl "f32b_merge" st
    let st := emitLine s!"  {fv} = bitcast i32 {aStr} to float" st
    let st := emitLine s!"  {absV} = call float @llvm.fabs.f32(float {fv})" st
    let st := emitLine s!"  {okCond} = fcmp olt float {absV}, 0x7FF0000000000000" st
    let st := emitLine s!"  br i1 {okCond}, label %{justLbl}, label %{nothLbl}" st
    let st := emitLabel justLbl st
    let (jPtr, st) <- emitMakeCtor prog mbName 1 [("float", fv)] st
    let justEnd := st.currentBlock
    let st := emitLine s!"  br label %{mergeLbl}" st
    let st := emitLabel nothLbl st
    let (nPtr, st) <- emitMakeCtor prog mbName 0 [] st
    let nothEnd := st.currentBlock
    let st := emitLine s!"  br label %{mergeLbl}" st
    let st := emitLabel mergeLbl st
    let (phiR, st) := freshReg "mf32b" st
    let st := emitLine s!"  {phiR} = phi {mbLlvm} [ {jPtr}, %{justEnd} ], [ {nPtr}, %{nothEnd} ]" st
    .ok (phiR, st)
  | .floatMathUn isF32 mop =>
    let ft := if isF32 then "float" else "double"
    let cfn := floatMathUnCName isF32 mop
    let (r, st) := freshReg "fmath" st
    let st := emitLine s!"  {r} = call {ft} {cfn}({ft} {aStr})" st
    if isF32 then .ok (emitCheckFiniteF32 r st)
    else .ok (emitCheckFinite r st)
  | .vecNeg dim =>
    let vty := vecLlvmTy dim
    let (r, st) := freshReg "vneg" st
    let st := emitLine s!"  {r} = fneg {vty} {aStr}" st
    .ok (emitCheckFiniteVec dim r st)
  | .vecLength dim =>
    let vty := vecLlvmTy dim
    let (sqV, st) := freshReg "vsq" st
    let st := emitLine s!"  {sqV} = fmul {vty} {aStr}, {aStr}" st
    let (sumR, st) :=
      (List.range dim).foldl
        (fun (acc : Option String × EmitState) k =>
          let (prev?, s) := acc
          let (el, s) := freshReg "vl" s
          let s := emitLine s!"  {el} = extractelement {vty} {sqV}, i32 {k}" s
          match prev? with
          | none => (some el, s)
          | some p =>
            let (sm, s) := freshReg "vsm" s
            (some sm, emitLine s!"  {sm} = fadd float {p}, {el}" s))
        (none, st)
    let sqSum := sumR.getD "0x0000000000000000"
    let (r, st) := freshReg "vlen" st
    let st := emitLine s!"  {r} = call float @llvm.sqrt.f32(float {sqSum})" st
    .ok (emitCheckFiniteF32 r st)
  | .vecProj dim idx =>
    let vty := vecLlvmTy dim
    let (r, st) := freshReg "vproj" st
    .ok (r, emitLine s!"  {r} = extractelement {vty} {aStr}, i32 {idx}" st)
  | .byteToInt =>
    let (r, st) := freshReg "b2i" st
    .ok (r, emitLine s!"  {r} = zext i8 {aStr} to i64" st)
  | .byteWrapFromInt =>
    let (r, st) := freshReg "wbtr" st
    .ok (r, emitLine s!"  {r} = trunc i64 {aStr} to i8" st)
  | .charToInt =>
    let (r, st) := freshReg "c2i" st
    .ok (r, emitLine s!"  {r} = zext i32 {aStr} to i64" st)
  | .byteFromInt => do
    let mbName <- match resTy with | .adt n => .ok n | _ => .error "unexpected return type for Byte.fromInt"
    let mbLlvm <- llvmTyChecked prog (.adt mbName)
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
    let st := emitLine s!"  {phiR} = phi {mbLlvm} [ {jPtr}, %{justEnd} ], [ {nPtr}, %{nothEnd} ]" st
    .ok (phiR, st)
  | .charFromInt => do
    let mcName <- match resTy with | .adt n => .ok n | _ => .error "unexpected return type for Char.fromInt"
    let mcLlvm <- llvmTyChecked prog (.adt mcName)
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
    let (jVal, st) <- emitMakeCtor prog mcName 1 [("i32", cVal)] st
    let justEnd := st.currentBlock
    let st := emitLine s!"  br label %{mergeLbl}" st
    let st := emitLabel nothLbl st
    let (nVal, st) <- emitMakeCtor prog mcName 0 [] st
    let nothEnd := st.currentBlock
    let st := emitLine s!"  br label %{mergeLbl}" st
    let st := emitLabel mergeLbl st
    let (phiR, st) := freshReg "mc" st
    let st := emitLine s!"  {phiR} = phi {mcLlvm} [ {jVal}, %{justEnd} ], [ {nVal}, %{nothEnd} ]" st
    .ok (phiR, st)
  | .stringLength =>
    let (r, st) := freshReg "slen" st
    .ok (r, emitLine s!"  {r} = call i64 @xylem_str_len(ptr {aStr})" st)
  | .stringFromInt =>
    let (r, st) := freshReg "sfi" st
    .ok (r, emitLine s!"  {r} = call ptr @xylem_str_from_int(i64 {aStr})" st)
  | .stringFromFloat =>
    let (r, st) := freshReg "sff" st
    .ok (r, emitLine s!"  {r} = call ptr @xylem_debug_float(double {aStr})" st)
  | .floatParse => do
    let mbName <- match resTy with | .adt n => .ok n | _ => .error "unexpected return type for Float.parse"
    let (pR, st) := freshReg "fpp" st
    let (lR, st) := freshReg "fpl" st
    let (valSlot, st) := emitEntryAlloca "fpval" "double" st
    let (okReg, st) := freshReg "fpok" st
    let st := emitLine s!"  {pR} = extractvalue \{ ptr, i64 } {aStr}, 0" st
    let st := emitLine s!"  {lR} = extractvalue \{ ptr, i64 } {aStr}, 1" st
    let st := emitLine s!"  {okReg} = call zeroext i1 @xylem_float_parse(ptr {pR}, i64 {lR}, ptr {valSlot})" st
    emitMaybeFromBoolSlot prog mbName okReg valSlot "double" st
  | .stringFromUtf8 => do
    let resName <- match resTy with | .adt n => .ok n | _ => .error "unexpected return type for String.fromUtf8"
    let (errSlot, st) := emitEntryAlloca "uerrp" "i64" st
    let (sPtr, st) := freshReg "ustr" st
    let (errVal, st) := freshReg "uerr" st
    let st := emitLine s!"  {sPtr} = call ptr @xylem_str_from_utf8_arr(ptr {aStr}, ptr {errSlot})" st
    let st := emitLine s!"  {errVal} = load i64, ptr {errSlot}" st
    emitResultPtrFromOutErr prog resName sPtr errVal true false st
  | .stringFromUtf8Lossy =>
    let (sPtr, st) := freshReg "u8lstr" st
    .ok (sPtr, emitLine s!"  {sPtr} = call ptr @xylem_str_from_utf8_lossy(ptr {aStr})" st)
  | .arrayLength =>
    .ok (emitArrLen aStr st)
  | .arrayAsSlice =>
    let (pR, st) := freshReg "asptr" st
    let st := emitLine s!"  {pR} = call ptr @xylem_arr_data_ptr(ptr {aStr})" st
    let (lR, st) := emitArrLen aStr st
    .ok (emitMakePair "ptr" pR "i64" lR st)
  | .sliceLen | .strSliceLen =>
    let (r, st) := freshReg "slen" st
    .ok (r, emitLine s!"  {r} = extractvalue \{ ptr, i64 } {aStr}, 1" st)
  | .sliceToArray => do
    let elemTy <- match resTy with | .array e => .ok e | _ => .error "unexpected return type for Slice.toArray"
    let elemLlvm <- llvmTyChecked prog elemTy
    let (sPtr, st) := freshReg "s2ap" st
    let (sLen, st) := freshReg "s2al" st
    let (esz, st) := emitSizeOf elemLlvm st
    let (arr, st) := freshReg "s2aa" st
    let (loopLbl, st) := freshLbl "s2a_loop" st
    let (bodyLbl, st) := freshLbl "s2a_body" st
    let (doneLbl, st) := freshLbl "s2a_done" st
    let (iPhi, st) := freshReg "s2ai" st
    let (cond, st) := freshReg "s2ac" st
    let (srcSlot, st) := freshReg "s2as" st
    let (valR, st) := freshReg "s2av" st
    let (dstSlot, st) := freshReg "s2ad" st
    let (nextI, st) := freshReg "s2ani" st
    let st := emitLine s!"  {sPtr} = extractvalue \{ ptr, i64 } {aStr}, 0" st
    let st := emitLine s!"  {sLen} = extractvalue \{ ptr, i64 } {aStr}, 1" st
    let st := emitLine s!"  {arr} = call ptr @xylem_arr_new_filled_zero(i64 {esz}, i64 {sLen})" st
    let (dstData, st) := emitArrDataPtrRaw arr st
    let preBlk := st.currentBlock
    let st := emitLine s!"  br label %{loopLbl}" st
    let st := emitLabel loopLbl st
    let st := emitLine s!"  {iPhi} = phi i64 [ 0, %{preBlk} ], [ {nextI}, %{bodyLbl} ]" st
    let st := emitLine s!"  {cond} = icmp slt i64 {iPhi}, {sLen}" st
    let st := emitLine s!"  br i1 {cond}, label %{bodyLbl}, label %{doneLbl}" st
    let st := emitLabel bodyLbl st
    let st := emitLine s!"  {srcSlot} = getelementptr inbounds {elemLlvm}, ptr {sPtr}, i64 {iPhi}" st
    let st := emitLine s!"  {valR} = load {elemLlvm}, ptr {srcSlot}" st
    let (storeVal, st) :=
      if tyOwnsHeap prog elemTy then
        let (cln, s1) := freshReg "s2acln" st
        (cln, emitLine s!"  {cln} = call {elemLlvm} {llvmCloneName elemTy}({elemLlvm} {valR})" s1)
      else (valR, st)
    let st := emitLine s!"  {dstSlot} = getelementptr inbounds {elemLlvm}, ptr {dstData}, i64 {iPhi}" st
    let st := emitLine s!"  store {elemLlvm} {storeVal}, ptr {dstSlot}" st
    let st := emitLine s!"  {nextI} = add nuw i64 {iPhi}, 1" st
    let st := emitLine s!"  br label %{loopLbl}" st
    let st := emitLabel doneLbl st
    .ok (arr, st)
  | .stringAsSlice | .stringAsBytes =>
    let (pR, st) := freshReg "ssptr" st
    let (lR, st) := freshReg "sslen" st
    let st := emitLine s!"  {pR} = call ptr @xylem_str_data_ptr(ptr {aStr})" st
    let st := emitLine s!"  {lR} = call i64 @xylem_str_len(ptr {aStr})" st
    .ok (emitMakePair "ptr" pR "i64" lR st)
  | .stringToBytes =>
    let (pR, st) := freshReg "s2bp" st
    let (lR, st) := freshReg "s2bl" st
    let (r, st) := freshReg "s2ba" st
    let st := emitLine s!"  {pR} = call ptr @xylem_str_data_ptr(ptr {aStr})" st
    let st := emitLine s!"  {lR} = call i64 @xylem_str_len(ptr {aStr})" st
    .ok (r, emitLine s!"  {r} = call ptr @xylem_arr_from_raw_bytes(ptr {pR}, i64 {lR})" st)
  | .strSliceAsBytes =>
    .ok (aStr, st)
  | .strSliceToBytes =>
    let (pR, st) := freshReg "ss2bp" st
    let (lR, st) := freshReg "ss2bl" st
    let (r, st) := freshReg "ss2ba" st
    let st := emitLine s!"  {pR} = extractvalue \{ ptr, i64 } {aStr}, 0" st
    let st := emitLine s!"  {lR} = extractvalue \{ ptr, i64 } {aStr}, 1" st
    .ok (r, emitLine s!"  {r} = call ptr @xylem_arr_from_raw_bytes(ptr {pR}, i64 {lR})" st)
  | .strSliceToString =>
    let (pR, st) := freshReg "sstsp" st
    let (lR, st) := freshReg "sstsl" st
    let (r, st) := freshReg "sstsr" st
    let st := emitLine s!"  {pR} = extractvalue \{ ptr, i64 } {aStr}, 0" st
    let st := emitLine s!"  {lR} = extractvalue \{ ptr, i64 } {aStr}, 1" st
    let st := emitLine s!"  {r} = call ptr @xylem_strslice_to_string(ptr {pR}, i64 {lR})" st
    .ok (r, st)
  | .hashScalar =>
    let fnvOff := "-3750763034362895579"
    match argTy.unborrow with
    | .int | .uint64 | .arenaId _ | .compactSlotId _ | .gcId _ =>
      .ok (emitHashMix fnvOff aStr st)
    | .int32 | .uint32 | .char =>
      let (ext, st) := freshReg "hze" st
      let st := emitLine s!"  {ext} = zext i32 {aStr} to i64" st
      .ok (emitHashMix fnvOff ext st)
    | .byte =>
      let (ext, st) := freshReg "hze" st
      let st := emitLine s!"  {ext} = zext i8 {aStr} to i64" st
      .ok (emitHashMix fnvOff ext st)
    | .bool =>
      let (ext, st) := freshReg "hze" st
      let st := emitLine s!"  {ext} = zext i1 {aStr} to i64" st
      .ok (emitHashMix fnvOff ext st)
    | .unit =>
      .ok (emitHashMix fnvOff "0" st)
    | .float =>
      let (isZ, st) := freshReg "hfz" st
      let (cF, st) := freshReg "hfc" st
      let (b64, st) := freshReg "hfb" st
      let st := emitLine s!"  {isZ} = fcmp oeq double {aStr}, 0.0" st
      let st := emitLine s!"  {cF} = select i1 {isZ}, double 0.0, double {aStr}" st
      let st := emitLine s!"  {b64} = bitcast double {cF} to i64" st
      .ok (emitHashMix fnvOff b64 st)
    | .float32 =>
      let (b64, st) := emitCanonF32Bits64 aStr st
      .ok (emitHashMix fnvOff b64 st)
    | .vec2 =>
      let (e0, st) := freshReg "hv0" st
      let (e1, st) := freshReg "hv1" st
      let st := emitLine s!"  {e0} = extractelement <2 x float> {aStr}, i32 0" st
      let st := emitLine s!"  {e1} = extractelement <2 x float> {aStr}, i32 1" st
      let (b0, st) := emitCanonF32Bits64 e0 st
      let (b1, st) := emitCanonF32Bits64 e1 st
      let (h0, st) := emitHashMix fnvOff b0 st
      .ok (emitHashMix h0 b1 st)
    | .vec3 =>
      let (e0, st) := freshReg "hv0" st
      let (e1, st) := freshReg "hv1" st
      let (e2, st) := freshReg "hv2" st
      let st := emitLine s!"  {e0} = extractelement <3 x float> {aStr}, i32 0" st
      let st := emitLine s!"  {e1} = extractelement <3 x float> {aStr}, i32 1" st
      let st := emitLine s!"  {e2} = extractelement <3 x float> {aStr}, i32 2" st
      let (b0, st) := emitCanonF32Bits64 e0 st
      let (b1, st) := emitCanonF32Bits64 e1 st
      let (b2, st) := emitCanonF32Bits64 e2 st
      let (h0, st) := emitHashMix fnvOff b0 st
      let (h1, st) := emitHashMix h0 b1 st
      .ok (emitHashMix h1 b2 st)
    | .vec4 =>
      let (e0, st) := freshReg "hv0" st
      let (e1, st) := freshReg "hv1" st
      let (e2, st) := freshReg "hv2" st
      let (e3, st) := freshReg "hv3" st
      let st := emitLine s!"  {e0} = extractelement <4 x float> {aStr}, i32 0" st
      let st := emitLine s!"  {e1} = extractelement <4 x float> {aStr}, i32 1" st
      let st := emitLine s!"  {e2} = extractelement <4 x float> {aStr}, i32 2" st
      let st := emitLine s!"  {e3} = extractelement <4 x float> {aStr}, i32 3" st
      let (b0, st) := emitCanonF32Bits64 e0 st
      let (b1, st) := emitCanonF32Bits64 e1 st
      let (b2, st) := emitCanonF32Bits64 e2 st
      let (b3, st) := emitCanonF32Bits64 e3 st
      let (h0, st) := emitHashMix fnvOff b0 st
      let (h1, st) := emitHashMix h0 b1 st
      let (h2, st) := emitHashMix h1 b2 st
      .ok (emitHashMix h2 b3 st)
    | .slotId _ =>
      let (u, st) := freshReg "hsu" st
      let (g32, st) := freshReg "hsg" st
      let (i32, st) := freshReg "hsi" st
      let (g64, st) := freshReg "hsge" st
      let (i64, st) := freshReg "hsie" st
      let st := emitLine s!"  {u} = extractvalue \{ i64, i32, i32 } {aStr}, 0" st
      let st := emitLine s!"  {g32} = extractvalue \{ i64, i32, i32 } {aStr}, 1" st
      let st := emitLine s!"  {i32} = extractvalue \{ i64, i32, i32 } {aStr}, 2" st
      let st := emitLine s!"  {g64} = zext i32 {g32} to i64" st
      let st := emitLine s!"  {i64} = zext i32 {i32} to i64" st
      let (h0, st) := emitHashMix fnvOff u st
      let (h1, st) := emitHashMix h0 g64 st
      .ok (emitHashMix h1 i64 st)
    | other => .error s!"unexpected type `{other.render}` for Core IR hashScalar"
  | .hashString =>
    let (r, st) := freshReg "hstr" st
    .ok (r, emitLine s!"  {r} = call i64 @xylem_hash_str(ptr {aStr})" st)
  | .hashStrSlice =>
    let (pR, st) := freshReg "hsp" st
    let (lR, st) := freshReg "hsl" st
    let (r, st) := freshReg "hsr" st
    let st := emitLine s!"  {pR} = extractvalue \{ ptr, i64 } {aStr}, 0" st
    let st := emitLine s!"  {lR} = extractvalue \{ ptr, i64 } {aStr}, 1" st
    let st := emitLine s!"  {r} = call i64 @xylem_hash_bytes(ptr {pR}, i64 {lR})" st
    .ok (r, st)
  | .debugScalar =>
    match argTy.unborrow with
    | .int =>
      let (r, st) := freshReg "dbg" st
      .ok (r, emitLine s!"  {r} = call ptr @xylem_str_from_int(i64 {aStr})" st)
    | .int32 =>
      let (ext, st) := freshReg "dbge" st
      let (r, st) := freshReg "dbg" st
      let st := emitLine s!"  {ext} = sext i32 {aStr} to i64" st
      .ok (r, emitLine s!"  {r} = call ptr @xylem_str_from_int(i64 {ext})" st)
    | .uint32 =>
      let (ext, st) := freshReg "dbge" st
      let (r, st) := freshReg "dbg" st
      let st := emitLine s!"  {ext} = zext i32 {aStr} to i64" st
      .ok (r, emitLine s!"  {r} = call ptr @xylem_str_from_int(i64 {ext})" st)
    | .uint64 =>
      let (r, st) := freshReg "dbg" st
      .ok (r, emitLine s!"  {r} = call ptr @xylem_debug_uint64(i64 {aStr})" st)
    | .byte =>
      let (ext, st) := freshReg "dbge" st
      let (r, st) := freshReg "dbg" st
      let st := emitLine s!"  {ext} = zext i8 {aStr} to i64" st
      .ok (r, emitLine s!"  {r} = call ptr @xylem_str_from_int(i64 {ext})" st)
    | .float =>
      let (r, st) := freshReg "dbg" st
      .ok (r, emitLine s!"  {r} = call ptr @xylem_debug_float(double {aStr})" st)
    | .float32 =>
      let (ext, st) := freshReg "dbgf" st
      let (r, st) := freshReg "dbg" st
      let st := emitLine s!"  {ext} = fpext float {aStr} to double" st
      .ok (r, emitLine s!"  {r} = call ptr @xylem_debug_float(double {ext})" st)
    | .vec2 =>
      let (e0, st) := freshReg "dv0" st
      let (e1, st) := freshReg "dv1" st
      let (r, st) := freshReg "dbg" st
      let st := emitLine s!"  {e0} = extractelement <2 x float> {aStr}, i32 0" st
      let st := emitLine s!"  {e1} = extractelement <2 x float> {aStr}, i32 1" st
      .ok (r, emitLine s!"  {r} = call ptr @xylem_debug_vec2(float {e0}, float {e1})" st)
    | .vec3 =>
      let (e0, st) := freshReg "dv0" st
      let (e1, st) := freshReg "dv1" st
      let (e2, st) := freshReg "dv2" st
      let (r, st) := freshReg "dbg" st
      let st := emitLine s!"  {e0} = extractelement <3 x float> {aStr}, i32 0" st
      let st := emitLine s!"  {e1} = extractelement <3 x float> {aStr}, i32 1" st
      let st := emitLine s!"  {e2} = extractelement <3 x float> {aStr}, i32 2" st
      .ok (r, emitLine s!"  {r} = call ptr @xylem_debug_vec3(float {e0}, float {e1}, float {e2})" st)
    | .vec4 =>
      let (e0, st) := freshReg "dv0" st
      let (e1, st) := freshReg "dv1" st
      let (e2, st) := freshReg "dv2" st
      let (e3, st) := freshReg "dv3" st
      let (r, st) := freshReg "dbg" st
      let st := emitLine s!"  {e0} = extractelement <4 x float> {aStr}, i32 0" st
      let st := emitLine s!"  {e1} = extractelement <4 x float> {aStr}, i32 1" st
      let st := emitLine s!"  {e2} = extractelement <4 x float> {aStr}, i32 2" st
      let st := emitLine s!"  {e3} = extractelement <4 x float> {aStr}, i32 3" st
      .ok (r, emitLine s!"  {r} = call ptr @xylem_debug_vec4(float {e0}, float {e1}, float {e2}, float {e3})" st)
    | .bool =>
      let (k, st) := freshReg "dbgk" st
      let (r, st) := freshReg "dbg" st
      let st := emitLine s!"  {k} = select i1 {aStr}, i64 0, i64 1" st
      .ok (r, emitLine s!"  {r} = call ptr @xylem_debug_const(i64 {k})" st)
    | .char =>
      let (r, st) := freshReg "dbg" st
      .ok (r, emitLine s!"  {r} = call ptr @xylem_debug_char(i32 {aStr})" st)
    | .string =>
      let (r, st) := freshReg "dbg" st
      .ok (r, emitLine s!"  {r} = call ptr @xylem_debug_quote_str(ptr {aStr})" st)
    | .strSlice =>
      let (pR, st) := freshReg "dsp" st
      let (lR, st) := freshReg "dsl" st
      let (r, st) := freshReg "dbg" st
      let st := emitLine s!"  {pR} = extractvalue \{ ptr, i64 } {aStr}, 0" st
      let st := emitLine s!"  {lR} = extractvalue \{ ptr, i64 } {aStr}, 1" st
      .ok (r, emitLine s!"  {r} = call ptr @xylem_debug_quote_bytes(ptr {pR}, i64 {lR})" st)
    | .unit =>
      let (r, st) := freshReg "dbg" st
      .ok (r, emitLine s!"  {r} = call ptr @xylem_debug_const(i64 2)" st)
    | .arenaId _ =>
      let (idx, st) := freshReg "dai" st
      let (r, st) := freshReg "dbg" st
      let st := emitLine s!"  {idx} = and i64 {aStr}, 4294967295" st
      .ok (r, emitLine s!"  {r} = call ptr @xylem_debug_handle2(i64 0, i64 {idx})" st)
    | .gcId _ =>
      let (idx, st) := freshReg "dgi" st
      let (r, st) := freshReg "dbg" st
      let st := emitLine s!"  {idx} = and i64 {aStr}, 4294967295" st
      .ok (r, emitLine s!"  {r} = call ptr @xylem_debug_handle2(i64 1, i64 {idx})" st)
    | .slotId _ =>
      let (g32, st) := freshReg "dsg" st
      let (i32, st) := freshReg "dsi" st
      let (g64, st) := freshReg "dsge" st
      let (i64, st) := freshReg "dsie" st
      let (r, st) := freshReg "dbg" st
      let st := emitLine s!"  {g32} = extractvalue \{ i64, i32, i32 } {aStr}, 1" st
      let st := emitLine s!"  {i32} = extractvalue \{ i64, i32, i32 } {aStr}, 2" st
      let st := emitLine s!"  {g64} = zext i32 {g32} to i64" st
      let st := emitLine s!"  {i64} = zext i32 {i32} to i64" st
      .ok (r, emitLine s!"  {r} = call ptr @xylem_debug_handle3(i64 0, i64 {i64}, i64 {g64})" st)
    | .compactSlotId _ =>
      let (idx, st) := freshReg "dci" st
      let (gs, st) := freshReg "dcgs" st
      let (gen, st) := freshReg "dcg" st
      let (r, st) := freshReg "dbg" st
      let st := emitLine s!"  {idx} = and i64 {aStr}, 16777215" st
      let st := emitLine s!"  {gs} = lshr i64 {aStr}, 24" st
      let st := emitLine s!"  {gen} = and i64 {gs}, 16777215" st
      .ok (r, emitLine s!"  {r} = call ptr @xylem_debug_handle3(i64 1, i64 {idx}, i64 {gen})" st)
    | other =>
      let kindCode : Nat :=
        match other with
        | .fn _ _ => 3 | .console => 4 | .file => 5 | .arena _ => 6
        | .slotMap _ => 7 | .compactSlotMap _ => 8 | .secondaryMap _ _ => 9
        | .gcArena _ => 10 | .scope => 11
        | .sender _ | .receiver _ | .reply _ | .awaiter _ | .reqSender _ _ | .reqReceiver _ _ => 12
        | _ => 99
      let (r, st) := freshReg "dbg" st
      .ok (r, emitLine s!"  {r} = call ptr @xylem_debug_const(i64 {kindCode})" st)
  | .boxNew => do
    let elemTy <- match resTy with | .box e => .ok e | _ => .error "unexpected return type for Box.new"
    let elemLlvm <- llvmTyChecked prog elemTy
    let (mem, st) := emitAllocStruct elemLlvm st
    let st := emitLine s!"  store {elemLlvm} {aStr}, ptr {mem}" st
    .ok (mem, st)
  | .boxUnbox => do
    let elemLlvm <- llvmTyChecked prog resTy
    let (val, st) := freshReg "unbx" st
    let st := emitLine s!"  {val} = load {elemLlvm}, ptr {aStr}" st
    let st := emitLine s!"  call void @xylem_free(ptr {aStr})" st
    .ok (val, st)
  | .boxGet => do
    let elemLlvm <- llvmTyChecked prog resTy
    let (val, st) := freshReg "bget" st
    let st := emitLine s!"  {val} = load {elemLlvm}, ptr {aStr}" st
    .ok (val, st)
  | .arenaNew => do
    let elemTy <- match resTy with | .arena e => .ok e | _ => .error "unexpected return type for Arena.new"
    let elemLlvm <- llvmTyChecked prog elemTy
    let (esz, st) := emitSizeOf elemLlvm st
    let (r, st) := freshReg "arn" st
    .ok (r, emitLine s!"  {r} = call ptr @xylem_arena_new(i64 {esz})" st)
  | .arenaLen =>
    let (r, st) := freshReg "arnlen" st
    .ok (r, emitLine s!"  {r} = call i64 @xylem_arena_len(ptr {aStr})" st)
  | .arenaIdIndex =>
    let (r, st) := freshReg "aidx" st
    .ok (r, emitLine s!"  {r} = and i64 {aStr}, 4294967295" st)
  | .slotMapNew => do
    let elemTy <- match resTy with | .slotMap e => .ok e | _ => .error "unexpected return type for SlotMap.new"
    let elemLlvm <- llvmTyChecked prog elemTy
    let (esz, st) := emitSizeOf elemLlvm st
    let (r, st) := freshReg "sm" st
    .ok (r, emitLine s!"  {r} = call ptr @xylem_slotmap_new(i64 {esz})" st)
  | .slotMapLen =>
    let (r, st) := freshReg "smlen" st
    .ok (r, emitLine s!"  {r} = call i64 @xylem_slotmap_len(ptr {aStr})" st)
  | .compactSlotMapNew => do
    let elemTy <- match resTy with | .compactSlotMap e => .ok e | _ => .error "unexpected return type for CompactSlotMap.new"
    let elemLlvm <- llvmTyChecked prog elemTy
    let (esz, st) := emitSizeOf elemLlvm st
    let (r, st) := freshReg "csm" st
    .ok (r, emitLine s!"  {r} = call ptr @xylem_cslotmap_new(i64 {esz})" st)
  | .compactSlotMapLen =>
    let (r, st) := freshReg "csmlen" st
    .ok (r, emitLine s!"  {r} = call i64 @xylem_cslotmap_len(ptr {aStr})" st)
  | .secMapNew => do
    let valTy <- match resTy with | .secondaryMap _ v => .ok v | _ => .error "unexpected return type for SecondaryMap.new"
    let valLlvm <- llvmTyChecked prog valTy
    let (esz, st) := emitSizeOf valLlvm st
    let (uid, st) := freshReg "secuid" st
    let (r, st) := freshReg "sec" st
    let st := emitLine s!"  {uid} = call i64 @xylem_slotmap_uid(ptr {aStr})" st
    .ok (r, emitLine s!"  {r} = call ptr @xylem_secmap_new(i64 {uid}, i64 {esz})" st)
  | .compactSecMapNew => do
    let valTy <- match resTy with | .secondaryMap _ v => .ok v | _ => .error "unexpected return type for CompactSecondaryMap.new"
    let valLlvm <- llvmTyChecked prog valTy
    let (esz, st) := emitSizeOf valLlvm st
    let (uid, st) := freshReg "csecuid" st
    let (r, st) := freshReg "csec" st
    let st := emitLine s!"  {uid} = call i64 @xylem_cslotmap_uid(ptr {aStr})" st
    .ok (r, emitLine s!"  {r} = call ptr @xylem_secmap_new(i64 {uid}, i64 {esz})" st)
  | .secMapLen =>
    let (r, st) := freshReg "seclen" st
    .ok (r, emitLine s!"  {r} = call i64 @xylem_secmap_len(ptr {aStr})" st)
  | .secMapClear => do
    let valTy <- match resTy with | .secondaryMap _ v => .ok v | _ => .error "unexpected return type for SecondaryMap.clear"
    let st :=
      if tyOwnsHeap prog valTy then
        let valLlvm := llvmTy prog valTy
        let (capR, s) := freshReg "seccap" st
        let s := emitLine s!"  {capR} = call i64 @xylem_secmap_cap(ptr {aStr})" s
        let preBlk := s.currentBlock
        let (loopLbl, s) := freshLbl "sec_clr_loop" s
        let (bodyLbl, s) := freshLbl "sec_clr_body" s
        let (occLbl, s) := freshLbl "sec_clr_occ" s
        let (nextLbl, s) := freshLbl "sec_clr_next" s
        let (doneLbl, s) := freshLbl "sec_clr_done" s
        let (iPhi, s) := freshReg "sci" s
        let (condR, s) := freshReg "scc" s
        let (occR, s) := freshReg "sco" s
        let (slotR, s) := freshReg "scs" s
        let (elR, s) := freshReg "sce" s
        let (nextI, s) := freshReg "scni" s
        let s := emitLine s!"  br label %{loopLbl}" s
        let s := emitLabel loopLbl s
        let s := emitLine s!"  {iPhi} = phi i64 [ 0, %{preBlk} ], [ {nextI}, %{nextLbl} ]" s
        let s := emitLine s!"  {condR} = icmp slt i64 {iPhi}, {capR}" s
        let s := emitLine s!"  br i1 {condR}, label %{bodyLbl}, label %{doneLbl}" s
        let s := emitLabel bodyLbl s
        let s := emitLine s!"  {occR} = call zeroext i1 @xylem_secmap_slot_occupied(ptr {aStr}, i64 {iPhi})" s
        let s := emitLine s!"  br i1 {occR}, label %{occLbl}, label %{nextLbl}" s
        let s := emitLabel occLbl s
        let s := emitLine s!"  {slotR} = call ptr @xylem_secmap_slot_ptr_raw(ptr {aStr}, i64 {iPhi})" s
        let s := emitLine s!"  {elR} = load {valLlvm}, ptr {slotR}" s
        let s := emitLine s!"  call void {llvmDropName valTy}({valLlvm} {elR})" s
        let s := emitLine s!"  br label %{nextLbl}" s
        let s := emitLabel nextLbl s
        let s := emitLine s!"  {nextI} = add i64 {iPhi}, 1" s
        let s := emitLine s!"  br label %{loopLbl}" s
        emitLabel doneLbl s
      else st
    let st := emitLine s!"  call void @xylem_secmap_clear_meta(ptr {aStr})" st
    .ok (aStr, st)
  | .gcArenaNew => do
    let elemTy <- match resTy with | .gcArena e => .ok e | _ => .error "unexpected return type for GcArena.new"
    let elemLlvm <- llvmTyChecked prog elemTy
    let (esz, st) := emitSizeOf elemLlvm st
    let (r, st) := freshReg "gca" st
    .ok (r, emitLine s!"  {r} = call ptr @xylem_arena_new(i64 {esz})" st)
  | .gcArenaLen =>
    let (r, st) := freshReg "gclen" st
    .ok (r, emitLine s!"  {r} = call i64 @xylem_arena_len(ptr {aStr})" st)
  | .gcIdIndex =>
    let (r, st) := freshReg "gcidx" st
    .ok (r, emitLine s!"  {r} = and i64 {aStr}, 4294967295" st)
  | .chanNew => do
    let elemTy <- match resTy with | .tuple [.sender e, .receiver _] => .ok e | _ => .error "unexpected return type for Channel.new"
    let elemLlvm <- llvmTyChecked prog elemTy
    let (esz, st) := emitSizeOf elemLlvm st
    let dropCb := if tyOwnsHeap prog elemTy then llvmDropSlotName elemTy else "null"
    let (ch, st) := freshReg "ch" st
    let st := emitLine s!"  {ch} = call ptr @xylem_chan_new(i64 {esz}, ptr {dropCb})" st
    .ok (emitMakePair "ptr" ch "ptr" ch st)
  | .chanCloneSender =>
    let (r, st) := freshReg "chcs" st
    .ok (r, emitLine s!"  {r} = call ptr @xylem_chan_clone_sender(ptr {aStr})" st)
  | .chanCloseSender =>
    .ok ("0", emitLine s!"  call void @xylem_chan_close_sender(ptr {aStr})" st)
  | .chanRecv => do
    let (elemTy, mbName) <-
      match resTy with
      | .tuple [.receiver e, .adt n] => .ok (e, n)
      | _ => .error "unexpected return type for Channel.recv"
    let elemLlvm <- llvmTyChecked prog elemTy
    let mbLlvm <- llvmTyChecked prog (.adt mbName)
    let (outSlot, st) := emitEntryAlloca "crslot" elemLlvm st
    let (okReg, st) := freshReg "crok" st
    let st := emitLine s!"  {okReg} = call zeroext i1 @xylem_chan_recv(ptr {aStr}, ptr {outSlot})" st
    let (mbVal, st) <- emitMaybeFromBoolSlot prog mbName okReg outSlot elemLlvm st
    .ok (emitMakePair "ptr" aStr mbLlvm mbVal st)
  | .chanTryRecv => do
    let (elemTy, trName) <-
      match resTy with
      | .tuple [.receiver e, .adt n] => .ok (e, n)
      | _ => .error "unexpected return type for Channel.tryRecv"
    let elemLlvm <- llvmTyChecked prog elemTy
    let trLlvm <- llvmTyChecked prog (.adt trName)
    let (outSlot, st) := emitEntryAlloca "ctslot" elemLlvm st
    let (stReg, st) := freshReg "ctst" st
    let st := emitLine s!"  {stReg} = call i32 @xylem_chan_try_recv(ptr {aStr}, ptr {outSlot})" st
    let (trVal, st) <- emitStatus3FromSlot prog trName stReg outSlot elemLlvm st
    .ok (emitMakePair "ptr" aStr trLlvm trVal st)
  | .chanCloseReceiver =>
    .ok ("0", emitLine s!"  call void @xylem_chan_close_receiver(ptr {aStr})" st)
  | .oneshotNew => do
    let elemTy <- match resTy with | .tuple [.reply e, .awaiter _] => .ok e | _ => .error "unexpected return type for Oneshot.new"
    let elemLlvm <- llvmTyChecked prog elemTy
    let (esz, st) := emitSizeOf elemLlvm st
    let (os, st) := freshReg "os" st
    let st := emitLine s!"  {os} = call ptr @xylem_oneshot_new(i64 {esz})" st
    .ok (emitMakePair "ptr" os "ptr" os st)
  | .oneshotRecv => do
    let elemLlvm <- llvmTyChecked prog resTy
    let (outSlot, st) := emitEntryAlloca "osslot" elemLlvm st
    let (val, st) := freshReg "osv" st
    let st := emitLine s!"  call void @xylem_oneshot_recv(ptr {aStr}, ptr {outSlot})" st
    let st := emitLine s!"  {val} = load {elemLlvm}, ptr {outSlot}" st
    .ok (val, st)
  | .reqChanNew => do
    let (reqTy, respTy) <-
      match resTy with
      | .tuple [.reqSender q r, .reqReceiver _ _] => .ok (q, r)
      | _ => .error "unexpected return type for ReqChannel.new"
    let reqLlvm <- llvmTyChecked prog reqTy
    let respLlvm <- llvmTyChecked prog respTy
    let (qsz, st) := emitSizeOf reqLlvm st
    let (rsz, st) := emitSizeOf respLlvm st
    let dropCb := if tyOwnsHeap prog reqTy then llvmDropSlotName reqTy else "null"
    let (rc, st) := freshReg "rc" st
    let st := emitLine s!"  {rc} = call ptr @xylem_reqchan_new(i64 {qsz}, i64 {rsz}, ptr {dropCb})" st
    .ok (emitMakePair "ptr" rc "ptr" rc st)
  | .reqChanCloneSender =>
    let (r, st) := freshReg "rccs" st
    .ok (r, emitLine s!"  {r} = call ptr @xylem_reqchan_clone_sender(ptr {aStr})" st)
  | .reqChanCloseSender =>
    .ok ("0", emitLine s!"  call void @xylem_reqchan_close_sender(ptr {aStr})" st)
  | .reqChanAccept => do
    let (reqTy, mbName) <-
      match resTy with
      | .tuple [.reqReceiver q _, .adt n] => .ok (q, n)
      | _ => .error "unexpected return type for ReqChannel.accept"
    let reqLlvm <- llvmTyChecked prog reqTy
    let mbLlvm <- llvmTyChecked prog (.adt mbName)
    let pairTy := llvmStructTy [reqLlvm, "ptr"]
    let (reqSlot, st) := emitEntryAlloca "rqslot" reqLlvm st
    let (repSlot, st) := emitEntryAlloca "rpslot" "ptr" st
    let (okReg, st) := freshReg "raok" st
    let (justLbl, st) := freshLbl "ra_just" st
    let (nothLbl, st) := freshLbl "ra_noth" st
    let (mergeLbl, st) := freshLbl "ra_merge" st
    let st := emitLine s!"  {okReg} = call zeroext i1 @xylem_reqchan_accept(ptr {aStr}, ptr {reqSlot}, ptr {repSlot})" st
    let st := emitLine s!"  br i1 {okReg}, label %{justLbl}, label %{nothLbl}" st
    let st := emitLabel justLbl st
    let (reqVal, st) := freshReg "rqv" st
    let (repPtr, st) := freshReg "rpp" st
    let st := emitLine s!"  {reqVal} = load {reqLlvm}, ptr {reqSlot}" st
    let st := emitLine s!"  {repPtr} = load ptr, ptr {repSlot}" st
    let (pairVal, st) := emitMakePair reqLlvm reqVal "ptr" repPtr st
    let (jVal, st) <- emitMakeCtor prog mbName 1 [(pairTy, pairVal)] st
    let justEnd := st.currentBlock
    let st := emitLine s!"  br label %{mergeLbl}" st
    let st := emitLabel nothLbl st
    let (nVal, st) <- emitMakeCtor prog mbName 0 [] st
    let nothEnd := st.currentBlock
    let st := emitLine s!"  br label %{mergeLbl}" st
    let st := emitLabel mergeLbl st
    let (phiR, st) := freshReg "raphi" st
    let st := emitLine s!"  {phiR} = phi {mbLlvm} [ {jVal}, %{justEnd} ], [ {nVal}, %{nothEnd} ]" st
    .ok (emitMakePair "ptr" aStr mbLlvm phiR st)
  | .reqChanCloseReceiver =>
    .ok ("0", emitLine s!"  call void @xylem_reqchan_close_receiver(ptr {aStr})" st)
  | .cancelNew =>
    let (h, st) := freshReg "canh" st
    let (w, st) := freshReg "canw" st
    let st := emitLine s!"  {h} = call i64 @xylem_cancel_new()" st
    let st := emitLine s!"  {w} = insertvalue \{ i64 } undef, i64 {h}, 0" st
    .ok (emitMakePair "{ i64 }" w "{ i64 }" w st)
  | .cancelCloneToken =>
    let (raw, st) := freshReg "canraw" st
    let (h, st) := freshReg "cancl" st
    let (w, st) := freshReg "canclw" st
    let st := emitLine s!"  {raw} = extractvalue \{ i64 } {aStr}, 0" st
    let st := emitLine s!"  {h} = call i64 @xylem_cancel_clone_token(i64 {raw})" st
    let st := emitLine s!"  {w} = insertvalue \{ i64 } undef, i64 {h}, 0" st
    .ok (w, st)
  | .cancelTrigger =>
    let (raw, st) := freshReg "canraw" st
    let st := emitLine s!"  {raw} = extractvalue \{ i64 } {aStr}, 0" st
    .ok ("0", emitLine s!"  call void @xylem_cancel_trigger(i64 {raw})" st)
  | .cancelCloseTrigger =>
    let (raw, st) := freshReg "canraw" st
    let st := emitLine s!"  {raw} = extractvalue \{ i64 } {aStr}, 0" st
    .ok ("0", emitLine s!"  call void @xylem_cancel_close_trigger(i64 {raw})" st)
  | .cancelIsCancelled =>
    let (raw, st) := freshReg "canraw" st
    let (b, st) := freshReg "canis" st
    let st := emitLine s!"  {raw} = extractvalue \{ i64 } {aStr}, 0" st
    .ok (b, emitLine s!"  {b} = call zeroext i1 @xylem_cancel_is_cancelled(i64 {raw})" st)
  | .cancelCloseToken =>
    let (raw, st) := freshReg "canraw" st
    let st := emitLine s!"  {raw} = extractvalue \{ i64 } {aStr}, 0" st
    .ok ("0", emitLine s!"  call void @xylem_cancel_close_token(i64 {raw})" st)
  | .crashSnapOpen => do
    let resName <- match resTy with | .adt n => .ok n | _ => .error "unexpected return type for CrashSnapshot.open"
    let resLlvm <- llvmTyChecked prog (.adt resName)
    let (errSlot, st) := emitEntryAlloca "csoerrp" "i64" st
    let (h, st) := freshReg "csoh" st
    let (errVal, st) := freshReg "csoerr" st
    let (isOk, st) := freshReg "csook" st
    let (okLbl, st) := freshLbl "cso_ok" st
    let (errLbl, st) := freshLbl "cso_err" st
    let (mergeLbl, st) := freshLbl "cso_merge" st
    let st := emitLine s!"  {h} = call i64 @xylem_crash_snap_open(ptr {aStr}, ptr {errSlot})" st
    let st := emitLine s!"  {errVal} = load i64, ptr {errSlot}" st
    let st := emitLine s!"  {isOk} = icmp eq i64 {errVal}, 0" st
    let st := emitLine s!"  br i1 {isOk}, label %{okLbl}, label %{errLbl}" st
    let st := emitLabel okLbl st
    let (w, st) := freshReg "csow" st
    let st := emitLine s!"  {w} = insertvalue \{ i64 } undef, i64 {h}, 0" st
    let (okVal, st) <- emitMakeCtor prog resName 1 [("{ i64 }", w)] st
    let okEnd := st.currentBlock
    let st := emitLine s!"  br label %{mergeLbl}" st
    let st := emitLabel errLbl st
    let (ioTy, ioVal, st) <- emitIoErrorFromCode prog errVal st
    let (errValR, st) <- emitMakeCtor prog resName 0 [(ioTy, ioVal)] st
    let errEnd := st.currentBlock
    let st := emitLine s!"  br label %{mergeLbl}" st
    let st := emitLabel mergeLbl st
    let (phiR, st) := freshReg "csophi" st
    let st := emitLine s!"  {phiR} = phi {resLlvm} [ {okVal}, %{okEnd} ], [ {errValR}, %{errEnd} ]" st
    .ok (phiR, st)
  | .crashSnapClose =>
    let (raw, st) := freshReg "cscraw" st
    let st := emitLine s!"  {raw} = extractvalue \{ i64 } {aStr}, 0" st
    .ok ("0", emitLine s!"  call void @xylem_crash_snap_close(i64 {raw})" st)
  | .signalInstallInterrupt =>
    .ok ("0", emitLine "  call void @xylem_signal_install_interrupt()" st)
  | .signalWasInterrupted =>
    let (r, st) := freshReg "sigw" st
    .ok (r, emitLine s!"  {r} = call zeroext i1 @xylem_signal_was_interrupted()" st)
  | .signalClearInterrupt =>
    .ok ("0", emitLine "  call void @xylem_signal_clear_interrupt()" st)
  | .osRandomBytes => do
    let resName <- match resTy with | .adt n => .ok n | _ => .error "unexpected return type for Os.randomBytes"
    let (errSlot, st) := emitEntryAlloca "rberrp" "i64" st
    let (arrPtr, st) := freshReg "rbarr" st
    let (errVal, st) := freshReg "rberr" st
    let st := emitLine s!"  {arrPtr} = call ptr @xylem_os_random_bytes(i64 {aStr}, ptr {errSlot})" st
    let st := emitLine s!"  {errVal} = load i64, ptr {errSlot}" st
    emitResultPtrNonNull prog resName arrPtr errVal true st
  | .consoleReadLine => do
    let resName <- match resTy with | .tuple [_, .adt n] => .ok n | _ => .error "unexpected return type for Console.readLine"
    let resLlvm <- llvmTyChecked prog (.adt resName)
    let (errSlot, st) := emitEntryAlloca "rlerrp" "i64" st
    let (sPtr, st) := freshReg "rlstr" st
    let (errVal, st) := freshReg "rlerr" st
    let st := emitLine s!"  {sPtr} = call ptr @xylem_console_read_line(ptr {errSlot})" st
    let st := emitLine s!"  {errVal} = load i64, ptr {errSlot}" st
    let (resVal, st) <- emitResultPtrNonNull prog resName sPtr errVal true st
    .ok (emitMakePair "i8" aStr resLlvm resVal st)
  | .fileOpenWrite => do
    let resName <- match resTy with | .adt n => .ok n | _ => .error "unexpected return type for File.openWrite"
    let (errSlot, st) := emitEntryAlloca "ferrp" "i64" st
    let (fp, st) := freshReg "fp" st
    let (errVal, st) := freshReg "ferr" st
    let st := emitLine s!"  {fp} = call ptr @xylem_file_open_write(ptr {aStr}, ptr {errSlot})" st
    let st := emitLine s!"  {errVal} = load i64, ptr {errSlot}" st
    emitResultPtrFromOutErr prog resName fp errVal false true st
  | .fileOpenAppend => do
    let resName <- match resTy with | .adt n => .ok n | _ => .error "unexpected return type for File.openAppend"
    let (errSlot, st) := emitEntryAlloca "faerrp" "i64" st
    let (fp, st) := freshReg "fap" st
    let (errVal, st) := freshReg "faerr" st
    let st := emitLine s!"  {fp} = call ptr @xylem_file_open_append(ptr {aStr}, ptr {errSlot})" st
    let st := emitLine s!"  {errVal} = load i64, ptr {errSlot}" st
    emitResultPtrFromOutErr prog resName fp errVal false true st
  | .fileOpenRead => do
    let resName <- match resTy with | .adt n => .ok n | _ => .error "unexpected return type for File.openRead"
    let (errSlot, st) := emitEntryAlloca "ferrp" "i64" st
    let (fp, st) := freshReg "fp" st
    let (errVal, st) := freshReg "ferr" st
    let st := emitLine s!"  {fp} = call ptr @xylem_file_open_read(ptr {aStr}, ptr {errSlot})" st
    let st := emitLine s!"  {errVal} = load i64, ptr {errSlot}" st
    emitResultPtrFromOutErr prog resName fp errVal false true st
  | .fileReadAll => do
    let resName <- match resTy with | .tuple [_, .adt n] => .ok n | _ => .error "unexpected return type for File.readAll"
    let resLlvm <- llvmTyChecked prog (.adt resName)
    let (errSlot, st) := emitEntryAlloca "rerrp" "i64" st
    let (sPtr, st) := freshReg "rstr" st
    let (errVal, st) := freshReg "rerr" st
    let st := emitLine s!"  {sPtr} = call ptr @xylem_file_read_all(ptr {aStr}, ptr {errSlot})" st
    let st := emitLine s!"  {errVal} = load i64, ptr {errSlot}" st
    let (resVal, st) <- emitResultPtrNonNull prog resName sPtr errVal true st
    .ok (emitMakePair "ptr" aStr resLlvm resVal st)
  | .fileReadBytes => do
    let resName <- match resTy with | .tuple [_, .adt n] => .ok n | _ => .error "unexpected return type for File.readBytes"
    let resLlvm <- llvmTyChecked prog (.adt resName)
    let (errSlot, st) := emitEntryAlloca "rberrp" "i64" st
    let (arrPtr, st) := freshReg "rbarr" st
    let (errVal, st) := freshReg "rberr" st
    let st := emitLine s!"  {arrPtr} = call ptr @xylem_file_read_bytes(ptr {aStr}, ptr {errSlot})" st
    let st := emitLine s!"  {errVal} = load i64, ptr {errSlot}" st
    let (resVal, st) <- emitResultPtrNonNull prog resName arrPtr errVal true st
    .ok (emitMakePair "ptr" aStr resLlvm resVal st)
  | .fileClose => do
    let resName <- match resTy with | .adt n => .ok n | _ => .error "unexpected return type for File.close"
    let (errVal, st) := freshReg "cerr" st
    let st := emitLine s!"  {errVal} = call i64 @xylem_file_close(ptr {aStr})" st
    emitResultUnitFromErr prog resName errVal true st
  | .fileExists =>
    let (r, st) := freshReg "fex" st
    .ok (r, emitLine s!"  {r} = call zeroext i1 @xylem_file_exists(ptr {aStr})" st)
  | .fileRemove => do
    let resName <- match resTy with | .adt n => .ok n | _ => .error "unexpected return type for File.remove"
    let (errVal, st) := freshReg "rmerr" st
    let st := emitLine s!"  {errVal} = call i64 @xylem_file_remove(ptr {aStr})" st
    emitResultUnitFromErr prog resName errVal true st
  | .fileSync => do
    let resName <- match resTy with | .tuple [_, .adt n] => .ok n | _ => .error "unexpected return type for File.sync"
    let resLlvm <- llvmTyChecked prog (.adt resName)
    let (errVal, st) := freshReg "fsyerr" st
    let st := emitLine s!"  {errVal} = call i64 @xylem_file_sync(ptr {aStr})" st
    let (resVal, st) <- emitResultUnitFromErr prog resName errVal true st
    .ok (emitMakePair "ptr" aStr resLlvm resVal st)
  | .fileSize => do
    let resName <- match resTy with | .adt n => .ok n | _ => .error "unexpected return type for File.size"
    let resLlvm <- llvmTyChecked prog (.adt resName)
    let (szSlot, st) := emitEntryAlloca "fszslot" "i64" st
    let (errVal, st) := freshReg "fszerr" st
    let (isOk, st) := freshReg "fszok" st
    let (okLbl, st) := freshLbl "fsz_ok" st
    let (errLbl, st) := freshLbl "fsz_err" st
    let (mergeLbl, st) := freshLbl "fsz_merge" st
    let st := emitLine s!"  {errVal} = call i64 @xylem_file_size(ptr {aStr}, ptr {szSlot})" st
    let st := emitLine s!"  {isOk} = icmp eq i64 {errVal}, 0" st
    let st := emitLine s!"  br i1 {isOk}, label %{okLbl}, label %{errLbl}" st
    let st := emitLabel okLbl st
    let (szVal, st) := freshReg "fszv" st
    let st := emitLine s!"  {szVal} = load i64, ptr {szSlot}" st
    let (okVal, st) <- emitMakeCtor prog resName 1 [("i64", szVal)] st
    let okEnd := st.currentBlock
    let st := emitLine s!"  br label %{mergeLbl}" st
    let st := emitLabel errLbl st
    let (ioTy, ioVal, st) <- emitIoErrorFromCode prog errVal st
    let (errValR, st) <- emitMakeCtor prog resName 0 [(ioTy, ioVal)] st
    let errEnd := st.currentBlock
    let st := emitLine s!"  br label %{mergeLbl}" st
    let st := emitLabel mergeLbl st
    let (phiR, st) := freshReg "fszphi" st
    let st := emitLine s!"  {phiR} = phi {resLlvm} [ {okVal}, %{okEnd} ], [ {errValR}, %{errEnd} ]" st
    .ok (phiR, st)
  | .fileLock => do
    let resName <- match resTy with | .tuple [_, .adt n] => .ok n | _ => .error "unexpected return type for File.lock"
    let resLlvm <- llvmTyChecked prog (.adt resName)
    let (errVal, st) := freshReg "flkerr" st
    let st := emitLine s!"  {errVal} = call i64 @xylem_file_lock(ptr {aStr})" st
    let (resVal, st) <- emitResultUnitFromErr prog resName errVal true st
    .ok (emitMakePair "ptr" aStr resLlvm resVal st)
  | .fileUnlock => do
    let resName <- match resTy with | .tuple [_, .adt n] => .ok n | _ => .error "unexpected return type for File.unlock"
    let resLlvm <- llvmTyChecked prog (.adt resName)
    let (errVal, st) := freshReg "fulkerr" st
    let st := emitLine s!"  {errVal} = call i64 @xylem_file_unlock(ptr {aStr})" st
    let (resVal, st) <- emitResultUnitFromErr prog resName errVal true st
    .ok (emitMakePair "ptr" aStr resLlvm resVal st)
  | .dirList => do
    let resName <- match resTy with | .adt n => .ok n | _ => .error "unexpected return type for Dir.list"
    let (errSlot, st) := emitEntryAlloca "dlerrp" "i64" st
    let (arrPtr, st) := freshReg "dlarr" st
    let (errVal, st) := freshReg "dlerr" st
    let st := emitLine s!"  {arrPtr} = call ptr @xylem_dir_list(ptr {aStr}, ptr {errSlot})" st
    let st := emitLine s!"  {errVal} = load i64, ptr {errSlot}" st
    emitResultPtrNonNull prog resName arrPtr errVal true st
  | .dirCreateAll => do
    let resName <- match resTy with | .adt n => .ok n | _ => .error "unexpected return type for Dir.createAll"
    let (errVal, st) := freshReg "dcerr" st
    let st := emitLine s!"  {errVal} = call i64 @xylem_dir_create_all(ptr {aStr})" st
    emitResultUnitFromErr prog resName errVal true st
  | .dirRemoveAll => do
    let resName <- match resTy with | .adt n => .ok n | _ => .error "unexpected return type for Dir.removeAll"
    let (errVal, st) := freshReg "drerr" st
    let st := emitLine s!"  {errVal} = call i64 @xylem_dir_remove_all(ptr {aStr})" st
    emitResultUnitFromErr prog resName errVal true st
  | .processArgs => do
    let resName <- match resTy with | .adt n => .ok n | _ => .error "unexpected return type for Process.args"
    let (errSlot, st) := emitEntryAlloca "paerrp" "i64" st
    let (arrPtr, st) := freshReg "paarr" st
    let (errVal, st) := freshReg "paerr" st
    let st := emitLine s!"  {arrPtr} = call ptr @xylem_process_args(ptr {errSlot})" st
    let st := emitLine s!"  {errVal} = load i64, ptr {errSlot}" st
    emitResultPtrNonNull prog resName arrPtr errVal true st
  | .envGet => do
    let resName <- match resTy with | .adt n => .ok n | _ => .error "unexpected return type for Env.get"
    let resLlvm <- llvmTyChecked prog (.adt resName)
    let mbName <-
      match prog.adts.find? (fun a => a.monoName == resName) with
      | some madt =>
        match madt.ctors.find? (fun c => c.tag == 1) with
        | some okCtor =>
          match okCtor.fields with
          | [.adt mn] => .ok mn
          | _ => .error "unexpected Ok payload type for Env.get"
        | none => .error "missing Ok ctor for Env.get"
      | none => .error s!"unknown Result ADT `{resName}` for Env.get"
    let mbLlvm <- llvmTyChecked prog (.adt mbName)
    let (foundSlot, st) := emitEntryAlloca "efndp" "i8" st
    let (errSlot, st) := emitEntryAlloca "eerrp" "i64" st
    let (sPtr, st) := freshReg "estr" st
    let (foundB, st) := freshReg "efnd" st
    let (errVal, st) := freshReg "eerr" st
    let (isOk, st) := freshReg "eok" st
    let (okLbl, st) := freshLbl "env_ok" st
    let (errLbl, st) := freshLbl "env_err" st
    let (mergeLbl, st) := freshLbl "env_merge" st
    let st := emitLine s!"  {sPtr} = call ptr @xylem_env_get(ptr {aStr}, ptr {foundSlot}, ptr {errSlot})" st
    let st := emitLine s!"  {errVal} = load i64, ptr {errSlot}" st
    let st := emitLine s!"  {isOk} = icmp eq i64 {errVal}, 0" st
    let st := emitLine s!"  br i1 {isOk}, label %{okLbl}, label %{errLbl}" st
    let st := emitLabel okLbl st
    let st := emitLine s!"  {foundB} = load i8, ptr {foundSlot}" st
    let (hasVal, st) := freshReg "ehas" st
    let (sSlot, st) := emitEntryAlloca "esslot" "ptr" st
    let st := emitLine s!"  store ptr {sPtr}, ptr {sSlot}" st
    let st := emitLine s!"  {hasVal} = icmp ne i8 {foundB}, 0" st
    let (mbVal, st) <- emitMaybeFromBoolSlot prog mbName hasVal sSlot "ptr" st
    let (okVal, st) <- emitMakeCtor prog resName 1 [(mbLlvm, mbVal)] st
    let okEnd := st.currentBlock
    let st := emitLine s!"  br label %{mergeLbl}" st
    let st := emitLabel errLbl st
    let (ioTy, ioVal, st) <- emitIoErrorFromCode prog errVal st
    let (errValR, st) <- emitMakeCtor prog resName 0 [(ioTy, ioVal)] st
    let errEnd := st.currentBlock
    let st := emitLine s!"  br label %{mergeLbl}" st
    let st := emitLabel mergeLbl st
    let (phiR, st) := freshReg "envphi" st
    let st := emitLine s!"  {phiR} = phi {resLlvm} [ {okVal}, %{okEnd} ], [ {errValR}, %{errEnd} ]" st
    .ok (phiR, st)
  | .timeNowMs =>
    let (r, st) := freshReg "tms" st
    .ok (r, emitLine s!"  {r} = call i64 @xylem_time_now_ms()" st)
  | .timeMonotonicMs =>
    let (r, st) := freshReg "tmms" st
    .ok (r, emitLine s!"  {r} = call i64 @xylem_time_monotonic_ms()" st)
  | .timeMonotonicNs =>
    let (r, st) := freshReg "tmns" st
    .ok (r, emitLine s!"  {r} = call i64 @xylem_time_monotonic_ns()" st)
  | .timeSleepMs =>
    .ok ("0", emitLine s!"  call void @xylem_time_sleep_ms(i64 {aStr})" st)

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
  | .float32Add =>
    let (r, st) := freshReg "f32add" st
    .ok (emitCheckFiniteF32 r (emitLine s!"  {r} = fadd float {lhs}, {rhs}" st))
  | .float32Sub =>
    let (r, st) := freshReg "f32sub" st
    .ok (emitCheckFiniteF32 r (emitLine s!"  {r} = fsub float {lhs}, {rhs}" st))
  | .float32Mul =>
    let (r, st) := freshReg "f32mul" st
    .ok (emitCheckFiniteF32 r (emitLine s!"  {r} = fmul float {lhs}, {rhs}" st))
  | .float32Div =>
    let (r, st) := freshReg "f32div" st
    .ok (emitCheckFiniteF32 r (emitLine s!"  {r} = fdiv float {lhs}, {rhs}" st))
  | .float32Lt =>
    let (r, st) := freshReg "f32cmp" st
    .ok (r, emitLine s!"  {r} = fcmp olt float {lhs}, {rhs}" st)
  | .float32Le =>
    let (r, st) := freshReg "f32cmp" st
    .ok (r, emitLine s!"  {r} = fcmp ole float {lhs}, {rhs}" st)
  | .float32Gt =>
    let (r, st) := freshReg "f32cmp" st
    .ok (r, emitLine s!"  {r} = fcmp ogt float {lhs}, {rhs}" st)
  | .float32Ge =>
    let (r, st) := freshReg "f32cmp" st
    .ok (r, emitLine s!"  {r} = fcmp oge float {lhs}, {rhs}" st)
  | .float32Eq =>
    let (r, st) := freshReg "f32cmp" st
    .ok (r, emitLine s!"  {r} = fcmp oeq float {lhs}, {rhs}" st)
  | .float32Neq =>
    let (r, st) := freshReg "f32cmp" st
    .ok (r, emitLine s!"  {r} = fcmp one float {lhs}, {rhs}" st)
  | .float32Compare =>
    let (ltR, st) := freshReg "f32lt" st
    let (eqR, st) := freshReg "f32eq" st
    let st := emitLine s!"  {ltR} = fcmp olt float {lhs}, {rhs}" st
    let st := emitLine s!"  {eqR} = fcmp oeq float {lhs}, {rhs}" st
    .ok (emitOrderingFromPreds ltR eqR st)
  | .floatMathBin isF32 mop =>
    let ft := if isF32 then "float" else "double"
    let chk := if isF32 then emitCheckFiniteF32 else emitCheckFinite
    match mop with
    | .min =>
      let (cmp, st) := freshReg "fminc" st
      let (r, st) := freshReg "fmin" st
      let st := emitLine s!"  {cmp} = fcmp ole {ft} {lhs}, {rhs}" st
      let st := emitLine s!"  {r} = select i1 {cmp}, {ft} {lhs}, {ft} {rhs}" st
      .ok (chk r st)
    | .max =>
      let (cmp, st) := freshReg "fmaxc" st
      let (r, st) := freshReg "fmax" st
      let st := emitLine s!"  {cmp} = fcmp oge {ft} {lhs}, {rhs}" st
      let st := emitLine s!"  {r} = select i1 {cmp}, {ft} {lhs}, {ft} {rhs}" st
      .ok (chk r st)
    | .atan2 =>
      let cfn := if isF32 then "@xylem_f32_atan2" else "@xylem_f64_atan2"
      let (r, st) := freshReg "atan2" st
      let st := emitLine s!"  {r} = call {ft} {cfn}({ft} {lhs}, {ft} {rhs})" st
      .ok (chk r st)
    | .pow =>
      let cfn := if isF32 then "@xylem_f32_pow" else "@xylem_f64_pow"
      let (r, st) := freshReg "fpow" st
      let st := emitLine s!"  {r} = call {ft} {cfn}({ft} {lhs}, {ft} {rhs})" st
      .ok (chk r st)
  | .fixedAdd w =>
    let tyStr := intWidthLlvm w
    let pfx := if intWidthSigned w then "s" else "u"
    .ok (emitOverflowBin s!"llvm.{pfx}add.with.overflow.{tyStr}" tyStr (intWidthTrapStr w) lhs rhs st)
  | .fixedSub w =>
    let tyStr := intWidthLlvm w
    let pfx := if intWidthSigned w then "s" else "u"
    .ok (emitOverflowBin s!"llvm.{pfx}sub.with.overflow.{tyStr}" tyStr (intWidthTrapStr w) lhs rhs st)
  | .fixedMul w =>
    let tyStr := intWidthLlvm w
    let pfx := if intWidthSigned w then "s" else "u"
    .ok (emitOverflowBin s!"llvm.{pfx}mul.with.overflow.{tyStr}" tyStr (intWidthTrapStr w) lhs rhs st)
  | .fixedDiv w =>
    match w with
    | .i64 => .ok (emitEuclidDivMod false lhs rhs st)
    | .i32 => .ok (emitEuclidDivModI32 false lhs rhs st)
    | .u32 | .u64 | .u8 => .ok (emitUnsignedDivMod false (intWidthLlvm w) lhs rhs st)
  | .fixedMod w =>
    match w with
    | .i64 => .ok (emitEuclidDivMod true lhs rhs st)
    | .i32 => .ok (emitEuclidDivModI32 true lhs rhs st)
    | .u32 | .u64 | .u8 => .ok (emitUnsignedDivMod true (intWidthLlvm w) lhs rhs st)
  | .int32Quot =>
    let st := emitDivModGuardI32 lhs rhs st
    let (r, st) := freshReg "quot32" st
    .ok (r, emitLine s!"  {r} = sdiv i32 {lhs}, {rhs}" st)
  | .int32Rem =>
    let st := emitDivModGuardI32 lhs rhs st
    let (r, st) := freshReg "rem32" st
    .ok (r, emitLine s!"  {r} = srem i32 {lhs}, {rhs}" st)
  | .fixedEq w =>
    let (r, st) := freshReg "feq" st
    .ok (r, emitLine s!"  {r} = icmp eq {intWidthLlvm w} {lhs}, {rhs}" st)
  | .fixedNeq w =>
    let (r, st) := freshReg "fne" st
    .ok (r, emitLine s!"  {r} = icmp ne {intWidthLlvm w} {lhs}, {rhs}" st)
  | .fixedLt w =>
    let pred := if intWidthSigned w then "slt" else "ult"
    let (r, st) := freshReg "flt" st
    .ok (r, emitLine s!"  {r} = icmp {pred} {intWidthLlvm w} {lhs}, {rhs}" st)
  | .fixedLe w =>
    let pred := if intWidthSigned w then "sle" else "ule"
    let (r, st) := freshReg "fle" st
    .ok (r, emitLine s!"  {r} = icmp {pred} {intWidthLlvm w} {lhs}, {rhs}" st)
  | .fixedGt w =>
    let pred := if intWidthSigned w then "sgt" else "ugt"
    let (r, st) := freshReg "fgt" st
    .ok (r, emitLine s!"  {r} = icmp {pred} {intWidthLlvm w} {lhs}, {rhs}" st)
  | .fixedGe w =>
    let pred := if intWidthSigned w then "sge" else "uge"
    let (r, st) := freshReg "fge" st
    .ok (r, emitLine s!"  {r} = icmp {pred} {intWidthLlvm w} {lhs}, {rhs}" st)
  | .fixedCompare w =>
    let tyStr := intWidthLlvm w
    let ltPred := if intWidthSigned w then "slt" else "ult"
    let (ltR, st) := freshReg "fclt" st
    let (eqR, st) := freshReg "fceq" st
    let st := emitLine s!"  {ltR} = icmp {ltPred} {tyStr} {lhs}, {rhs}" st
    let st := emitLine s!"  {eqR} = icmp eq {tyStr} {lhs}, {rhs}" st
    .ok (emitOrderingFromPreds ltR eqR st)
  | .intWrapAdd w =>
    let (r, st) := freshReg "wadd" st
    .ok (r, emitLine s!"  {r} = add {intWidthLlvm w} {lhs}, {rhs}" st)
  | .intWrapSub w =>
    let (r, st) := freshReg "wsub" st
    .ok (r, emitLine s!"  {r} = sub {intWidthLlvm w} {lhs}, {rhs}" st)
  | .intWrapMul w =>
    let (r, st) := freshReg "wmul" st
    .ok (r, emitLine s!"  {r} = mul {intWidthLlvm w} {lhs}, {rhs}" st)
  | .intBitAnd w =>
    let (r, st) := freshReg "band" st
    .ok (r, emitLine s!"  {r} = and {intWidthLlvm w} {lhs}, {rhs}" st)
  | .intBitOr w =>
    let (r, st) := freshReg "bor" st
    .ok (r, emitLine s!"  {r} = or {intWidthLlvm w} {lhs}, {rhs}" st)
  | .intBitXor w =>
    let (r, st) := freshReg "bxor" st
    .ok (r, emitLine s!"  {r} = xor {intWidthLlvm w} {lhs}, {rhs}" st)
  | .intShl w | .intLshr w | .intAshr w | .intRotl w | .intRotr w =>
    let tyStr := intWidthLlvm w
    let bw := w.bitWidth
    let (negR, st) := freshReg "shneg" st
    let (hiR, st) := freshReg "shhi" st
    let (badR, st) := freshReg "shbad" st
    let (trapLbl, st) := freshLbl "trap_shift" st
    let (okLbl, st) := freshLbl "sh_ok" st
    let st := emitLine s!"  {negR} = icmp slt i64 {rhs}, 0" st
    let st := emitLine s!"  {hiR} = icmp sge i64 {rhs}, {bw}" st
    let st := emitLine s!"  {badR} = or i1 {negR}, {hiR}" st
    let st := emitLine s!"  br i1 {badR}, label %{trapLbl}, label %{okLbl}" st
    let st := emitLabel trapLbl st
    let st := emitTrapBranch "@.str.trap.shift" st
    let st := emitLabel okLbl st
    let (cntStr, st) :=
      if tyStr == "i64" then (rhs, st)
      else
        let (tr, s1) := freshReg "shcnt" st
        (tr, emitLine s!"  {tr} = trunc i64 {rhs} to {tyStr}" s1)
    let (resR, st) := freshReg "shres" st
    let st :=
      match op with
      | .intShl _ => emitLine s!"  {resR} = shl {tyStr} {lhs}, {cntStr}" st
      | .intLshr _ => emitLine s!"  {resR} = lshr {tyStr} {lhs}, {cntStr}" st
      | .intAshr _ => emitLine s!"  {resR} = ashr {tyStr} {lhs}, {cntStr}" st
      | .intRotl _ => emitLine s!"  {resR} = call {tyStr} @llvm.fshl.{tyStr}({tyStr} {lhs}, {tyStr} {lhs}, {tyStr} {cntStr})" st
      | _ => emitLine s!"  {resR} = call {tyStr} @llvm.fshr.{tyStr}({tyStr} {lhs}, {tyStr} {lhs}, {tyStr} {cntStr})" st
    .ok (resR, st)
  | .vecAdd dim =>
    let vty := vecLlvmTy dim
    let (r, st) := freshReg "vadd" st
    .ok (emitCheckFiniteVec dim r (emitLine s!"  {r} = fadd {vty} {lhs}, {rhs}" st))
  | .vecSub dim =>
    let vty := vecLlvmTy dim
    let (r, st) := freshReg "vsub" st
    .ok (emitCheckFiniteVec dim r (emitLine s!"  {r} = fsub {vty} {lhs}, {rhs}" st))
  | .vecMul dim =>
    let vty := vecLlvmTy dim
    let (r, st) := freshReg "vmul" st
    .ok (emitCheckFiniteVec dim r (emitLine s!"  {r} = fmul {vty} {lhs}, {rhs}" st))
  | .vecDiv dim =>
    let vty := vecLlvmTy dim
    let (r, st) := freshReg "vdiv" st
    .ok (emitCheckFiniteVec dim r (emitLine s!"  {r} = fdiv {vty} {lhs}, {rhs}" st))
  | .vecEq dim =>
    let vty := vecLlvmTy dim
    let (cmpV, st) := freshReg "veqc" st
    let st := emitLine s!"  {cmpV} = fcmp oeq {vty} {lhs}, {rhs}" st
    let (allEq, st) :=
      (List.range dim).foldl
        (fun (acc : Option String × EmitState) k =>
          let (prev?, s) := acc
          let (el, s) := freshReg "veqe" s
          let s := emitLine s!"  {el} = extractelement <{dim} x i1> {cmpV}, i32 {k}" s
          match prev? with
          | none => (some el, s)
          | some p =>
            let (comb, s) := freshReg "veqa" s
            (some comb, emitLine s!"  {comb} = and i1 {p}, {el}" s))
        (none, st)
    .ok (allEq.getD "true", st)
  | .vecNeq dim =>
    let vty := vecLlvmTy dim
    let (cmpV, st) := freshReg "vnec" st
    let st := emitLine s!"  {cmpV} = fcmp oeq {vty} {lhs}, {rhs}" st
    let (allEq, st) :=
      (List.range dim).foldl
        (fun (acc : Option String × EmitState) k =>
          let (prev?, s) := acc
          let (el, s) := freshReg "vnee" s
          let s := emitLine s!"  {el} = extractelement <{dim} x i1> {cmpV}, i32 {k}" s
          match prev? with
          | none => (some el, s)
          | some p =>
            let (comb, s) := freshReg "vnea" s
            (some comb, emitLine s!"  {comb} = and i1 {p}, {el}" s))
        (none, st)
    let (r, st) := freshReg "vne" st
    .ok (r, emitLine s!"  {r} = xor i1 {allEq.getD "true"}, true" st)
  | .vecScale dim =>
    let vty := vecLlvmTy dim
    let (sp0, st) := freshReg "vsp0" st
    let (sp, st) := freshReg "vsp" st
    let (r, st) := freshReg "vscl" st
    let st := emitLine s!"  {sp0} = insertelement {vty} undef, float {rhs}, i32 0" st
    let st := emitLine s!"  {sp} = shufflevector {vty} {sp0}, {vty} poison, <{dim} x i32> zeroinitializer" st
    let st := emitLine s!"  {r} = fmul {vty} {lhs}, {sp}" st
    .ok (emitCheckFiniteVec dim r st)
  | .vecDot dim =>
    let vty := vecLlvmTy dim
    let (pr, st) := freshReg "vdp" st
    let st := emitLine s!"  {pr} = fmul {vty} {lhs}, {rhs}" st
    let (sumR, st) :=
      (List.range dim).foldl
        (fun (acc : Option String × EmitState) k =>
          let (prev?, s) := acc
          let (el, s) := freshReg "vde" s
          let s := emitLine s!"  {el} = extractelement {vty} {pr}, i32 {k}" s
          match prev? with
          | none => (some el, s)
          | some p =>
            let (sm, s) := freshReg "vds" s
            (some sm, emitLine s!"  {sm} = fadd float {p}, {el}" s))
        (none, st)
    .ok (emitCheckFiniteF32 (sumR.getD "0x0000000000000000") st)
  | .vec3Cross =>
    let (x1, st) := freshReg "cx1" st
    let (y1, st) := freshReg "cy1" st
    let (z1, st) := freshReg "cz1" st
    let (x2, st) := freshReg "cx2" st
    let (y2, st) := freshReg "cy2" st
    let (z2, st) := freshReg "cz2" st
    let (m1, st) := freshReg "cm1" st
    let (m2, st) := freshReg "cm2" st
    let (rx, st) := freshReg "crx" st
    let (m3, st) := freshReg "cm3" st
    let (m4, st) := freshReg "cm4" st
    let (ry, st) := freshReg "cry" st
    let (m5, st) := freshReg "cm5" st
    let (m6, st) := freshReg "cm6" st
    let (rz, st) := freshReg "crz" st
    let (v0, st) := freshReg "cv0" st
    let (v1, st) := freshReg "cv1" st
    let (v2, st) := freshReg "cv2" st
    let st := emitLine s!"  {x1} = extractelement <3 x float> {lhs}, i32 0" st
    let st := emitLine s!"  {y1} = extractelement <3 x float> {lhs}, i32 1" st
    let st := emitLine s!"  {z1} = extractelement <3 x float> {lhs}, i32 2" st
    let st := emitLine s!"  {x2} = extractelement <3 x float> {rhs}, i32 0" st
    let st := emitLine s!"  {y2} = extractelement <3 x float> {rhs}, i32 1" st
    let st := emitLine s!"  {z2} = extractelement <3 x float> {rhs}, i32 2" st
    let st := emitLine s!"  {m1} = fmul float {y1}, {z2}" st
    let st := emitLine s!"  {m2} = fmul float {z1}, {y2}" st
    let st := emitLine s!"  {rx} = fsub float {m1}, {m2}" st
    let st := emitLine s!"  {m3} = fmul float {z1}, {x2}" st
    let st := emitLine s!"  {m4} = fmul float {x1}, {z2}" st
    let st := emitLine s!"  {ry} = fsub float {m3}, {m4}" st
    let st := emitLine s!"  {m5} = fmul float {x1}, {y2}" st
    let st := emitLine s!"  {m6} = fmul float {y1}, {x2}" st
    let st := emitLine s!"  {rz} = fsub float {m5}, {m6}" st
    let st := emitLine s!"  {v0} = insertelement <3 x float> undef, float {rx}, i32 0" st
    let st := emitLine s!"  {v1} = insertelement <3 x float> {v0}, float {ry}, i32 1" st
    let st := emitLine s!"  {v2} = insertelement <3 x float> {v1}, float {rz}, i32 2" st
    .ok (emitCheckFiniteVec 3 v2 st)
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
  | .eqArenaId | .eqGcId | .eqCompactSlotId =>
    let (r, st) := freshReg "ideq" st
    .ok (r, emitLine s!"  {r} = icmp eq i64 {lhs}, {rhs}" st)
  | .neqArenaId | .neqGcId | .neqCompactSlotId =>
    let (r, st) := freshReg "idne" st
    .ok (r, emitLine s!"  {r} = icmp ne i64 {lhs}, {rhs}" st)
  | .eqSlotId => .ok (emitEqSlotId false lhs rhs st)
  | .neqSlotId => .ok (emitEqSlotId true lhs rhs st)
  | .slotIdCompare =>
    let (u1, st) := freshReg "su1" st
    let (u2, st) := freshReg "su2" st
    let (g1, st) := freshReg "sg1" st
    let (g2, st) := freshReg "sg2" st
    let (i1, st) := freshReg "si1" st
    let (i2, st) := freshReg "si2" st
    let (uEq, st) := freshReg "sueq" st
    let (uLt, st) := freshReg "sult" st
    let (iEq, st) := freshReg "sieq" st
    let (iLt, st) := freshReg "silt" st
    let (gEq, st) := freshReg "sgeq" st
    let (gLt, st) := freshReg "sglt" st
    let (uiEq, st) := freshReg "suieq" st
    let (allEq, st) := freshReg "saeq" st
    let (igLt, st) := freshReg "siglt" st
    let (allLt, st) := freshReg "salt" st
    let st := emitLine s!"  {u1} = extractvalue \{ i64, i32, i32 } {lhs}, 0" st
    let st := emitLine s!"  {u2} = extractvalue \{ i64, i32, i32 } {rhs}, 0" st
    let st := emitLine s!"  {g1} = extractvalue \{ i64, i32, i32 } {lhs}, 1" st
    let st := emitLine s!"  {g2} = extractvalue \{ i64, i32, i32 } {rhs}, 1" st
    let st := emitLine s!"  {i1} = extractvalue \{ i64, i32, i32 } {lhs}, 2" st
    let st := emitLine s!"  {i2} = extractvalue \{ i64, i32, i32 } {rhs}, 2" st
    let st := emitLine s!"  {uEq} = icmp eq i64 {u1}, {u2}" st
    let st := emitLine s!"  {uLt} = icmp ult i64 {u1}, {u2}" st
    let st := emitLine s!"  {iEq} = icmp eq i32 {i1}, {i2}" st
    let st := emitLine s!"  {iLt} = icmp ult i32 {i1}, {i2}" st
    let st := emitLine s!"  {gEq} = icmp eq i32 {g1}, {g2}" st
    let st := emitLine s!"  {gLt} = icmp ult i32 {g1}, {g2}" st
    let st := emitLine s!"  {uiEq} = and i1 {uEq}, {iEq}" st
    let st := emitLine s!"  {allEq} = and i1 {uiEq}, {gEq}" st
    let st := emitLine s!"  {igLt} = select i1 {iEq}, i1 {gLt}, i1 {iLt}" st
    let st := emitLine s!"  {allLt} = select i1 {uEq}, i1 {igLt}, i1 {uLt}" st
    .ok (emitOrderingFromPreds allLt allEq st)
  | .compactSlotIdCompare =>
    -- Lexicographic compare on `(uid, idx, gen)` unpacked from `[16 uid | 24 gen | 24 idx]`
    let (u1, st) := freshReg "cu1" st
    let (u2, st) := freshReg "cu2" st
    let (i1, st) := freshReg "ci1" st
    let (i2, st) := freshReg "ci2" st
    let (gs1, st) := freshReg "cgs1" st
    let (gs2, st) := freshReg "cgs2" st
    let (g1, st) := freshReg "cg1" st
    let (g2, st) := freshReg "cg2" st
    let (uEq, st) := freshReg "cueq" st
    let (uLt, st) := freshReg "cult" st
    let (iEq, st) := freshReg "cieq" st
    let (iLt, st) := freshReg "cilt" st
    let (gEq, st) := freshReg "cgeq" st
    let (gLt, st) := freshReg "cglt" st
    let (uiEq, st) := freshReg "cuieq" st
    let (allEq, st) := freshReg "caeq" st
    let (igLt, st) := freshReg "ciglt" st
    let (allLt, st) := freshReg "calt" st
    let st := emitLine s!"  {u1} = lshr i64 {lhs}, 48" st
    let st := emitLine s!"  {u2} = lshr i64 {rhs}, 48" st
    let st := emitLine s!"  {i1} = and i64 {lhs}, 16777215" st
    let st := emitLine s!"  {i2} = and i64 {rhs}, 16777215" st
    let st := emitLine s!"  {gs1} = lshr i64 {lhs}, 24" st
    let st := emitLine s!"  {gs2} = lshr i64 {rhs}, 24" st
    let st := emitLine s!"  {g1} = and i64 {gs1}, 16777215" st
    let st := emitLine s!"  {g2} = and i64 {gs2}, 16777215" st
    let st := emitLine s!"  {uEq} = icmp eq i64 {u1}, {u2}" st
    let st := emitLine s!"  {uLt} = icmp ult i64 {u1}, {u2}" st
    let st := emitLine s!"  {iEq} = icmp eq i64 {i1}, {i2}" st
    let st := emitLine s!"  {iLt} = icmp ult i64 {i1}, {i2}" st
    let st := emitLine s!"  {gEq} = icmp eq i64 {g1}, {g2}" st
    let st := emitLine s!"  {gLt} = icmp ult i64 {g1}, {g2}" st
    let st := emitLine s!"  {uiEq} = and i1 {uEq}, {iEq}" st
    let st := emitLine s!"  {allEq} = and i1 {uiEq}, {gEq}" st
    let st := emitLine s!"  {igLt} = select i1 {iEq}, i1 {gLt}, i1 {iLt}" st
    let st := emitLine s!"  {allLt} = select i1 {uEq}, i1 {igLt}, i1 {uLt}" st
    .ok (emitOrderingFromPreds allLt allEq st)
  | .arenaIdCompare | .gcIdCompare =>
    let (ltR, st) := freshReg "hilt" st
    let (eqR, st) := freshReg "hieq" st
    let st := emitLine s!"  {ltR} = icmp ult i64 {lhs}, {rhs}" st
    let st := emitLine s!"  {eqR} = icmp eq i64 {lhs}, {rhs}" st
    .ok (emitOrderingFromPreds ltR eqR st)
  | .hashCombine =>
    .ok (emitHashMix lhs rhs st)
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
  | .stringAppendSlice =>
    let (sPtr, st) := freshReg "sasp" st
    let (sLen, st) := freshReg "sasl" st
    let (r, st) := freshReg "sas" st
    let st := emitLine s!"  {sPtr} = extractvalue \{ ptr, i64 } {rhs}, 0" st
    let st := emitLine s!"  {sLen} = extractvalue \{ ptr, i64 } {rhs}, 1" st
    .ok (r, emitLine s!"  {r} = call ptr @xylem_str_append_slice(ptr {lhs}, ptr {sPtr}, i64 {sLen})" st)
  | .stringPushChar =>
    let (r, st) := freshReg "spc" st
    .ok (r, emitLine s!"  {r} = call ptr @xylem_str_push_char(ptr {lhs}, i32 {rhs})" st)
  | .stringCompare =>
    let (r, st) := freshReg "scmp" st
    .ok (r, emitLine s!"  {r} = call i32 @xylem_str_cmp(ptr {lhs}, ptr {rhs})" st)
  | .stringByteAt =>
    let (r, st) := freshReg "sba" st
    .ok (r, emitLine s!"  {r} = call zeroext i8 @xylem_str_byte_at(ptr {lhs}, i64 {rhs})" st)
  | .arrayGet => do
    let elemLlvm <- llvmTyChecked prog resTy
    let (slot, st) := emitInlineArrSlotPtr lhs rhs elemLlvm st
    let (val, st) := freshReg "aget" st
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
  | .arrayAppendSlice => do
    let elemTy <- match resTy with | .array e => .ok e | _ => .error "unexpected return type for Array.appendSlice"
    let elemLlvm <- llvmTyChecked prog elemTy
    let (sPtr, st) := freshReg "asp" st
    let (sLen, st) := freshReg "asl" st
    let st := emitLine s!"  {sPtr} = extractvalue \{ ptr, i64 } {rhs}, 0" st
    let st := emitLine s!"  {sLen} = extractvalue \{ ptr, i64 } {rhs}, 1" st
    if !tyOwnsHeap prog elemTy then
      let (r, st) := freshReg "aas" st
      .ok (r, emitLine s!"  {r} = call ptr @xylem_arr_append_slice_raw(ptr {lhs}, ptr {sPtr}, i64 {sLen})" st)
    else
      let (oldLen, st) := freshReg "asold" st
      let st := emitLine s!"  {oldLen} = call i64 @xylem_arr_ensure_extra(ptr {lhs}, i64 {sLen})" st
      let (dstData, st) := emitArrDataPtrRaw lhs st
      let (loopLbl, st) := freshLbl "as_loop" st
      let (bodyLbl, st) := freshLbl "as_body" st
      let (doneLbl, st) := freshLbl "as_done" st
      let (iPhi, st) := freshReg "asi" st
      let (cond, st) := freshReg "asc" st
      let (srcSlot, st) := freshReg "ass" st
      let (valR, st) := freshReg "asv" st
      let (cln, st) := freshReg "ascln" st
      let (dstIdx, st) := freshReg "asdi" st
      let (dstSlot, st) := freshReg "asd" st
      let (nextI, st) := freshReg "asni" st
      let (newLen, st) := freshReg "asnl" st
      let preBlk := st.currentBlock
      let st := emitLine s!"  br label %{loopLbl}" st
      let st := emitLabel loopLbl st
      let st := emitLine s!"  {iPhi} = phi i64 [ 0, %{preBlk} ], [ {nextI}, %{bodyLbl} ]" st
      let st := emitLine s!"  {cond} = icmp slt i64 {iPhi}, {sLen}" st
      let st := emitLine s!"  br i1 {cond}, label %{bodyLbl}, label %{doneLbl}" st
      let st := emitLabel bodyLbl st
      let st := emitLine s!"  {srcSlot} = getelementptr inbounds {elemLlvm}, ptr {sPtr}, i64 {iPhi}" st
      let st := emitLine s!"  {valR} = load {elemLlvm}, ptr {srcSlot}" st
      let st := emitLine s!"  {cln} = call {elemLlvm} {llvmCloneName elemTy}({elemLlvm} {valR})" st
      let st := emitLine s!"  {dstIdx} = add nuw i64 {oldLen}, {iPhi}" st
      let st := emitLine s!"  {dstSlot} = getelementptr inbounds {elemLlvm}, ptr {dstData}, i64 {dstIdx}" st
      let st := emitLine s!"  store {elemLlvm} {cln}, ptr {dstSlot}" st
      let st := emitLine s!"  {nextI} = add nuw i64 {iPhi}, 1" st
      let st := emitLine s!"  br label %{loopLbl}" st
      let st := emitLabel doneLbl st
      let st := emitLine s!"  {newLen} = add nuw i64 {oldLen}, {sLen}" st
      let st := emitLine s!"  call void @xylem_arr_set_len(ptr {lhs}, i64 {newLen})" st
      .ok (lhs, st)
  | .arrayReplicate => do
    let elemTy := rhsTy.unborrow
    let elemLlvm <- llvmTyChecked prog elemTy
    let (isNeg, st) := freshReg "repneg" st
    let (trapLbl, st) := freshLbl "rep_trap" st
    let (okLbl, st) := freshLbl "rep_ok" st
    let (loopLbl, st) := freshLbl "rep_loop" st
    let (bodyLbl, st) := freshLbl "rep_body" st
    let (doneLbl, st) := freshLbl "rep_done" st
    let st := emitLine s!"  {isNeg} = icmp slt i64 {lhs}, 0" st
    let st := emitLine s!"  br i1 {isNeg}, label %{trapLbl}, label %{okLbl}" st
    let st := emitLabel trapLbl st
    let st := emitTrapBranch "@.str.trap.oob" st
    let st := emitLabel okLbl st
    let (esz, st) := emitSizeOf elemLlvm st
    let (arr, st) := freshReg "repa" st
    let st := emitLine s!"  {arr} = call ptr @xylem_arr_new_filled_zero(i64 {esz}, i64 {lhs})" st
    let (dstData, st) := emitArrDataPtrRaw arr st
    let preBlk := st.currentBlock
    let (iPhi, st) := freshReg "repi" st
    let (cond, st) := freshReg "repc" st
    let (dstSlot, st) := freshReg "repd" st
    let (nextI, st) := freshReg "repni" st
    let st := emitLine s!"  br label %{loopLbl}" st
    let st := emitLabel loopLbl st
    let st := emitLine s!"  {iPhi} = phi i64 [ 0, %{preBlk} ], [ {nextI}, %{bodyLbl} ]" st
    let st := emitLine s!"  {cond} = icmp slt i64 {iPhi}, {lhs}" st
    let st := emitLine s!"  br i1 {cond}, label %{bodyLbl}, label %{doneLbl}" st
    let st := emitLabel bodyLbl st
    let (elemVal, st) :=
      if tyOwnsHeap prog elemTy then
        let (cln, s1) := freshReg "repcln" st
        (cln, emitLine s!"  {cln} = call {elemLlvm} {llvmCloneName elemTy}({elemLlvm} {rhs})" s1)
      else (rhs, st)
    let st := emitLine s!"  {dstSlot} = getelementptr inbounds {elemLlvm}, ptr {dstData}, i64 {iPhi}" st
    let st := emitLine s!"  store {elemLlvm} {elemVal}, ptr {dstSlot}" st
    let st := emitLine s!"  {nextI} = add nuw i64 {iPhi}, 1" st
    let st := emitLine s!"  br label %{loopLbl}" st
    let st := emitLabel doneLbl st
    let st :=
      if tyOwnsHeap prog elemTy then
        emitLine s!"  call void {llvmDropName elemTy}({elemLlvm} {rhs})" st
      else st
    .ok (arr, st)
  | .sliceGet => do
    let elemLlvm <- llvmTyChecked prog resTy
    let (sPtr, st) := freshReg "sgp" st
    let (sLen, st) := freshReg "sgl" st
    let (lt0, st) := freshReg "sglt0" st
    let (geL, st) := freshReg "sgge" st
    let (oob, st) := freshReg "sgoob" st
    let (trapLbl, st) := freshLbl "sg_trap" st
    let (okLbl, st) := freshLbl "sg_ok" st
    let (slot, st) := freshReg "sgslot" st
    let (val, st) := freshReg "sgval" st
    let st := emitLine s!"  {sPtr} = extractvalue \{ ptr, i64 } {lhs}, 0" st
    let st := emitLine s!"  {sLen} = extractvalue \{ ptr, i64 } {lhs}, 1" st
    let st := emitLine s!"  {lt0} = icmp slt i64 {rhs}, 0" st
    let st := emitLine s!"  {geL} = icmp sge i64 {rhs}, {sLen}" st
    let st := emitLine s!"  {oob} = or i1 {lt0}, {geL}" st
    let st := emitLine s!"  br i1 {oob}, label %{trapLbl}, label %{okLbl}" st
    let st := emitLabel trapLbl st
    let st := emitTrapBranch "@.str.trap.oob" st
    let st := emitLabel okLbl st
    let st := emitLine s!"  {slot} = getelementptr inbounds {elemLlvm}, ptr {sPtr}, i64 {rhs}" st
    let st := emitLine s!"  {val} = load {elemLlvm}, ptr {slot}" st
    .ok (val, st)
  | .strSliceByteAt =>
    let (sPtr, st) := freshReg "ssbp" st
    let (sLen, st) := freshReg "ssbl" st
    let (lt0, st) := freshReg "ssblt0" st
    let (geL, st) := freshReg "ssbge" st
    let (oob, st) := freshReg "ssboob" st
    let (trapLbl, st) := freshLbl "ssb_trap" st
    let (okLbl, st) := freshLbl "ssb_ok" st
    let (slot, st) := freshReg "ssbslot" st
    let (val, st) := freshReg "ssbval" st
    let st := emitLine s!"  {sPtr} = extractvalue \{ ptr, i64 } {lhs}, 0" st
    let st := emitLine s!"  {sLen} = extractvalue \{ ptr, i64 } {lhs}, 1" st
    let st := emitLine s!"  {lt0} = icmp slt i64 {rhs}, 0" st
    let st := emitLine s!"  {geL} = icmp sge i64 {rhs}, {sLen}" st
    let st := emitLine s!"  {oob} = or i1 {lt0}, {geL}" st
    let st := emitLine s!"  br i1 {oob}, label %{trapLbl}, label %{okLbl}" st
    let st := emitLabel trapLbl st
    let st := emitTrapBranch "@.str.trap.oob" st
    let st := emitLabel okLbl st
    let st := emitLine s!"  {slot} = getelementptr inbounds i8, ptr {sPtr}, i64 {rhs}" st
    let st := emitLine s!"  {val} = load i8, ptr {slot}" st
    .ok (val, st)
  | .eqStrSlice =>
    let (p1, st) := freshReg "ssp1" st
    let (l1, st) := freshReg "ssl1" st
    let (p2, st) := freshReg "ssp2" st
    let (l2, st) := freshReg "ssl2" st
    let (r, st) := freshReg "sseq" st
    let st := emitLine s!"  {p1} = extractvalue \{ ptr, i64 } {lhs}, 0" st
    let st := emitLine s!"  {l1} = extractvalue \{ ptr, i64 } {lhs}, 1" st
    let st := emitLine s!"  {p2} = extractvalue \{ ptr, i64 } {rhs}, 0" st
    let st := emitLine s!"  {l2} = extractvalue \{ ptr, i64 } {rhs}, 1" st
    let st := emitLine s!"  {r} = call zeroext i1 @xylem_strslice_eq(ptr {p1}, i64 {l1}, ptr {p2}, i64 {l2})" st
    .ok (r, st)
  | .neqStrSlice =>
    let (p1, st) := freshReg "ssnp1" st
    let (l1, st) := freshReg "ssnl1" st
    let (p2, st) := freshReg "ssnp2" st
    let (l2, st) := freshReg "ssnl2" st
    let (eqR, st) := freshReg "ssneq0" st
    let (r, st) := freshReg "ssneq" st
    let st := emitLine s!"  {p1} = extractvalue \{ ptr, i64 } {lhs}, 0" st
    let st := emitLine s!"  {l1} = extractvalue \{ ptr, i64 } {lhs}, 1" st
    let st := emitLine s!"  {p2} = extractvalue \{ ptr, i64 } {rhs}, 0" st
    let st := emitLine s!"  {l2} = extractvalue \{ ptr, i64 } {rhs}, 1" st
    let st := emitLine s!"  {eqR} = call zeroext i1 @xylem_strslice_eq(ptr {p1}, i64 {l1}, ptr {p2}, i64 {l2})" st
    let st := emitLine s!"  {r} = xor i1 {eqR}, true" st
    .ok (r, st)
  | .strSliceCompare =>
    let (p1, st) := freshReg "sscp1" st
    let (l1, st) := freshReg "sscl1" st
    let (p2, st) := freshReg "sscp2" st
    let (l2, st) := freshReg "sscl2" st
    let (r, st) := freshReg "sscmp" st
    let st := emitLine s!"  {p1} = extractvalue \{ ptr, i64 } {lhs}, 0" st
    let st := emitLine s!"  {l1} = extractvalue \{ ptr, i64 } {lhs}, 1" st
    let st := emitLine s!"  {p2} = extractvalue \{ ptr, i64 } {rhs}, 0" st
    let st := emitLine s!"  {l2} = extractvalue \{ ptr, i64 } {rhs}, 1" st
    let st := emitLine s!"  {r} = call i32 @xylem_strslice_cmp(ptr {p1}, i64 {l1}, ptr {p2}, i64 {l2})" st
    .ok (r, st)
  | .arenaAlloc | .gcArenaAlloc => do
    let elemLlvm <- llvmTyChecked prog rhsTy
    let _ := lhsTy
    let (idPtr, st) := emitEntryAlloca "aidp" "i64" st
    let (slot, st) := freshReg "aslot" st
    let (packedId, st) := freshReg "apid" st
    let st := emitLine s!"  {slot} = call ptr @xylem_arena_alloc_slot(ptr {lhs}, ptr {idPtr})" st
    let st := emitLine s!"  store {elemLlvm} {rhs}, ptr {slot}" st
    let st := emitLine s!"  {packedId} = load i64, ptr {idPtr}" st
    .ok (emitMakePair "ptr" lhs "i64" packedId st)
  | .arenaGet | .gcArenaGet => do
    let elemLlvm <- llvmTyChecked prog resTy
    let (slot, st) := freshReg "agslot" st
    let (val, st) := freshReg "arget" st
    let st := emitLine s!"  {slot} = call ptr @xylem_arena_slot_ptr_checked(ptr {lhs}, i64 {rhs})" st
    let st := emitLine s!"  {val} = load {elemLlvm}, ptr {slot}" st
    .ok (val, st)
  | .slotMapInsert => do
    let elemLlvm <- llvmTyChecked prog rhsTy
    let (idxPtr, st) := emitEntryAlloca "sidxp" "i32" st
    let (genPtr, st) := emitEntryAlloca "sgenp" "i32" st
    let (slot, st) := freshReg "smslot" st
    let (idxVal, st) := freshReg "sidx" st
    let (genVal, st) := freshReg "sgen" st
    let (uidVal, st) := freshReg "suid" st
    let st := emitLine s!"  {slot} = call ptr @xylem_slotmap_insert_slot(ptr {lhs}, ptr {idxPtr}, ptr {genPtr})" st
    let st := emitLine s!"  store {elemLlvm} {rhs}, ptr {slot}" st
    let st := emitLine s!"  {idxVal} = load i32, ptr {idxPtr}" st
    let st := emitLine s!"  {genVal} = load i32, ptr {genPtr}" st
    let st := emitLine s!"  {uidVal} = call i64 @xylem_slotmap_uid(ptr {lhs})" st
    let (idStruct, st) := emitMakeSlotId uidVal genVal idxVal st
    .ok (emitMakePair "ptr" lhs "{ i64, i32, i32 }" idStruct st)
  | .compactSlotMapInsert => do
    let elemLlvm <- llvmTyChecked prog rhsTy
    let (idPtr, st) := emitEntryAlloca "cidp" "i64" st
    let (slot, st) := freshReg "csmslot" st
    let (packedId, st) := freshReg "cpid" st
    let st := emitLine s!"  {slot} = call ptr @xylem_cslotmap_insert_slot(ptr {lhs}, ptr {idPtr})" st
    let st := emitLine s!"  store {elemLlvm} {rhs}, ptr {slot}" st
    let st := emitLine s!"  {packedId} = load i64, ptr {idPtr}" st
    .ok (emitMakePair "ptr" lhs "i64" packedId st)
  | .chanSend => do
    let elemLlvm <- llvmTyChecked prog rhsTy
    let (inSlot, st) := emitEntryAlloca "csslot" elemLlvm st
    let (okReg, st) := freshReg "csok" st
    let st := emitLine s!"  store {elemLlvm} {rhs}, ptr {inSlot}" st
    let st := emitLine s!"  {okReg} = call zeroext i1 @xylem_chan_send(ptr {lhs}, ptr {inSlot})" st
    .ok (emitMakePair "ptr" lhs "i1" okReg st)
  | .chanRecvTimeout => do
    let (elemTy, rtName) <-
      match resTy with
      | .tuple [.receiver e, .adt n] => .ok (e, n)
      | _ => .error "unexpected return type for Channel.recvTimeout"
    let elemLlvm <- llvmTyChecked prog elemTy
    let rtLlvm <- llvmTyChecked prog (.adt rtName)
    let (outSlot, st) := emitEntryAlloca "crtslot" elemLlvm st
    let (stReg, st) := freshReg "crtst" st
    let st := emitLine s!"  {stReg} = call i32 @xylem_chan_recv_timeout(ptr {lhs}, i64 {rhs}, ptr {outSlot})" st
    let (rtVal, st) <- emitStatus3FromSlot prog rtName stReg outSlot elemLlvm st
    .ok (emitMakePair "ptr" lhs rtLlvm rtVal st)
  | .oneshotSend => do
    let elemLlvm <- llvmTyChecked prog rhsTy
    let (inSlot, st) := emitEntryAlloca "ossslot" elemLlvm st
    let st := emitLine s!"  store {elemLlvm} {rhs}, ptr {inSlot}" st
    let st := emitLine s!"  call void @xylem_oneshot_send(ptr {lhs}, ptr {inSlot})" st
    .ok ("0", st)
  | .reqChanCall => do
    let (respTy, mbName) <-
      match resTy with
      | .tuple [.reqSender _ r, .adt n] => .ok (r, n)
      | _ => .error "unexpected return type for ReqChannel.call"
    let reqLlvm <- llvmTyChecked prog rhsTy
    let respLlvm <- llvmTyChecked prog respTy
    let mbLlvm <- llvmTyChecked prog (.adt mbName)
    let (reqSlot, st) := emitEntryAlloca "rcqslot" reqLlvm st
    let (respSlot, st) := emitEntryAlloca "rcrslot" respLlvm st
    let (okReg, st) := freshReg "rcok" st
    let st := emitLine s!"  store {reqLlvm} {rhs}, ptr {reqSlot}" st
    let st := emitLine s!"  {okReg} = call zeroext i1 @xylem_reqchan_call(ptr {lhs}, ptr {reqSlot}, ptr {respSlot})" st
    let (mbVal, st) <- emitMaybeFromBoolSlot prog mbName okReg respSlot respLlvm st
    .ok (emitMakePair "ptr" lhs mbLlvm mbVal st)
  | .reqChanAcceptTimeout => do
    let (reqTy, rtName) <-
      match resTy with
      | .tuple [.reqReceiver q _, .adt n] => .ok (q, n)
      | _ => .error "unexpected return type for ReqChannel.acceptTimeout"
    let reqLlvm <- llvmTyChecked prog reqTy
    let rtLlvm <- llvmTyChecked prog (.adt rtName)
    let pairTy := llvmStructTy [reqLlvm, "ptr"]
    let (reqSlot, st) := emitEntryAlloca "rqtslot" reqLlvm st
    let (repSlot, st) := emitEntryAlloca "rptslot" "ptr" st
    let (stReg, st) := freshReg "ratst" st
    let (okLbl, st) := freshLbl "rat_ok" st
    let (toLbl, st) := freshLbl "rat_to" st
    let (clsLbl, st) := freshLbl "rat_cls" st
    let (mergeLbl, st) := freshLbl "rat_merge" st
    let st := emitLine s!"  {stReg} = call i32 @xylem_reqchan_accept_timeout(ptr {lhs}, i64 {rhs}, ptr {reqSlot}, ptr {repSlot})" st
    let st := emitLine s!"  switch i32 {stReg}, label %{clsLbl} [ i32 0, label %{okLbl}  i32 1, label %{toLbl} ]" st
    let st := emitLabel okLbl st
    let (reqVal, st) := freshReg "rqtv" st
    let (repPtr, st) := freshReg "rptp" st
    let st := emitLine s!"  {reqVal} = load {reqLlvm}, ptr {reqSlot}" st
    let st := emitLine s!"  {repPtr} = load ptr, ptr {repSlot}" st
    let (pairVal, st) := emitMakePair reqLlvm reqVal "ptr" repPtr st
    let (v0, st) <- emitMakeCtor prog rtName 0 [(pairTy, pairVal)] st
    let okEnd := st.currentBlock
    let st := emitLine s!"  br label %{mergeLbl}" st
    let st := emitLabel toLbl st
    let (v1, st) <- emitMakeCtor prog rtName 1 [] st
    let toEnd := st.currentBlock
    let st := emitLine s!"  br label %{mergeLbl}" st
    let st := emitLabel clsLbl st
    let (v2, st) <- emitMakeCtor prog rtName 2 [] st
    let clsEnd := st.currentBlock
    let st := emitLine s!"  br label %{mergeLbl}" st
    let st := emitLabel mergeLbl st
    let (phiR, st) := freshReg "ratphi" st
    let st := emitLine s!"  {phiR} = phi {rtLlvm} [ {v0}, %{okEnd} ], [ {v1}, %{toEnd} ], [ {v2}, %{clsEnd} ]" st
    .ok (emitMakePair "ptr" lhs rtLlvm phiR st)
  | .consolePrint =>
    let st := emitLine s!"  call void @xylem_console_print(ptr {rhs})" st
    .ok (lhs, st)
  | .consolePrintRaw =>
    let st := emitLine s!"  call void @xylem_console_print_raw(ptr {rhs})" st
    .ok (lhs, st)
  | .consoleEprint =>
    let st := emitLine s!"  call void @xylem_console_eprint(ptr {rhs})" st
    .ok (lhs, st)
  | .consoleEprintRaw =>
    let st := emitLine s!"  call void @xylem_console_eprint_raw(ptr {rhs})" st
    .ok (lhs, st)
  | .fileWrite => do
    let (errVal, st) := freshReg "werr" st
    let st := emitLine s!"  {errVal} = call i64 @xylem_file_write(ptr {lhs}, ptr {rhs})" st
    let resName <- match resTy with | .tuple [_, .adt n] => .ok n | _ => .error "unexpected return type for File.write"
    let resLlvm <- llvmTyChecked prog (.adt resName)
    let (resVal, st) <- emitResultUnitFromErr prog resName errVal true st
    .ok (emitMakePair "ptr" lhs resLlvm resVal st)
  | .fileWriteBytes => do
    let (errVal, st) := freshReg "wberr" st
    let st := emitLine s!"  {errVal} = call i64 @xylem_file_write_bytes(ptr {lhs}, ptr {rhs})" st
    let resName <- match resTy with | .tuple [_, .adt n] => .ok n | _ => .error "unexpected return type for File.writeBytes"
    let resLlvm <- llvmTyChecked prog (.adt resName)
    let (resVal, st) <- emitResultUnitFromErr prog resName errVal true st
    .ok (emitMakePair "ptr" lhs resLlvm resVal st)
  | .fileRename => do
    let resName <- match resTy with | .adt n => .ok n | _ => .error "unexpected return type for File.rename"
    let (errVal, st) := freshReg "rnerr" st
    let st := emitLine s!"  {errVal} = call i64 @xylem_file_rename(ptr {lhs}, ptr {rhs})" st
    emitResultUnitFromErr prog resName errVal true st
  | .fileReadChunk => do
    let resName <- match resTy with | .tuple [_, .adt n] => .ok n | _ => .error "unexpected return type for File.readChunk"
    let resLlvm <- llvmTyChecked prog (.adt resName)
    let (errSlot, st) := emitEntryAlloca "rcerrp" "i64" st
    let (arrPtr, st) := freshReg "rcarr" st
    let (errVal, st) := freshReg "rcerr" st
    let st := emitLine s!"  {arrPtr} = call ptr @xylem_file_read_chunk(ptr {lhs}, i64 {rhs}, ptr {errSlot})" st
    let st := emitLine s!"  {errVal} = load i64, ptr {errSlot}" st
    let (resVal, st) <- emitResultPtrNonNull prog resName arrPtr errVal true st
    .ok (emitMakePair "ptr" lhs resLlvm resVal st)
  | .fileChmod => do
    let resName <- match resTy with | .adt n => .ok n | _ => .error "unexpected return type for File.chmod"
    let (errVal, st) := freshReg "cmerr" st
    let st := emitLine s!"  {errVal} = call i64 @xylem_file_chmod(ptr {lhs}, i64 {rhs})" st
    emitResultUnitFromErr prog resName errVal true st
  | .crashSnapCommit =>
    let (raw, st) := freshReg "csmraw" st
    let st := emitLine s!"  {raw} = extractvalue \{ i64 } {lhs}, 0" st
    .ok ("0", emitLine s!"  call void @xylem_crash_snap_commit(i64 {raw}, ptr {rhs})" st)
  | .processRun => do
    let resName <- match resTy with | .adt n => .ok n | _ => .error "unexpected return type for Process.run"
    let resLlvm <- llvmTyChecked prog (.adt resName)
    let tupLlvm := llvmStructTy ["i64", "ptr", "ptr"]
    let (codeSlot, st) := emitEntryAlloca "prcode" "i64" st
    let (outSlot, st) := emitEntryAlloca "prout" "ptr" st
    let (errStrSlot, st) := emitEntryAlloca "prerr" "ptr" st
    let (errCode, st) := freshReg "prrc" st
    let (isOk, st) := freshReg "prok" st
    let (okLbl, st) := freshLbl "pr_ok" st
    let (errLbl, st) := freshLbl "pr_err" st
    let (mergeLbl, st) := freshLbl "pr_merge" st
    let st := emitLine s!"  {errCode} = call i64 @xylem_process_run(ptr {lhs}, ptr {rhs}, ptr {codeSlot}, ptr {outSlot}, ptr {errStrSlot})" st
    let st := emitLine s!"  {isOk} = icmp eq i64 {errCode}, 0" st
    let st := emitLine s!"  br i1 {isOk}, label %{okLbl}, label %{errLbl}" st
    let st := emitLabel okLbl st
    let (cVal, st) := freshReg "prc" st
    let (oVal, st) := freshReg "pro" st
    let (eVal, st) := freshReg "pre" st
    let (t1, st) := freshReg "prt1" st
    let (t2, st) := freshReg "prt2" st
    let (t3, st) := freshReg "prt3" st
    let st := emitLine s!"  {cVal} = load i64, ptr {codeSlot}" st
    let st := emitLine s!"  {oVal} = load ptr, ptr {outSlot}" st
    let st := emitLine s!"  {eVal} = load ptr, ptr {errStrSlot}" st
    let st := emitLine s!"  {t1} = insertvalue {tupLlvm} undef, i64 {cVal}, 0" st
    let st := emitLine s!"  {t2} = insertvalue {tupLlvm} {t1}, ptr {oVal}, 1" st
    let st := emitLine s!"  {t3} = insertvalue {tupLlvm} {t2}, ptr {eVal}, 2" st
    let (okVal, st) <- emitMakeCtor prog resName 1 [(tupLlvm, t3)] st
    let okEnd := st.currentBlock
    let st := emitLine s!"  br label %{mergeLbl}" st
    let st := emitLabel errLbl st
    let (ioTy, ioVal, st) <- emitIoErrorFromCode prog errCode st
    let (errValR, st) <- emitMakeCtor prog resName 0 [(ioTy, ioVal)] st
    let errEnd := st.currentBlock
    let st := emitLine s!"  br label %{mergeLbl}" st
    let st := emitLabel mergeLbl st
    let (phiR, st) := freshReg "prphi" st
    let st := emitLine s!"  {phiR} = phi {resLlvm} [ {okVal}, %{okEnd} ], [ {errValR}, %{errEnd} ]" st
    .ok (phiR, st)

private def trapGlobalFor : TrapReason -> String
  | .intOverflow => "@.str.trap.ovf"
  | .divByZero => "@.str.trap.div0"
  | .invalidShift => "@.str.trap.shift"
  | .nonFiniteFloat => "@.str.trap.nan"
  | .byteOverflow => "@.str.trap.bovf"
  | .indexOutOfBounds => "@.str.trap.oob"
  | .invalidHandle => "@.str.trap.handle"
  | .assertionFailed => "@.str.trap.assert"
  | .unreachable => "@.str.trap.unreach"

private def dummyValFor (llvmT : String) : String :=
  if llvmT == "ptr" then "null"
  else if llvmT == "double" || llvmT == "float" then "0x0000000000000000"
  else if llvmT == "i1" then "false"
  else if llvmT.startsWith "{" || llvmT.startsWith "[" || llvmT.startsWith "<" then "zeroinitializer"
  else "0"

private def ffiParamTyStr (prog : CoreProgram) (t : Ty) : String :=
  match t.unborrow with
  | .bool => "i1 zeroext"
  | .byte => "i8 zeroext"
  | .array _ | .slice _ | .strSlice => "{ ptr, i64 }"
  | other => llvmTy prog other

private def ffiRetTyStr (prog : CoreProgram) (t : Ty) : String :=
  match t.unborrow with
  | .unit | .array _ => "void"
  | .tuple [.array _, primRet] =>
    match primRet.unborrow with
    | .unit => "void"
    | .bool => "zeroext i1"
    | .byte => "zeroext i8"
    | other => llvmTy prog other
  | .bool => "zeroext i1"
  | .byte => "zeroext i8"
  | other => llvmTy prog other

private def ffiElemNeedsValidation (fuel : Nat) (prog : CoreProgram) (t : Ty) : Bool :=
  match fuel with
  | 0 => true -- fail-closed
  | fuel' + 1 =>
    match t.unborrow with
    | .float | .float32 | .vec2 | .vec3 | .vec4 | .char => true
    | .record mn =>
      match findMonoRecord prog mn with
      | some r => r.fields.any (fun (_, ft) => ffiElemNeedsValidation fuel' prog ft)
      | none => true
    | _ => false

private def emitValidateFfiElem (fuel : Nat) (prog : CoreProgram) (t : Ty) (valReg : String)
    (st : EmitState) : EmitState :=
  match fuel with
  | 0 => st
  | fuel' + 1 =>
    match t.unborrow with
    | .float => (emitCheckFinite valReg st).2
    | .float32 => (emitCheckFiniteF32 valReg st).2
    | .vec2 => (emitCheckFiniteVec 2 valReg st).2
    | .vec3 => (emitCheckFiniteVec 3 valReg st).2
    | .vec4 => (emitCheckFiniteVec 4 valReg st).2
    | .char => (emitCheckCharScalar valReg st).2
    | .record mn =>
      match findMonoRecord prog mn with
      | none => st
      | some mrec =>
        let rLlvm := llvmTy prog (.record mn)
        let (_, stEnd) := mrec.fields.foldl (fun (idx, s) (_, fty) =>
          let s' :=
            if ffiElemNeedsValidation fuel' prog fty then
              let (fv, s1) := freshReg "ffiv" s
              let s2 := emitLine s!"  {fv} = extractvalue {rLlvm} {valReg}, {idx}" s1
              emitValidateFfiElem fuel' prog fty fv s2
            else s
          (idx + 1, s')) (0, st)
        stEnd
    | _ => st

private def emitSliceRangeView (elemLlvm basePtr baseLen startStr endStr : String)
    (st : EmitState) : String × EmitState :=
  let (newLen, st) := freshReg "slnl" st
  let (isEmpty, st) := freshReg "slem" st
  let (rawPtr, st) := freshReg "slgp" st
  let (emptyPtr, st) := freshReg "slep" st
  let (finPtr, st) := freshReg "slfp" st
  let st := emitLine s!"  {newLen} = sub i64 {endStr}, {startStr}" st
  let st := emitLine s!"  {isEmpty} = icmp eq i64 {newLen}, 0" st
  let st := emitLine s!"  {rawPtr} = getelementptr inbounds {elemLlvm}, ptr {basePtr}, i64 {startStr}" st
  let st := emitLine s!"  {emptyPtr} = call ptr @xylem_empty_buf_ptr()" st
  let st := emitLine s!"  {finPtr} = select i1 {isEmpty}, ptr {emptyPtr}, ptr {rawPtr}" st
  let _ := baseLen
  emitMakePair "ptr" finPtr "i64" newLen st

private def dedupIntBranches (brs : List (Int × CoreExpr)) : List (Int × CoreExpr) :=
  let rec go (seen : List Int) : List (Int × CoreExpr) -> List (Int × CoreExpr)
    | [] => []
    | (k, e) :: rest =>
      if seen.contains k then go seen rest
      else (k, e) :: go (k :: seen) rest
  go [] brs

private def emitPrimCall (prog : CoreProgram) (vmap : VarMap) (op : CorePrimOp)
    (args : List Atom) (retTy : Ty) (st : EmitState) : Except String (String × EmitState) :=
  match op, args with
  | .vecNew dim, elems => do
    if elems.length != dim then
      .error s!"arity mismatch in Vec{dim}.new LLVM emission"
    else
      let vty := vecLlvmTy dim
      let rendered <- elems.mapM (renderAtom vmap)
      let (resReg, st') :=
        ((List.range dim).zip rendered).foldl
          (fun (acc : String × EmitState) (k, fv) =>
            let (curV, s) := acc
            let (nv, s) := freshReg "vnew" s
            (nv, emitLine s!"  {nv} = insertelement {vty} {curV}, float {fv}, i32 {k}" s))
          ("undef", st)
      .ok (resReg, st')
  | .arenaTryGet, [aAtom, idAtom] | .gcArenaTryGet, [aAtom, idAtom] => do
    let mbName <- match retTy with | .adt n => .ok n | _ => .error "unexpected return type for tryGet"
    let elemTy <-
      match aAtom.ty.unborrow with
      | .arena e | .gcArena e => .ok e
      | _ => .error "tryGet target must be Arena or GcArena"
    let elemLlvm <- llvmTyChecked prog elemTy
    let aStr <- renderAtom vmap aAtom
    let idStr <- renderAtom vmap idAtom
    let (slot, st) := freshReg "tgslot" st
    let st := emitLine s!"  {slot} = call ptr @xylem_arena_try_slot_ptr(ptr {aStr}, i64 {idStr})" st
    emitMaybeFromNullableSlot prog mbName slot elemLlvm st
  | .slotMapGet, [smAtom, idAtom] => do
    let mbName <- match retTy with | .adt n => .ok n | _ => .error "unexpected return type for SlotMap.get"
    let elemTy <-
      match smAtom.ty.unborrow with
      | .slotMap e => .ok e
      | _ => .error "SlotMap.get target must be SlotMap"
    let elemLlvm <- llvmTyChecked prog elemTy
    let smStr <- renderAtom vmap smAtom
    let idStr <- renderAtom vmap idAtom
    let (uid, st) := freshReg "smuid" st
    let (gen, st) := freshReg "smgen" st
    let (idx, st) := freshReg "smidx" st
    let (slot, st) := freshReg "smslot" st
    let st := emitLine s!"  {uid} = extractvalue \{ i64, i32, i32 } {idStr}, 0" st
    let st := emitLine s!"  {gen} = extractvalue \{ i64, i32, i32 } {idStr}, 1" st
    let st := emitLine s!"  {idx} = extractvalue \{ i64, i32, i32 } {idStr}, 2" st
    let st := emitLine s!"  {slot} = call ptr @xylem_slotmap_try_slot_ptr(ptr {smStr}, i64 {uid}, i32 {idx}, i32 {gen})" st
    emitMaybeFromNullableSlot prog mbName slot elemLlvm st
  | .arenaNext, [aAtom, prevAtom] =>
    emitContainerNext prog vmap "xylem_arena_next" "i64" aAtom prevAtom retTy st
  | .slotMapNext, [smAtom, prevAtom] =>
    emitContainerNext prog vmap "xylem_slotmap_next" "{ i64, i32, i32 }" smAtom prevAtom retTy st
  | .slotMapSet, [smAtom, idAtom, valAtom] => do
    let elemTy <-
      match retTy with
      | .tuple [.slotMap e, .bool] => .ok e
      | _ => .error "unexpected return type for SlotMap.set"
    let elemLlvm <- llvmTyChecked prog elemTy
    let smStr <- renderAtom vmap smAtom
    let idStr <- renderAtom vmap idAtom
    let valStr <- renderAtom vmap valAtom
    let (uid, st) := freshReg "smsuid" st
    let (gen, st) := freshReg "smsgen" st
    let (idx, st) := freshReg "smsidx" st
    let (slot, st) := freshReg "smsslot" st
    let (isOk, st) := freshReg "smsok" st
    let (liveLbl, st) := freshLbl "sms_live" st
    let (staleLbl, st) := freshLbl "sms_stale" st
    let (mergeLbl, st) := freshLbl "sms_merge" st
    let st := emitLine s!"  {uid} = extractvalue \{ i64, i32, i32 } {idStr}, 0" st
    let st := emitLine s!"  {gen} = extractvalue \{ i64, i32, i32 } {idStr}, 1" st
    let st := emitLine s!"  {idx} = extractvalue \{ i64, i32, i32 } {idStr}, 2" st
    let st := emitLine s!"  {slot} = call ptr @xylem_slotmap_try_slot_ptr(ptr {smStr}, i64 {uid}, i32 {idx}, i32 {gen})" st
    let st := emitLine s!"  {isOk} = icmp ne ptr {slot}, null" st
    let st := emitLine s!"  br i1 {isOk}, label %{liveLbl}, label %{staleLbl}" st
    let st := emitLabel liveLbl st
    let st :=
      if tyOwnsHeap prog elemTy then
        let (oldV, s1) := freshReg "smsold" st
        let s2 := emitLine s!"  {oldV} = load {elemLlvm}, ptr {slot}" s1
        emitLine s!"  call void {llvmDropName elemTy}({elemLlvm} {oldV})" s2
      else st
    let st := emitLine s!"  store {elemLlvm} {valStr}, ptr {slot}" st
    let liveEnd := st.currentBlock
    let st := emitLine s!"  br label %{mergeLbl}" st
    let st := emitLabel staleLbl st
    let st :=
      if tyOwnsHeap prog elemTy then
        emitLine s!"  call void {llvmDropName elemTy}({elemLlvm} {valStr})" st
      else st
    let staleEnd := st.currentBlock
    let st := emitLine s!"  br label %{mergeLbl}" st
    let st := emitLabel mergeLbl st
    let (okPhi, st) := freshReg "smsres" st
    let st := emitLine s!"  {okPhi} = phi i1 [ 1, %{liveEnd} ], [ 0, %{staleEnd} ]" st
    .ok (emitMakePair "ptr" smStr "i1" okPhi st)
  | .slotMapUpdate, [smAtom, idAtom, fnAtom] => do
    let elemTy <-
      match retTy with
      | .tuple [.slotMap e, .bool] => .ok e
      | _ => .error "unexpected return type for SlotMap.update"
    let elemLlvm <- llvmTyChecked prog elemTy
    let smStr <- renderAtom vmap smAtom
    let idStr <- renderAtom vmap idAtom
    let fnStr <- renderAtom vmap fnAtom
    let (uid, st) := freshReg "smuuid" st
    let (gen, st) := freshReg "smugen" st
    let (idx, st) := freshReg "smuidx" st
    let (slot, st) := freshReg "smuslot" st
    let (isOk, st) := freshReg "smuok" st
    let (liveLbl, st) := freshLbl "smu_live" st
    let (staleLbl, st) := freshLbl "smu_stale" st
    let (mergeLbl, st) := freshLbl "smu_merge" st
    let st := emitLine s!"  {uid} = extractvalue \{ i64, i32, i32 } {idStr}, 0" st
    let st := emitLine s!"  {gen} = extractvalue \{ i64, i32, i32 } {idStr}, 1" st
    let st := emitLine s!"  {idx} = extractvalue \{ i64, i32, i32 } {idStr}, 2" st
    let st := emitLine s!"  {slot} = call ptr @xylem_slotmap_try_slot_ptr(ptr {smStr}, i64 {uid}, i32 {idx}, i32 {gen})" st
    let st := emitLine s!"  {isOk} = icmp ne ptr {slot}, null" st
    let st := emitLine s!"  br i1 {isOk}, label %{liveLbl}, label %{staleLbl}" st
    let st := emitLabel liveLbl st
    let (oldV, st) := freshReg "smuold" st
    let st := emitLine s!"  {oldV} = load {elemLlvm}, ptr {slot}" st
    let (vtab, st) := emitLoadField "{ ptr, ptr }" fnStr 0 "ptr" st
    let (env, st) := emitLoadField "{ ptr, ptr }" fnStr 1 "ptr" st
    let (callp, st) := emitLoadField "{ ptr, ptr, ptr }" vtab 0 "ptr" st
    let (newV, st) := freshReg "smunew" st
    let st := emitLine s!"  {newV} = call {elemLlvm} {callp}(ptr {env}, {elemLlvm} {oldV})" st
    let st := emitLine s!"  store {elemLlvm} {newV}, ptr {slot}" st
    let liveEnd := st.currentBlock
    let st := emitLine s!"  br label %{mergeLbl}" st
    let st := emitLabel staleLbl st
    let staleEnd := st.currentBlock
    let st := emitLine s!"  br label %{mergeLbl}" st
    let st := emitLabel mergeLbl st
    let (okPhi, st) := freshReg "smures" st
    let st := emitLine s!"  {okPhi} = phi i1 [ 1, %{liveEnd} ], [ 0, %{staleEnd} ]" st
    let st := emitLine s!"  call void {llvmDropName fnAtom.ty}(ptr {fnStr})" st
    .ok (emitMakePair "ptr" smStr "i1" okPhi st)
  | .slotMapRemove, [smAtom, idAtom] => do
    let (elemTy, mbName) <-
      match retTy with
      | .tuple [.slotMap e, .adt n] => .ok (e, n)
      | _ => .error "unexpected return type for SlotMap.remove"
    let elemLlvm <- llvmTyChecked prog elemTy
    let mbLlvm <- llvmTyChecked prog (.adt mbName)
    let smStr <- renderAtom vmap smAtom
    let idStr <- renderAtom vmap idAtom
    let (uid, st) := freshReg "rmuid" st
    let (gen, st) := freshReg "rmgen" st
    let (idx, st) := freshReg "rmidx" st
    let (outSlot, st) := emitEntryAlloca "rmslot" elemLlvm st
    let (okReg, st) := freshReg "rmok" st
    let st := emitLine s!"  {uid} = extractvalue \{ i64, i32, i32 } {idStr}, 0" st
    let st := emitLine s!"  {gen} = extractvalue \{ i64, i32, i32 } {idStr}, 1" st
    let st := emitLine s!"  {idx} = extractvalue \{ i64, i32, i32 } {idStr}, 2" st
    let st := emitLine s!"  {okReg} = call zeroext i1 @xylem_slotmap_remove_slot(ptr {smStr}, i64 {uid}, i32 {idx}, i32 {gen}, ptr {outSlot})" st
    let (mbVal, st) <- emitMaybeFromBoolSlot prog mbName okReg outSlot elemLlvm st
    .ok (emitMakePair "ptr" smStr mbLlvm mbVal st)
  | .slotMapDrain, [smAtom, initAtom, fnAtom] => do
    let elemTy <-
      match smAtom.ty.unborrow with
      | .slotMap e => .ok e
      | _ => .error "SlotMap.drain target must be SlotMap"
    let accTy := retTy
    let elemLlvm <- llvmTyChecked prog elemTy
    let accLlvm <- llvmTyChecked prog accTy
    let smStr <- renderAtom vmap smAtom
    let initStr <- renderAtom vmap initAtom
    let fnStr <- renderAtom vmap fnAtom
    let (capR, st) := freshReg "smdcap" st
    let st := emitLine s!"  {capR} = call i64 @xylem_slotmap_cap(ptr {smStr})" st
    let (vtab, st) := emitLoadField "{ ptr, ptr }" fnStr 0 "ptr" st
    let (env, st) := emitLoadField "{ ptr, ptr }" fnStr 1 "ptr" st
    let (callp, st) := emitLoadField "{ ptr, ptr, ptr }" vtab 0 "ptr" st
    let preBlk := st.currentBlock
    let (loopLbl, st) := freshLbl "smd_loop" st
    let (bodyLbl, st) := freshLbl "smd_body" st
    let (occLbl, st) := freshLbl "smd_occ" st
    let (nextLbl, st) := freshLbl "smd_next" st
    let (doneLbl, st) := freshLbl "smd_done" st
    let (iPhi, st) := freshReg "smdi" st
    let (accPhi, st) := freshReg "smda" st
    let (condR, st) := freshReg "smdc" st
    let (occR, st) := freshReg "smdo" st
    let (slotR, st) := freshReg "smds" st
    let (elemR, st) := freshReg "smde" st
    let (accCallR, st) := freshReg "smdac" st
    let (accNextPhi, st) := freshReg "smdax" st
    let (niR, st) := freshReg "smdni" st
    let st := emitLine s!"  br label %{loopLbl}" st
    let st := emitLabel loopLbl st
    let st := emitLine s!"  {iPhi} = phi i64 [ 0, %{preBlk} ], [ {niR}, %{nextLbl} ]" st
    let st := emitLine s!"  {accPhi} = phi {accLlvm} [ {initStr}, %{preBlk} ], [ {accNextPhi}, %{nextLbl} ]" st
    let st := emitLine s!"  {condR} = icmp slt i64 {iPhi}, {capR}" st
    let st := emitLine s!"  br i1 {condR}, label %{bodyLbl}, label %{doneLbl}" st
    let st := emitLabel bodyLbl st
    let st := emitLine s!"  {occR} = call zeroext i1 @xylem_slotmap_slot_occupied(ptr {smStr}, i64 {iPhi})" st
    let st := emitLine s!"  br i1 {occR}, label %{occLbl}, label %{nextLbl}" st
    let st := emitLabel occLbl st
    let st := emitLine s!"  {slotR} = call ptr @xylem_slotmap_slot_ptr_raw(ptr {smStr}, i64 {iPhi})" st
    let st := emitLine s!"  {elemR} = load {elemLlvm}, ptr {slotR}" st
    let st := emitLine s!"  {accCallR} = call {accLlvm} {callp}(ptr {env}, {accLlvm} {accPhi}, {elemLlvm} {elemR})" st
    let st := emitLine s!"  br label %{nextLbl}" st
    let st := emitLabel nextLbl st
    let st := emitLine s!"  {accNextPhi} = phi {accLlvm} [ {accPhi}, %{bodyLbl} ], [ {accCallR}, %{occLbl} ]" st
    let st := emitLine s!"  {niR} = add i64 {iPhi}, 1" st
    let st := emitLine s!"  br label %{loopLbl}" st
    let st := emitLabel doneLbl st
    let st := emitLine s!"  call void @xylem_slotmap_free(ptr {smStr})" st
    let st := emitLine s!"  call void {llvmDropName fnAtom.ty}(ptr {fnStr})" st
    .ok (accPhi, st)
  | .compactSlotMapGet, [smAtom, idAtom] => do
    let mbName <- match retTy with | .adt n => .ok n | _ => .error "unexpected return type for CompactSlotMap.get"
    let elemTy <-
      match smAtom.ty.unborrow with
      | .compactSlotMap e => .ok e
      | _ => .error "CompactSlotMap.get target must be CompactSlotMap"
    let elemLlvm <- llvmTyChecked prog elemTy
    let smStr <- renderAtom vmap smAtom
    let idStr <- renderAtom vmap idAtom
    let (slot, st) := freshReg "csmslot" st
    let st := emitLine s!"  {slot} = call ptr @xylem_cslotmap_try_slot_ptr(ptr {smStr}, i64 {idStr})" st
    emitMaybeFromNullableSlot prog mbName slot elemLlvm st
  | .compactSlotMapNext, [smAtom, prevAtom] =>
    emitContainerNext prog vmap "xylem_cslotmap_next" "i64" smAtom prevAtom retTy st
  | .compactSlotMapSet, [smAtom, idAtom, valAtom] => do
    let elemTy <-
      match retTy with
      | .tuple [.compactSlotMap e, .bool] => .ok e
      | _ => .error "unexpected return type for CompactSlotMap.set"
    let elemLlvm <- llvmTyChecked prog elemTy
    let smStr <- renderAtom vmap smAtom
    let idStr <- renderAtom vmap idAtom
    let valStr <- renderAtom vmap valAtom
    let (slot, st) := freshReg "csmslot" st
    let (isOk, st) := freshReg "csmsok" st
    let (liveLbl, st) := freshLbl "csms_live" st
    let (staleLbl, st) := freshLbl "csms_stale" st
    let (mergeLbl, st) := freshLbl "csms_merge" st
    let st := emitLine s!"  {slot} = call ptr @xylem_cslotmap_try_slot_ptr(ptr {smStr}, i64 {idStr})" st
    let st := emitLine s!"  {isOk} = icmp ne ptr {slot}, null" st
    let st := emitLine s!"  br i1 {isOk}, label %{liveLbl}, label %{staleLbl}" st
    let st := emitLabel liveLbl st
    let st :=
      if tyOwnsHeap prog elemTy then
        let (oldV, s1) := freshReg "csmsold" st
        let s2 := emitLine s!"  {oldV} = load {elemLlvm}, ptr {slot}" s1
        emitLine s!"  call void {llvmDropName elemTy}({elemLlvm} {oldV})" s2
      else st
    let st := emitLine s!"  store {elemLlvm} {valStr}, ptr {slot}" st
    let liveEnd := st.currentBlock
    let st := emitLine s!"  br label %{mergeLbl}" st
    let st := emitLabel staleLbl st
    let st :=
      if tyOwnsHeap prog elemTy then
        emitLine s!"  call void {llvmDropName elemTy}({elemLlvm} {valStr})" st
      else st
    let staleEnd := st.currentBlock
    let st := emitLine s!"  br label %{mergeLbl}" st
    let st := emitLabel mergeLbl st
    let (okPhi, st) := freshReg "csmsres" st
    let st := emitLine s!"  {okPhi} = phi i1 [ 1, %{liveEnd} ], [ 0, %{staleEnd} ]" st
    .ok (emitMakePair "ptr" smStr "i1" okPhi st)
  | .compactSlotMapUpdate, [smAtom, idAtom, fnAtom] => do
    let elemTy <-
      match retTy with
      | .tuple [.compactSlotMap e, .bool] => .ok e
      | _ => .error "unexpected return type for CompactSlotMap.update"
    let elemLlvm <- llvmTyChecked prog elemTy
    let smStr <- renderAtom vmap smAtom
    let idStr <- renderAtom vmap idAtom
    let fnStr <- renderAtom vmap fnAtom
    let (slot, st) := freshReg "csmuslot" st
    let (isOk, st) := freshReg "csmuok" st
    let (liveLbl, st) := freshLbl "csmu_live" st
    let (staleLbl, st) := freshLbl "csmu_stale" st
    let (mergeLbl, st) := freshLbl "csmu_merge" st
    let st := emitLine s!"  {slot} = call ptr @xylem_cslotmap_try_slot_ptr(ptr {smStr}, i64 {idStr})" st
    let st := emitLine s!"  {isOk} = icmp ne ptr {slot}, null" st
    let st := emitLine s!"  br i1 {isOk}, label %{liveLbl}, label %{staleLbl}" st
    let st := emitLabel liveLbl st
    let (oldV, st) := freshReg "csmuold" st
    let st := emitLine s!"  {oldV} = load {elemLlvm}, ptr {slot}" st
    let (vtab, st) := emitLoadField "{ ptr, ptr }" fnStr 0 "ptr" st
    let (env, st) := emitLoadField "{ ptr, ptr }" fnStr 1 "ptr" st
    let (callp, st) := emitLoadField "{ ptr, ptr, ptr }" vtab 0 "ptr" st
    let (newV, st) := freshReg "csmunew" st
    let st := emitLine s!"  {newV} = call {elemLlvm} {callp}(ptr {env}, {elemLlvm} {oldV})" st
    let st := emitLine s!"  store {elemLlvm} {newV}, ptr {slot}" st
    let liveEnd := st.currentBlock
    let st := emitLine s!"  br label %{mergeLbl}" st
    let st := emitLabel staleLbl st
    let staleEnd := st.currentBlock
    let st := emitLine s!"  br label %{mergeLbl}" st
    let st := emitLabel mergeLbl st
    let (okPhi, st) := freshReg "csmures" st
    let st := emitLine s!"  {okPhi} = phi i1 [ 1, %{liveEnd} ], [ 0, %{staleEnd} ]" st
    let st := emitLine s!"  call void {llvmDropName fnAtom.ty}(ptr {fnStr})" st
    .ok (emitMakePair "ptr" smStr "i1" okPhi st)
  | .compactSlotMapRemove, [smAtom, idAtom] => do
    let (elemTy, mbName) <-
      match retTy with
      | .tuple [.compactSlotMap e, .adt n] => .ok (e, n)
      | _ => .error "unexpected return type for CompactSlotMap.remove"
    let elemLlvm <- llvmTyChecked prog elemTy
    let mbLlvm <- llvmTyChecked prog (.adt mbName)
    let smStr <- renderAtom vmap smAtom
    let idStr <- renderAtom vmap idAtom
    let (outSlot, st) := emitEntryAlloca "crmslot" elemLlvm st
    let (okReg, st) := freshReg "crmok" st
    let st := emitLine s!"  {okReg} = call zeroext i1 @xylem_cslotmap_remove_slot(ptr {smStr}, i64 {idStr}, ptr {outSlot})" st
    let (mbVal, st) <- emitMaybeFromBoolSlot prog mbName okReg outSlot elemLlvm st
    .ok (emitMakePair "ptr" smStr mbLlvm mbVal st)
  | .compactSlotMapDrain, [smAtom, initAtom, fnAtom] => do
    let elemTy <-
      match smAtom.ty.unborrow with
      | .compactSlotMap e => .ok e
      | _ => .error "CompactSlotMap.drain target must be CompactSlotMap"
    let accTy := retTy
    let elemLlvm <- llvmTyChecked prog elemTy
    let accLlvm <- llvmTyChecked prog accTy
    let smStr <- renderAtom vmap smAtom
    let initStr <- renderAtom vmap initAtom
    let fnStr <- renderAtom vmap fnAtom
    let (capR, st) := freshReg "csmdcap" st
    let st := emitLine s!"  {capR} = call i64 @xylem_cslotmap_cap(ptr {smStr})" st
    let (vtab, st) := emitLoadField "{ ptr, ptr }" fnStr 0 "ptr" st
    let (env, st) := emitLoadField "{ ptr, ptr }" fnStr 1 "ptr" st
    let (callp, st) := emitLoadField "{ ptr, ptr, ptr }" vtab 0 "ptr" st
    let preBlk := st.currentBlock
    let (loopLbl, st) := freshLbl "csmd_loop" st
    let (bodyLbl, st) := freshLbl "csmd_body" st
    let (occLbl, st) := freshLbl "csmd_occ" st
    let (nextLbl, st) := freshLbl "csmd_next" st
    let (doneLbl, st) := freshLbl "csmd_done" st
    let (iPhi, st) := freshReg "csmdi" st
    let (accPhi, st) := freshReg "csmda" st
    let (condR, st) := freshReg "csmdc" st
    let (occR, st) := freshReg "csmdo" st
    let (slotR, st) := freshReg "csmds" st
    let (elemR, st) := freshReg "csmde" st
    let (accCallR, st) := freshReg "csmdac" st
    let (accNextPhi, st) := freshReg "csmdax" st
    let (niR, st) := freshReg "csmdni" st
    let st := emitLine s!"  br label %{loopLbl}" st
    let st := emitLabel loopLbl st
    let st := emitLine s!"  {iPhi} = phi i64 [ 0, %{preBlk} ], [ {niR}, %{nextLbl} ]" st
    let st := emitLine s!"  {accPhi} = phi {accLlvm} [ {initStr}, %{preBlk} ], [ {accNextPhi}, %{nextLbl} ]" st
    let st := emitLine s!"  {condR} = icmp slt i64 {iPhi}, {capR}" st
    let st := emitLine s!"  br i1 {condR}, label %{bodyLbl}, label %{doneLbl}" st
    let st := emitLabel bodyLbl st
    let st := emitLine s!"  {occR} = call zeroext i1 @xylem_cslotmap_slot_occupied(ptr {smStr}, i64 {iPhi})" st
    let st := emitLine s!"  br i1 {occR}, label %{occLbl}, label %{nextLbl}" st
    let st := emitLabel occLbl st
    let st := emitLine s!"  {slotR} = call ptr @xylem_cslotmap_slot_ptr_raw(ptr {smStr}, i64 {iPhi})" st
    let st := emitLine s!"  {elemR} = load {elemLlvm}, ptr {slotR}" st
    let st := emitLine s!"  {accCallR} = call {accLlvm} {callp}(ptr {env}, {accLlvm} {accPhi}, {elemLlvm} {elemR})" st
    let st := emitLine s!"  br label %{nextLbl}" st
    let st := emitLabel nextLbl st
    let st := emitLine s!"  {accNextPhi} = phi {accLlvm} [ {accPhi}, %{bodyLbl} ], [ {accCallR}, %{occLbl} ]" st
    let st := emitLine s!"  {niR} = add i64 {iPhi}, 1" st
    let st := emitLine s!"  br label %{loopLbl}" st
    let st := emitLabel doneLbl st
    let st := emitLine s!"  call void @xylem_cslotmap_free(ptr {smStr})" st
    let st := emitLine s!"  call void {llvmDropName fnAtom.ty}(ptr {fnStr})" st
    .ok (accPhi, st)
  | .secMapSet, [secAtom, idAtom, valAtom] => do
    let valTy <- match retTy with | .secondaryMap _ v => .ok v | _ => .error "unexpected return type for SecondaryMap.set"
    let valLlvm <- llvmTyChecked prog valTy
    let secStr <- renderAtom vmap secAtom
    let idStr <- renderAtom vmap idAtom
    let valStr <- renderAtom vmap valAtom
    let (uid, st) := freshReg "ssuid" st
    let (gen, st) := freshReg "ssgen" st
    let (idx, st) := freshReg "ssidx" st
    let (wasOccPtr, st) := emitEntryAlloca "sswop" "i8" st
    let (slot, st) := freshReg "ssslot" st
    let st := emitLine s!"  {uid} = extractvalue \{ i64, i32, i32 } {idStr}, 0" st
    let st := emitLine s!"  {gen} = extractvalue \{ i64, i32, i32 } {idStr}, 1" st
    let st := emitLine s!"  {idx} = extractvalue \{ i64, i32, i32 } {idStr}, 2" st
    let st := emitLine s!"  {slot} = call ptr @xylem_secmap_prepare_set(ptr {secStr}, i64 {uid}, i32 {idx}, i32 {gen}, ptr {wasOccPtr})" st
    let st :=
      if tyOwnsHeap prog valTy then
        let (wasOccB, s) := freshReg "sswob" st
        let (wasOccI1, s) := freshReg "sswo1" s
        let (dropLbl, s) := freshLbl "sec_set_drop" s
        let (storeLbl, s) := freshLbl "sec_set_store" s
        let (oldV, s) := freshReg "ssold" s
        let s := emitLine s!"  {wasOccB} = load i8, ptr {wasOccPtr}" s
        let s := emitLine s!"  {wasOccI1} = icmp ne i8 {wasOccB}, 0" s
        let s := emitLine s!"  br i1 {wasOccI1}, label %{dropLbl}, label %{storeLbl}" s
        let s := emitLabel dropLbl s
        let s := emitLine s!"  {oldV} = load {valLlvm}, ptr {slot}" s
        let s := emitLine s!"  call void {llvmDropName valTy}({valLlvm} {oldV})" s
        let s := emitLine s!"  br label %{storeLbl}" s
        emitLabel storeLbl s
      else st
    let st := emitLine s!"  store {valLlvm} {valStr}, ptr {slot}" st
    .ok (secStr, st)
  | .secMapGet, [secAtom, idAtom] => do
    let mbName <- match retTy with | .adt n => .ok n | _ => .error "unexpected return type for SecondaryMap.get"
    let valTy <-
      match secAtom.ty.unborrow with
      | .secondaryMap _ v => .ok v
      | _ => .error "SecondaryMap.get target must be SecondaryMap"
    let valLlvm <- llvmTyChecked prog valTy
    let secStr <- renderAtom vmap secAtom
    let idStr <- renderAtom vmap idAtom
    let (uid, st) := freshReg "sguid" st
    let (gen, st) := freshReg "sggen" st
    let (idx, st) := freshReg "sgidx" st
    let (slot, st) := freshReg "sgslot" st
    let st := emitLine s!"  {uid} = extractvalue \{ i64, i32, i32 } {idStr}, 0" st
    let st := emitLine s!"  {gen} = extractvalue \{ i64, i32, i32 } {idStr}, 1" st
    let st := emitLine s!"  {idx} = extractvalue \{ i64, i32, i32 } {idStr}, 2" st
    let st := emitLine s!"  {slot} = call ptr @xylem_secmap_try_slot_ptr(ptr {secStr}, i64 {uid}, i32 {idx}, i32 {gen})" st
    emitMaybeFromNullableSlot prog mbName slot valLlvm st
  | .secMapRemove, [secAtom, idAtom] => do
    let (valTy, mbName) <-
      match retTy with
      | .tuple [.secondaryMap _ v, .adt n] => .ok (v, n)
      | _ => .error "unexpected return type for SecondaryMap.remove"
    let valLlvm <- llvmTyChecked prog valTy
    let mbLlvm <- llvmTyChecked prog (.adt mbName)
    let secStr <- renderAtom vmap secAtom
    let idStr <- renderAtom vmap idAtom
    let (uid, st) := freshReg "sruid" st
    let (gen, st) := freshReg "srgen" st
    let (idx, st) := freshReg "sridx" st
    let (outSlot, st) := emitEntryAlloca "srslot" valLlvm st
    let (okReg, st) := freshReg "srok" st
    let st := emitLine s!"  {uid} = extractvalue \{ i64, i32, i32 } {idStr}, 0" st
    let st := emitLine s!"  {gen} = extractvalue \{ i64, i32, i32 } {idStr}, 1" st
    let st := emitLine s!"  {idx} = extractvalue \{ i64, i32, i32 } {idStr}, 2" st
    let st := emitLine s!"  {okReg} = call zeroext i1 @xylem_secmap_remove_slot(ptr {secStr}, i64 {uid}, i32 {idx}, i32 {gen}, ptr {outSlot})" st
    let (mbVal, st) <- emitMaybeFromBoolSlot prog mbName okReg outSlot valLlvm st
    .ok (emitMakePair "ptr" secStr mbLlvm mbVal st)
  | .compactSecMapSet, [secAtom, idAtom, valAtom] => do
    let valTy <- match retTy with | .secondaryMap _ v => .ok v | _ => .error "unexpected return type for CompactSecondaryMap.set"
    let valLlvm <- llvmTyChecked prog valTy
    let secStr <- renderAtom vmap secAtom
    let idStr <- renderAtom vmap idAtom
    let valStr <- renderAtom vmap valAtom
    let (uid, st) := freshReg "cssuid" st
    let (gen64s, st) := freshReg "cssg64s" st
    let (gen64, st) := freshReg "cssg64" st
    let (gen, st) := freshReg "cssgen" st
    let (idx64, st) := freshReg "cssi64" st
    let (idx, st) := freshReg "cssidx" st
    let (wasOccPtr, st) := emitEntryAlloca "csswop" "i8" st
    let (slot, st) := freshReg "cssslot" st
    let st := emitLine s!"  {uid} = lshr i64 {idStr}, 48" st
    let st := emitLine s!"  {gen64s} = lshr i64 {idStr}, 24" st
    let st := emitLine s!"  {gen64} = and i64 {gen64s}, 16777215" st
    let st := emitLine s!"  {gen} = trunc i64 {gen64} to i32" st
    let st := emitLine s!"  {idx64} = and i64 {idStr}, 16777215" st
    let st := emitLine s!"  {idx} = trunc i64 {idx64} to i32" st
    let st := emitLine s!"  {slot} = call ptr @xylem_secmap_prepare_set(ptr {secStr}, i64 {uid}, i32 {idx}, i32 {gen}, ptr {wasOccPtr})" st
    let st :=
      if tyOwnsHeap prog valTy then
        let (wasOccB, s) := freshReg "csswob" st
        let (wasOccI1, s) := freshReg "csswo1" s
        let (dropLbl, s) := freshLbl "csec_set_drop" s
        let (storeLbl, s) := freshLbl "csec_set_store" s
        let (oldV, s) := freshReg "cssold" s
        let s := emitLine s!"  {wasOccB} = load i8, ptr {wasOccPtr}" s
        let s := emitLine s!"  {wasOccI1} = icmp ne i8 {wasOccB}, 0" s
        let s := emitLine s!"  br i1 {wasOccI1}, label %{dropLbl}, label %{storeLbl}" s
        let s := emitLabel dropLbl s
        let s := emitLine s!"  {oldV} = load {valLlvm}, ptr {slot}" s
        let s := emitLine s!"  call void {llvmDropName valTy}({valLlvm} {oldV})" s
        let s := emitLine s!"  br label %{storeLbl}" s
        emitLabel storeLbl s
      else st
    let st := emitLine s!"  store {valLlvm} {valStr}, ptr {slot}" st
    .ok (secStr, st)
  | .compactSecMapGet, [secAtom, idAtom] => do
    let mbName <- match retTy with | .adt n => .ok n | _ => .error "unexpected return type for CompactSecondaryMap.get"
    let valTy <-
      match secAtom.ty.unborrow with
      | .secondaryMap _ v => .ok v
      | _ => .error "CompactSecondaryMap.get target must be CompactSecondaryMap"
    let valLlvm <- llvmTyChecked prog valTy
    let secStr <- renderAtom vmap secAtom
    let idStr <- renderAtom vmap idAtom
    let (uid, st) := freshReg "csguid" st
    let (gen64s, st) := freshReg "csgg64s" st
    let (gen64, st) := freshReg "csgg64" st
    let (gen, st) := freshReg "csggen" st
    let (idx64, st) := freshReg "csgi64" st
    let (idx, st) := freshReg "csgidx" st
    let (slot, st) := freshReg "csgslot" st
    let st := emitLine s!"  {uid} = lshr i64 {idStr}, 48" st
    let st := emitLine s!"  {gen64s} = lshr i64 {idStr}, 24" st
    let st := emitLine s!"  {gen64} = and i64 {gen64s}, 16777215" st
    let st := emitLine s!"  {gen} = trunc i64 {gen64} to i32" st
    let st := emitLine s!"  {idx64} = and i64 {idStr}, 16777215" st
    let st := emitLine s!"  {idx} = trunc i64 {idx64} to i32" st
    let st := emitLine s!"  {slot} = call ptr @xylem_secmap_try_slot_ptr(ptr {secStr}, i64 {uid}, i32 {idx}, i32 {gen})" st
    emitMaybeFromNullableSlot prog mbName slot valLlvm st
  | .compactSecMapRemove, [secAtom, idAtom] => do
    let (valTy, mbName) <-
      match retTy with
      | .tuple [.secondaryMap _ v, .adt n] => .ok (v, n)
      | _ => .error "unexpected return type for CompactSecondaryMap.remove"
    let valLlvm <- llvmTyChecked prog valTy
    let mbLlvm <- llvmTyChecked prog (.adt mbName)
    let secStr <- renderAtom vmap secAtom
    let idStr <- renderAtom vmap idAtom
    let (uid, st) := freshReg "csruid" st
    let (gen64s, st) := freshReg "csrg64s" st
    let (gen64, st) := freshReg "csrg64" st
    let (gen, st) := freshReg "csrgen" st
    let (idx64, st) := freshReg "csri64" st
    let (idx, st) := freshReg "csridx" st
    let (outSlot, st) := emitEntryAlloca "csrslot" valLlvm st
    let (okReg, st) := freshReg "csrok" st
    let st := emitLine s!"  {uid} = lshr i64 {idStr}, 48" st
    let st := emitLine s!"  {gen64s} = lshr i64 {idStr}, 24" st
    let st := emitLine s!"  {gen64} = and i64 {gen64s}, 16777215" st
    let st := emitLine s!"  {gen} = trunc i64 {gen64} to i32" st
    let st := emitLine s!"  {idx64} = and i64 {idStr}, 16777215" st
    let st := emitLine s!"  {idx} = trunc i64 {idx64} to i32" st
    let st := emitLine s!"  {okReg} = call zeroext i1 @xylem_secmap_remove_slot(ptr {secStr}, i64 {uid}, i32 {idx}, i32 {gen}, ptr {outSlot})" st
    let (mbVal, st) <- emitMaybeFromBoolSlot prog mbName okReg outSlot valLlvm st
    .ok (emitMakePair "ptr" secStr mbLlvm mbVal st)
  | .gcArenaSet, [gcAtom, idAtom, valAtom] => do
    let elemTy <- match retTy with | .gcArena e => .ok e | _ => .error "unexpected return type for GcArena.set"
    let elemLlvm <- llvmTyChecked prog elemTy
    let gcStr <- renderAtom vmap gcAtom
    let idStr <- renderAtom vmap idAtom
    let valStr <- renderAtom vmap valAtom
    let (slot, st) := freshReg "gsslot" st
    let st := emitLine s!"  {slot} = call ptr @xylem_arena_slot_ptr_checked(ptr {gcStr}, i64 {idStr})" st
    let st :=
      if tyOwnsHeap prog elemTy then
        let (oldV, s1) := freshReg "gcold" st
        let s2 := emitLine s!"  {oldV} = load {elemLlvm}, ptr {slot}" s1
        emitLine s!"  call void {llvmDropName elemTy}({elemLlvm} {oldV})" s2
      else st
    let st := emitLine s!"  store {elemLlvm} {valStr}, ptr {slot}" st
    .ok (gcStr, st)
  | .gcArenaCompact, [gcAtom, rootsAtom, chFnAtom, rmFnAtom] => do
    let elemTy <-
      match retTy with
      | .tuple [.gcArena e, _] => .ok e
      | _ => .error "unexpected return type for GcArena.compact"
    let elemLlvm <- llvmTyChecked prog elemTy
    let gcStr <- renderAtom vmap gcAtom
    let rootsStr <- renderAtom vmap rootsAtom
    let chFnStr <- renderAtom vmap chFnAtom
    let rmFnStr <- renderAtom vmap rmFnAtom
    let (oldUid, st) := freshReg "gcouid" st
    let (oldLen, st) := freshReg "gcolen" st
    let (esz, st) := emitSizeOf elemLlvm st
    let (newGc, st) := freshReg "gcnew" st
    let (newUid, st) := freshReg "gcnuid" st
    let (bfs, st) := freshReg "gcbfs" st
    let (rlen, st) := freshReg "gcrlen" st
    let st := emitLine s!"  {oldUid} = call i32 @xylem_arena_uid(ptr {gcStr})" st
    let st := emitLine s!"  {oldLen} = call i64 @xylem_arena_len(ptr {gcStr})" st
    let st := emitLine s!"  {newGc} = call ptr @xylem_arena_new(i64 {esz})" st
    let st := emitLine s!"  {newUid} = call i32 @xylem_arena_uid(ptr {newGc})" st
    let st := emitLine s!"  {bfs} = call ptr @xylem_gc_bfs_new(i32 {oldUid}, i32 {newUid}, i64 {oldLen})" st
    let st := emitLine s!"  {rlen} = call i64 @xylem_arr_len(ptr {rootsStr})" st
    -- 1. Mark all explicit roots
    let preRootBlk := st.currentBlock
    let (rmLoopLbl, st) := freshLbl "gc_rm_loop" st
    let (rmBodyLbl, st) := freshLbl "gc_rm_body" st
    let (bfsLoopLbl, st) := freshLbl "gc_bfs_loop" st
    let (bfsBodyLbl, st) := freshLbl "gc_bfs_body" st
    let (bfsDoneLbl, st) := freshLbl "gc_bfs_done" st
    let (riPhi, st) := freshReg "gcri" st
    let (rcond, st) := freshReg "gcrc" st
    let (rslot, st) := freshReg "gcrs" st
    let (rid, st) := freshReg "gcrid" st
    let (rni, st) := freshReg "gcrni" st
    let st := emitLine s!"  br label %{rmLoopLbl}" st
    let st := emitLabel rmLoopLbl st
    let st := emitLine s!"  {riPhi} = phi i64 [ 0, %{preRootBlk} ], [ {rni}, %{rmBodyLbl} ]" st
    let st := emitLine s!"  {rcond} = icmp slt i64 {riPhi}, {rlen}" st
    let st := emitLine s!"  br i1 {rcond}, label %{rmBodyLbl}, label %{bfsLoopLbl}" st
    let st := emitLabel rmBodyLbl st
    let st := emitLine s!"  {rslot} = call ptr @xylem_arr_slot_ptr(ptr {rootsStr}, i64 {riPhi})" st
    let st := emitLine s!"  {rid} = load i64, ptr {rslot}" st
    let st := emitLine s!"  call void @xylem_gc_bfs_mark(ptr {bfs}, i64 {rid})" st
    let st := emitLine s!"  {rni} = add i64 {riPhi}, 1" st
    let st := emitLine s!"  br label %{rmLoopLbl}" st
    -- 2. Cheney BFS traversal via `childrenFn`
    let (curIdx, st) := freshReg "gccur" st
    let (bcond, st) := freshReg "gcbc" st
    let (cslot, st) := freshReg "gccs" st
    let (cval, st) := freshReg "gccv" st
    let (chArr, st) := freshReg "gccha" st
    let (chLen, st) := freshReg "gcchl" st
    let (chLoopLbl, st) := freshLbl "gc_ch_loop" st
    let (chBodyLbl, st) := freshLbl "gc_ch_body" st
    let (chDoneLbl, st) := freshLbl "gc_ch_done" st
    let (ciPhi, st) := freshReg "gcci" st
    let (ccond, st) := freshReg "gccc" st
    let (kslot, st) := freshReg "gcks" st
    let (kid, st) := freshReg "gckid" st
    let (cni, st) := freshReg "gccni" st
    let st := emitLabel bfsLoopLbl st
    let st := emitLine s!"  {curIdx} = call i64 @xylem_gc_bfs_pop(ptr {bfs})" st
    let st := emitLine s!"  {bcond} = icmp sge i64 {curIdx}, 0" st
    let st := emitLine s!"  br i1 {bcond}, label %{bfsBodyLbl}, label %{bfsDoneLbl}" st
    let st := emitLabel bfsBodyLbl st
    let st := emitLine s!"  {cslot} = call ptr @xylem_arena_slot_ptr(ptr {gcStr}, i64 {curIdx})" st
    let st := emitLine s!"  {cval} = load {elemLlvm}, ptr {cslot}" st
    let (chVtab, st) := emitLoadField "{ ptr, ptr }" chFnStr 0 "ptr" st
    let (chEnv, st) := emitLoadField "{ ptr, ptr }" chFnStr 1 "ptr" st
    let (chCall, st) := emitLoadField "{ ptr, ptr, ptr }" chVtab 0 "ptr" st
    let st := emitLine s!"  {chArr} = call ptr {chCall}(ptr {chEnv}, {elemLlvm} {cval})" st
    let st := emitLine s!"  {chLen} = call i64 @xylem_arr_len(ptr {chArr})" st
    let chPreBlk := st.currentBlock
    let st := emitLine s!"  br label %{chLoopLbl}" st
    let st := emitLabel chLoopLbl st
    let st := emitLine s!"  {ciPhi} = phi i64 [ 0, %{chPreBlk} ], [ {cni}, %{chBodyLbl} ]" st
    let st := emitLine s!"  {ccond} = icmp slt i64 {ciPhi}, {chLen}" st
    let st := emitLine s!"  br i1 {ccond}, label %{chBodyLbl}, label %{chDoneLbl}" st
    let st := emitLabel chBodyLbl st
    let st := emitLine s!"  {kslot} = call ptr @xylem_arr_slot_ptr(ptr {chArr}, i64 {ciPhi})" st
    let st := emitLine s!"  {kid} = load i64, ptr {kslot}" st
    let st := emitLine s!"  call void @xylem_gc_bfs_mark(ptr {bfs}, i64 {kid})" st
    let st := emitLine s!"  {cni} = add i64 {ciPhi}, 1" st
    let st := emitLine s!"  br label %{chLoopLbl}" st
    let st := emitLabel chDoneLbl st
    let st := emitLine s!"  call void @xylem_arr_free(ptr {chArr})" st
    let st := emitLine s!"  br label %{bfsLoopLbl}" st
    let st := emitLabel bfsDoneLbl st
    -- 3. Drop unreachable elements in old arena (if `tyOwnsHeap prog elemTy`)
    let st :=
      if tyOwnsHeap prog elemTy then
        let preDropBlk := st.currentBlock
        let (dLoopLbl, s) := freshLbl "gc_drp_loop" st
        let (dBodyLbl, s) := freshLbl "gc_drp_body" s
        let (dKillLbl, s) := freshLbl "gc_drp_kill" s
        let (dNextLbl, s) := freshLbl "gc_drp_next" s
        let (dDoneLbl, s) := freshLbl "gc_drp_done" s
        let (diPhi, s) := freshReg "gcdi" s
        let (dcond, s) := freshReg "gcdc" s
        let (dfwd, s) := freshReg "gcdf" s
        let (isDead, s) := freshReg "gcdd" s
        let (dslot, s) := freshReg "gcds" s
        let (dval, s) := freshReg "gcdv" s
        let (dni, s) := freshReg "gcdni" s
        let s := emitLine s!"  br label %{dLoopLbl}" s
        let s := emitLabel dLoopLbl s
        let s := emitLine s!"  {diPhi} = phi i64 [ 0, %{preDropBlk} ], [ {dni}, %{dNextLbl} ]" s
        let s := emitLine s!"  {dcond} = icmp slt i64 {diPhi}, {oldLen}" s
        let s := emitLine s!"  br i1 {dcond}, label %{dBodyLbl}, label %{dDoneLbl}" s
        let s := emitLabel dBodyLbl s
        let s := emitLine s!"  {dfwd} = call i64 @xylem_gc_bfs_fwd_at(ptr {bfs}, i64 {diPhi})" s
        let s := emitLine s!"  {isDead} = icmp slt i64 {dfwd}, 0" s
        let s := emitLine s!"  br i1 {isDead}, label %{dKillLbl}, label %{dNextLbl}" s
        let s := emitLabel dKillLbl s
        let s := emitLine s!"  {dslot} = call ptr @xylem_arena_slot_ptr(ptr {gcStr}, i64 {diPhi})" s
        let s := emitLine s!"  {dval} = load {elemLlvm}, ptr {dslot}" s
        let s := emitLine s!"  call void {llvmDropName elemTy}({elemLlvm} {dval})" s
        let s := emitLine s!"  br label %{dNextLbl}" s
        let s := emitLabel dNextLbl s
        let s := emitLine s!"  {dni} = add i64 {diPhi}, 1" s
        let s := emitLine s!"  br label %{dLoopLbl}" s
        emitLabel dDoneLbl s
      else st
    -- 4. Move & remap reachable nodes into `newGc`
    let (liveCnt, st) := freshReg "gclive" st
    let (dummyId, st) := emitEntryAlloca "gcdid" "i64" st
    let st := emitLine s!"  {liveCnt} = call i64 @xylem_gc_bfs_live_count(ptr {bfs})" st
    let preCopyBlk := st.currentBlock
    let (cpLoopLbl, st) := freshLbl "gc_cp_loop" st
    let (cpBodyLbl, st) := freshLbl "gc_cp_body" st
    let (cpDoneLbl, st) := freshLbl "gc_cp_done" st
    let (kiPhi, st) := freshReg "gcki" st
    let (kcond, st) := freshReg "gckc" st
    let (oldIdx, st) := freshReg "gcoi" st
    let (oslot, st) := freshReg "gcos" st
    let (oval, st) := freshReg "gcov" st
    let (nval, st) := freshReg "gcnv" st
    let (nslot, st) := freshReg "gcns" st
    let (kni, st) := freshReg "gckni" st
    let st := emitLine s!"  br label %{cpLoopLbl}" st
    let st := emitLabel cpLoopLbl st
    let st := emitLine s!"  {kiPhi} = phi i64 [ 0, %{preCopyBlk} ], [ {kni}, %{cpBodyLbl} ]" st
    let st := emitLine s!"  {kcond} = icmp slt i64 {kiPhi}, {liveCnt}" st
    let st := emitLine s!"  br i1 {kcond}, label %{cpBodyLbl}, label %{cpDoneLbl}" st
    let st := emitLabel cpBodyLbl st
    let st := emitLine s!"  {oldIdx} = call i64 @xylem_gc_bfs_order_at(ptr {bfs}, i64 {kiPhi})" st
    let st := emitLine s!"  {oslot} = call ptr @xylem_arena_slot_ptr(ptr {gcStr}, i64 {oldIdx})" st
    let st := emitLine s!"  {oval} = load {elemLlvm}, ptr {oslot}" st
    let (rmClo, st) := emitAllocStruct "{ ptr, ptr }" st
    let st := emitStoreField "{ ptr, ptr }" rmClo 0 "ptr" "@xy_vtab_gc_remap" st
    let st := emitStoreField "{ ptr, ptr }" rmClo 1 "ptr" bfs st
    let (rmVtab, st) := emitLoadField "{ ptr, ptr }" rmFnStr 0 "ptr" st
    let (rmEnv, st) := emitLoadField "{ ptr, ptr }" rmFnStr 1 "ptr" st
    let (rmCall, st) := emitLoadField "{ ptr, ptr, ptr }" rmVtab 0 "ptr" st
    let st := emitLine s!"  {nval} = call {elemLlvm} {rmCall}(ptr {rmEnv}, {elemLlvm} {oval}, ptr {rmClo})" st
    let st := emitLine s!"  {nslot} = call ptr @xylem_arena_alloc_slot(ptr {newGc}, ptr {dummyId})" st
    let st := emitLine s!"  store {elemLlvm} {nval}, ptr {nslot}" st
    let st := emitLine s!"  {kni} = add i64 {kiPhi}, 1" st
    let st := emitLine s!"  br label %{cpLoopLbl}" st
    let st := emitLabel cpDoneLbl st
    -- 5. Remap `roots` array in-place to packed 8B `i64` handles `[newUid | newIdx]`
    let preMapBlk := st.currentBlock
    let (mpLoopLbl, st) := freshLbl "gc_mp_loop" st
    let (mpBodyLbl, st) := freshLbl "gc_mp_body" st
    let (mpDoneLbl, st) := freshLbl "gc_mp_done" st
    let (miPhi, st) := freshReg "gcmi" st
    let (mcond, st) := freshReg "gcmc" st
    let (mslot, st) := freshReg "gcms" st
    let (mid, st) := freshReg "gcmid" st
    let (mnid, st) := freshReg "gcmnid" st
    let (mni, st) := freshReg "gcmni" st
    let st := emitLine s!"  br label %{mpLoopLbl}" st
    let st := emitLabel mpLoopLbl st
    let st := emitLine s!"  {miPhi} = phi i64 [ 0, %{preMapBlk} ], [ {mni}, %{mpBodyLbl} ]" st
    let st := emitLine s!"  {mcond} = icmp slt i64 {miPhi}, {rlen}" st
    let st := emitLine s!"  br i1 {mcond}, label %{mpBodyLbl}, label %{mpDoneLbl}" st
    let st := emitLabel mpBodyLbl st
    let st := emitLine s!"  {mslot} = call ptr @xylem_arr_slot_ptr(ptr {rootsStr}, i64 {miPhi})" st
    let st := emitLine s!"  {mid} = load i64, ptr {mslot}" st
    let st := emitLine s!"  {mnid} = call i64 @xylem_gc_bfs_remap(ptr {bfs}, i64 {mid})" st
    let st := emitLine s!"  store i64 {mnid}, ptr {mslot}" st
    let st := emitLine s!"  {mni} = add i64 {miPhi}, 1" st
    let st := emitLine s!"  br label %{mpLoopLbl}" st
    let st := emitLabel mpDoneLbl st
    -- 6. Free scratch BFS table, old arena slabs, and consumed closures
    let st := emitLine s!"  call void @xylem_gc_bfs_free(ptr {bfs})" st
    let st := emitLine s!"  call void @xylem_arena_free(ptr {gcStr})" st
    let st := emitLine s!"  call void {llvmDropName chFnAtom.ty}(ptr {chFnStr})" st
    let st := emitLine s!"  call void {llvmDropName rmFnAtom.ty}(ptr {rmFnStr})" st
    .ok (emitMakePair "ptr" newGc "ptr" rootsStr st)
  | .parJoin, [fAtom, gAtom] => do
    let (aTy, bTy) <-
      match retTy with
      | .tuple [a, b] => .ok (a, b)
      | _ => .error "unexpected return type for Par.join"
    let aLlvm <- llvmTyChecked prog aTy
    let bLlvm <- llvmTyChecked prog bTy
    let fStr <- renderAtom vmap fAtom
    let gStr <- renderAtom vmap gAtom
    let ctx1Ty := llvmStructTy ["ptr", aLlvm]
    let ctx2Ty := llvmStructTy ["ptr", bLlvm]
    let (ctx1, st) := emitEntryAlloca "pjctx1" ctx1Ty st
    let (ctx2, st) := emitEntryAlloca "pjctx2" ctx2Ty st
    let st := emitStoreField ctx1Ty ctx1 0 "ptr" fStr st
    let st := emitStoreField ctx2Ty ctx2 0 "ptr" gStr st
    let st := emitLine s!"  call void @xylem_par_join_run(ptr {llvmParJoinThunkName aTy}, ptr {ctx1}, ptr {llvmParJoinThunkName bTy}, ptr {ctx2})" st
    let (resA, st) := emitLoadField ctx1Ty ctx1 1 aLlvm st
    let (resB, st) := emitLoadField ctx2Ty ctx2 1 bLlvm st
    let st := emitLine s!"  call void {llvmDropName fAtom.ty}(ptr {fStr})" st
    let st := emitLine s!"  call void {llvmDropName gAtom.ty}(ptr {gStr})" st
    .ok (emitMakePair aLlvm resA bLlvm resB st)
  | .parMap, [arrAtom, fAtom] => do
    let inElemTy <-
      match arrAtom.ty.unborrow with
      | .array e => .ok e
      | _ => .error "Par.map input must be &Array a"
    let outElemTy <-
      match retTy with
      | .array e => .ok e
      | _ => .error "unexpected return type for Par.map"
    let _ <- llvmTyChecked prog inElemTy
    let outLlvm <- llvmTyChecked prog outElemTy
    let arrStr <- renderAtom vmap arrAtom
    let fStr <- renderAtom vmap fAtom
    let (lenR, st) := emitArrLen arrStr st
    let (osz, st) := emitSizeOf outLlvm st
    let (outArr, st) := freshReg "pmout" st
    let ctxTy := "{ ptr, ptr, ptr }"
    let (ctx, st) := emitEntryAlloca "pmctx" ctxTy st
    let st := emitLine s!"  {outArr} = call ptr @xylem_arr_new_filled_zero(i64 {osz}, i64 {lenR})" st
    let st := emitStoreField ctxTy ctx 0 "ptr" arrStr st
    let st := emitStoreField ctxTy ctx 1 "ptr" outArr st
    let st := emitStoreField ctxTy ctx 2 "ptr" fStr st
    let st := emitLine s!"  call void @xylem_par_for(i64 {lenR}, ptr {llvmParMapChunkName inElemTy outElemTy}, ptr {ctx})" st
    let st := emitLine s!"  call void {llvmDropName fAtom.ty}(ptr {fStr})" st
    .ok (outArr, st)
  | .taskScope, [bodyAtom] => do
    let resLlvm <- llvmTyChecked prog retTy
    let bodyStr <- renderAtom vmap bodyAtom
    let (sc, st) := freshReg "tscope" st
    let st := emitLine s!"  {sc} = call ptr @xylem_scope_new()" st
    let (vtab, st) := emitLoadField "{ ptr, ptr }" bodyStr 0 "ptr" st
    let (env, st) := emitLoadField "{ ptr, ptr }" bodyStr 1 "ptr" st
    let (callFn, st) := emitLoadField "{ ptr, ptr, ptr }" vtab 0 "ptr" st
    let pairTy := llvmStructTy ["ptr", resLlvm]
    let (pairVal, st) := freshReg "tspair" st
    let (scOut, st) := freshReg "tssc" st
    let (resVal, st) := freshReg "tsres" st
    let st := emitLine s!"  {pairVal} = call {pairTy} {callFn}(ptr {env}, ptr {sc})" st
    let st := emitLine s!"  {scOut} = extractvalue {pairTy} {pairVal}, 0" st
    let st := emitLine s!"  {resVal} = extractvalue {pairTy} {pairVal}, 1" st
    -- Join all spawned worker threads BEFORE dropping `bodyFn` (so captures of `bodyFn` outlive workers!).
    let st := emitLine s!"  call void @xylem_scope_join_and_free(ptr {scOut})" st
    let st := emitLine s!"  call void {llvmDropName bodyAtom.ty}(ptr {bodyStr})" st
    .ok (resVal, st)
  | .taskScopeWith, [envAtom, bodyAtom] => do
    let resLlvm <- llvmTyChecked prog retTy
    let envLlvm <- llvmTyChecked prog envAtom.ty
    let envStr <- renderAtom vmap envAtom
    let bodyStr <- renderAtom vmap bodyAtom
    let (sc, st) := freshReg "tscope" st
    let st := emitLine s!"  {sc} = call ptr @xylem_scope_new()" st
    let (vtab, st) := emitLoadField "{ ptr, ptr }" bodyStr 0 "ptr" st
    let (env, st) := emitLoadField "{ ptr, ptr }" bodyStr 1 "ptr" st
    let (callFn, st) := emitLoadField "{ ptr, ptr, ptr }" vtab 0 "ptr" st
    let pairTy := llvmStructTy ["ptr", resLlvm]
    let (pairVal, st) := freshReg "tspair" st
    let (scOut, st) := freshReg "tssc" st
    let (resVal, st) := freshReg "tsres" st
    let st := emitLine s!"  {pairVal} = call {pairTy} {callFn}(ptr {env}, ptr {sc}, {envLlvm} {envStr})" st
    let st := emitLine s!"  {scOut} = extractvalue {pairTy} {pairVal}, 0" st
    let st := emitLine s!"  {resVal} = extractvalue {pairTy} {pairVal}, 1" st
    let st := emitLine s!"  call void @xylem_scope_join_and_free(ptr {scOut})" st
    let st := emitLine s!"  call void {llvmDropName bodyAtom.ty}(ptr {bodyStr})" st
    .ok (resVal, st)
  | .taskSpawn, [scAtom, payloadAtom, fnAtom] => do
    let pLlvm <- llvmTyChecked prog payloadAtom.ty
    let scStr <- renderAtom vmap scAtom
    let payloadStr <- renderAtom vmap payloadAtom
    let fnStr <- renderAtom vmap fnAtom
    let ctxTy := llvmStructTy ["ptr", pLlvm]
    let (ctx, st) := emitAllocStruct ctxTy st
    let st := emitStoreField ctxTy ctx 0 "ptr" fnStr st
    let st := emitStoreField ctxTy ctx 1 pLlvm payloadStr st
    let st := emitLine s!"  call void @xylem_scope_spawn(ptr {scStr}, ptr {llvmTaskSpawnRunnerName payloadAtom.ty fnAtom.ty}, ptr {ctx})" st
    .ok (scStr, st)
  | .chanSelect2, [r1Atom, r2Atom]
  | .chanSelect2Timeout, [r1Atom, r2Atom, _] => do
    let (tyA, tyB, selName) <-
      match retTy with
      | .tuple [.receiver a, .receiver b, .adt n] => .ok (a, b, n)
      | _ => .error "unexpected return type for Channel.select2"
    let aLlvm <- llvmTyChecked prog tyA
    let bLlvm <- llvmTyChecked prog tyB
    let selLlvm <- llvmTyChecked prog (.adt selName)
    let r1Str <- renderAtom vmap r1Atom
    let r2Str <- renderAtom vmap r2Atom
    let (hasTo, msStr) <-
      match op, args with
      | .chanSelect2Timeout, [_, _, msAtom] => do
        let ms <- renderAtom vmap msAtom
        .ok ("true", ms)
      | _, _ => .ok ("false", "0")
    let (slotA, st) := emitEntryAlloca "s2a" aLlvm st
    let (slotB, st) := emitEntryAlloca "s2b" bLlvm st
    let (stReg, st) := freshReg "s2st" st
    let (fLbl, st) := freshLbl "s2_first" st
    let (sLbl, st) := freshLbl "s2_second" st
    let (fcLbl, st) := freshLbl "s2_fcls" st
    let (scLbl, st) := freshLbl "s2_scls" st
    let (bcLbl, st) := freshLbl "s2_bcls" st
    let (toLbl, st) := freshLbl "s2_to" st
    let (mergeLbl, st) := freshLbl "s2_merge" st
    let st := emitLine s!"  {stReg} = call i32 @xylem_chan_select2(ptr {r1Str}, ptr {r2Str}, i1 zeroext {hasTo}, i64 {msStr}, ptr {slotA}, ptr {slotB})" st
    let st := emitLine s!"  switch i32 {stReg}, label %{toLbl} [ i32 0, label %{fLbl}  i32 1, label %{sLbl}  i32 2, label %{fcLbl}  i32 3, label %{scLbl}  i32 4, label %{bcLbl} ]" st
    let st := emitLabel fLbl st
    let (valA, st) := freshReg "s2va" st
    let st := emitLine s!"  {valA} = load {aLlvm}, ptr {slotA}" st
    let (v0, st) <- emitMakeCtor prog selName 0 [(aLlvm, valA)] st
    let fEnd := st.currentBlock
    let st := emitLine s!"  br label %{mergeLbl}" st
    let st := emitLabel sLbl st
    let (valB, st) := freshReg "s2vb" st
    let st := emitLine s!"  {valB} = load {bLlvm}, ptr {slotB}" st
    let (v1, st) <- emitMakeCtor prog selName 1 [(bLlvm, valB)] st
    let sEnd := st.currentBlock
    let st := emitLine s!"  br label %{mergeLbl}" st
    let st := emitLabel fcLbl st
    let (v2, st) <- emitMakeCtor prog selName 2 [] st
    let fcEnd := st.currentBlock
    let st := emitLine s!"  br label %{mergeLbl}" st
    let st := emitLabel scLbl st
    let (v3, st) <- emitMakeCtor prog selName 3 [] st
    let scEnd := st.currentBlock
    let st := emitLine s!"  br label %{mergeLbl}" st
    let st := emitLabel bcLbl st
    let (v4, st) <- emitMakeCtor prog selName 4 [] st
    let bcEnd := st.currentBlock
    let st := emitLine s!"  br label %{mergeLbl}" st
    let st := emitLabel toLbl st
    let (v5, st) <- emitMakeCtor prog selName 5 [] st
    let toEnd := st.currentBlock
    let st := emitLine s!"  br label %{mergeLbl}" st
    let st := emitLabel mergeLbl st
    let (phiR, st) := freshReg "s2phi" st
    let st := emitLine s!"  {phiR} = phi {selLlvm} [ {v0}, %{fEnd} ], [ {v1}, %{sEnd} ], [ {v2}, %{fcEnd} ], [ {v3}, %{scEnd} ], [ {v4}, %{bcEnd} ], [ {v5}, %{toEnd} ]" st
    .ok (emitMakeTriple "ptr" r1Str "ptr" r2Str selLlvm phiR st)
  | .consoleReadLineCancel, [cAtom, tokAtom, msAtom] => do
    let resName <- match retTy with | .tuple [_, .adt n] => .ok n | _ => .error "unexpected return type for Console.readLineCancel"
    let resLlvm <- llvmTyChecked prog (.adt resName)
    let cStr <- renderAtom vmap cAtom
    let tokStr <- renderAtom vmap tokAtom
    let msStr <- renderAtom vmap msAtom
    let (errSlot, st) := emitEntryAlloca "rlcerrp" "i64" st
    let (rawTok, st) := freshReg "rlctok" st
    let (sPtr, st) := freshReg "rlcstr" st
    let (errVal, st) := freshReg "rlcerr" st
    let st := emitLine s!"  {rawTok} = extractvalue \{ i64 } {tokStr}, 0" st
    let st := emitLine s!"  {sPtr} = call ptr @xylem_console_read_line_cancel(i64 {rawTok}, i64 {msStr}, ptr {errSlot})" st
    let st := emitLine s!"  {errVal} = load i64, ptr {errSlot}" st
    let (resVal, st) <- emitResultPtrNonNull prog resName sPtr errVal true st
    .ok (emitMakePair "i8" cStr resLlvm resVal st)
  | .processRunCancel, [progAtom, argvAtom, tokAtom, msAtom] => do
    let resName <- match retTy with | .adt n => .ok n | _ => .error "unexpected return type for Process.runCancel"
    let resLlvm <- llvmTyChecked prog (.adt resName)
    let progStr <- renderAtom vmap progAtom
    let argvStr <- renderAtom vmap argvAtom
    let tokStr <- renderAtom vmap tokAtom
    let msStr <- renderAtom vmap msAtom
    let tupLlvm := llvmStructTy ["i64", "ptr", "ptr"]
    let (codeSlot, st) := emitEntryAlloca "prccode" "i64" st
    let (outSlot, st) := emitEntryAlloca "prcout" "ptr" st
    let (errStrSlot, st) := emitEntryAlloca "prcerr" "ptr" st
    let (errCode, st) := freshReg "prcrc" st
    let (isOk, st) := freshReg "prcok" st
    let (okLbl, st) := freshLbl "prc_ok" st
    let (errLbl, st) := freshLbl "prc_err" st
    let (mergeLbl, st) := freshLbl "prc_merge" st
    let (rawTok, st) := freshReg "prctok" st
    let st := emitLine s!"  {rawTok} = extractvalue \{ i64 } {tokStr}, 0" st
    let st := emitLine s!"  {errCode} = call i64 @xylem_process_run_cancel(ptr {progStr}, ptr {argvStr}, i64 {rawTok}, i64 {msStr}, ptr {codeSlot}, ptr {outSlot}, ptr {errStrSlot})" st
    let st := emitLine s!"  {isOk} = icmp eq i64 {errCode}, 0" st
    let st := emitLine s!"  br i1 {isOk}, label %{okLbl}, label %{errLbl}" st
    let st := emitLabel okLbl st
    let (cVal, st) := freshReg "prcc" st
    let (oVal, st) := freshReg "prco" st
    let (eVal, st) := freshReg "prce" st
    let (t1, st) := freshReg "prct1" st
    let (t2, st) := freshReg "prct2" st
    let (t3, st) := freshReg "prct3" st
    let st := emitLine s!"  {cVal} = load i64, ptr {codeSlot}" st
    let st := emitLine s!"  {oVal} = load ptr, ptr {outSlot}" st
    let st := emitLine s!"  {eVal} = load ptr, ptr {errStrSlot}" st
    let st := emitLine s!"  {t1} = insertvalue {tupLlvm} undef, i64 {cVal}, 0" st
    let st := emitLine s!"  {t2} = insertvalue {tupLlvm} {t1}, ptr {oVal}, 1" st
    let st := emitLine s!"  {t3} = insertvalue {tupLlvm} {t2}, ptr {eVal}, 2" st
    let (okVal, st) <- emitMakeCtor prog resName 1 [(tupLlvm, t3)] st
    let okEnd := st.currentBlock
    let st := emitLine s!"  br label %{mergeLbl}" st
    let st := emitLabel errLbl st
    let (ioTy, ioVal, st) <- emitIoErrorFromCode prog errCode st
    let (errValR, st) <- emitMakeCtor prog resName 0 [(ioTy, ioVal)] st
    let errEnd := st.currentBlock
    let st := emitLine s!"  br label %{mergeLbl}" st
    let st := emitLabel mergeLbl st
    let (phiR, st) := freshReg "prcphi" st
    let st := emitLine s!"  {phiR} = phi {resLlvm} [ {okVal}, %{okEnd} ], [ {errValR}, %{errEnd} ]" st
    .ok (phiR, st)
  | .processRunBytes, [progAtom, argvAtom, cwdAtom, envAtom, inAtom, tokAtom, msAtom] => do
    let resName <- match retTy with | .adt n => .ok n | _ => .error "unexpected return type for Process.runBytes"
    let resLlvm <- llvmTyChecked prog (.adt resName)
    let progStr <- renderAtom vmap progAtom
    let argvStr <- renderAtom vmap argvAtom
    let cwdStr <- renderAtom vmap cwdAtom
    let envStr <- renderAtom vmap envAtom
    let inStr <- renderAtom vmap inAtom
    let tokStr <- renderAtom vmap tokAtom
    let msStr <- renderAtom vmap msAtom
    let tupLlvm := llvmStructTy ["i64", "ptr", "ptr"]
    let (codeSlot, st) := emitEntryAlloca "prbcode" "i64" st
    let (outSlot, st) := emitEntryAlloca "prbout" "ptr" st
    let (errSlot, st) := emitEntryAlloca "prberr" "ptr" st
    let (errCode, st) := freshReg "prbrc" st
    let (isOk, st) := freshReg "prbok" st
    let (okLbl, st) := freshLbl "prb_ok" st
    let (errLbl, st) := freshLbl "prb_err" st
    let (mergeLbl, st) := freshLbl "prb_merge" st
    let (rawTok, st) := freshReg "prbtok" st
    let st := emitLine s!"  {rawTok} = extractvalue \{ i64 } {tokStr}, 0" st
    let st := emitLine s!"  {errCode} = call i64 @xylem_process_run_bytes(ptr {progStr}, ptr {argvStr}, ptr {cwdStr}, ptr {envStr}, ptr {inStr}, i64 {rawTok}, i64 {msStr}, ptr {codeSlot}, ptr {outSlot}, ptr {errSlot})" st
    let st := emitLine s!"  {isOk} = icmp eq i64 {errCode}, 0" st
    let st := emitLine s!"  br i1 {isOk}, label %{okLbl}, label %{errLbl}" st
    let st := emitLabel okLbl st
    let (cVal, st) := freshReg "prbc" st
    let (oVal, st) := freshReg "prbo" st
    let (eVal, st) := freshReg "prbe" st
    let (t1, st) := freshReg "prbt1" st
    let (t2, st) := freshReg "prbt2" st
    let (t3, st) := freshReg "prbt3" st
    let st := emitLine s!"  {cVal} = load i64, ptr {codeSlot}" st
    let st := emitLine s!"  {oVal} = load ptr, ptr {outSlot}" st
    let st := emitLine s!"  {eVal} = load ptr, ptr {errSlot}" st
    let st := emitLine s!"  {t1} = insertvalue {tupLlvm} undef, i64 {cVal}, 0" st
    let st := emitLine s!"  {t2} = insertvalue {tupLlvm} {t1}, ptr {oVal}, 1" st
    let st := emitLine s!"  {t3} = insertvalue {tupLlvm} {t2}, ptr {eVal}, 2" st
    let (okVal, st) <- emitMakeCtor prog resName 1 [(tupLlvm, t3)] st
    let okEnd := st.currentBlock
    let st := emitLine s!"  br label %{mergeLbl}" st
    let st := emitLabel errLbl st
    let (ioTy, ioVal, st) <- emitIoErrorFromCode prog errCode st
    let (errValR, st) <- emitMakeCtor prog resName 0 [(ioTy, ioVal)] st
    let errEnd := st.currentBlock
    let st := emitLine s!"  br label %{mergeLbl}" st
    let st := emitLabel mergeLbl st
    let (phiR, st) := freshReg "prbphi" st
    let st := emitLine s!"  {phiR} = phi {resLlvm} [ {okVal}, %{okEnd} ], [ {errValR}, %{errEnd} ]" st
    .ok (phiR, st)
  | .processSpawn, [progAtom, argvAtom, cwdAtom, envAtom] => do
    let resName <- match retTy with | .adt n => .ok n | _ => .error "unexpected return type for Process.spawn"
    let resLlvm <- llvmTyChecked prog (.adt resName)
    let progStr <- renderAtom vmap progAtom
    let argvStr <- renderAtom vmap argvAtom
    let cwdStr <- renderAtom vmap cwdAtom
    let envStr <- renderAtom vmap envAtom
    let (errSlot, st) := emitEntryAlloca "psperrp" "i64" st
    let (h, st) := freshReg "psph" st
    let (errVal, st) := freshReg "psperr" st
    let (isOk, st) := freshReg "pspok" st
    let (okLbl, st) := freshLbl "psp_ok" st
    let (errLbl, st) := freshLbl "psp_err" st
    let (mergeLbl, st) := freshLbl "psp_merge" st
    let st := emitLine s!"  {h} = call i64 @xylem_process_spawn(ptr {progStr}, ptr {argvStr}, ptr {cwdStr}, ptr {envStr}, ptr {errSlot})" st
    let st := emitLine s!"  {errVal} = load i64, ptr {errSlot}" st
    let st := emitLine s!"  {isOk} = icmp eq i64 {errVal}, 0" st
    let st := emitLine s!"  br i1 {isOk}, label %{okLbl}, label %{errLbl}" st
    let st := emitLabel okLbl st
    let (w, st) := freshReg "pspw" st
    let st := emitLine s!"  {w} = insertvalue \{ i64 } undef, i64 {h}, 0" st
    let (okVal, st) <- emitMakeCtor prog resName 1 [("{ i64 }", w)] st
    let okEnd := st.currentBlock
    let st := emitLine s!"  br label %{mergeLbl}" st
    let st := emitLabel errLbl st
    let (ioTy, ioVal, st) <- emitIoErrorFromCode prog errVal st
    let (errValR, st) <- emitMakeCtor prog resName 0 [(ioTy, ioVal)] st
    let errEnd := st.currentBlock
    let st := emitLine s!"  br label %{mergeLbl}" st
    let st := emitLabel mergeLbl st
    let (phiR, st) := freshReg "pspphi" st
    let st := emitLine s!"  {phiR} = phi {resLlvm} [ {okVal}, %{okEnd} ], [ {errValR}, %{errEnd} ]" st
    .ok (phiR, st)
  | .processWriteStdin, [chAtom, bsAtom] => do
    let resName <- match retTy with | .adt n => .ok n | _ => .error "unexpected return type for Process.writeStdin"
    let resLlvm <- llvmTyChecked prog (.adt resName)
    let chStr <- renderAtom vmap chAtom
    let bsStr <- renderAtom vmap bsAtom
    let (rawCh, st) := freshReg "pwsraw" st
    let (wrSlot, st) := emitEntryAlloca "pwswr" "i64" st
    let (errCode, st) := freshReg "pwsrc" st
    let (isOk, st) := freshReg "pwsok" st
    let (okLbl, st) := freshLbl "pws_ok" st
    let (errLbl, st) := freshLbl "pws_err" st
    let (mergeLbl, st) := freshLbl "pws_merge" st
    let st := emitLine s!"  {rawCh} = extractvalue \{ i64 } {chStr}, 0" st
    let st := emitLine s!"  {errCode} = call i64 @xylem_process_write_stdin(i64 {rawCh}, ptr {bsStr}, ptr {wrSlot})" st
    let st := emitLine s!"  {isOk} = icmp eq i64 {errCode}, 0" st
    let st := emitLine s!"  br i1 {isOk}, label %{okLbl}, label %{errLbl}" st
    let st := emitLabel okLbl st
    let (wrVal, st) := freshReg "pwsv" st
    let st := emitLine s!"  {wrVal} = load i64, ptr {wrSlot}" st
    let (okVal, st) <- emitMakeCtor prog resName 1 [("i64", wrVal)] st
    let okEnd := st.currentBlock
    let st := emitLine s!"  br label %{mergeLbl}" st
    let st := emitLabel errLbl st
    let (ioTy, ioVal, st) <- emitIoErrorFromCode prog errCode st
    let (errValR, st) <- emitMakeCtor prog resName 0 [(ioTy, ioVal)] st
    let errEnd := st.currentBlock
    let st := emitLine s!"  br label %{mergeLbl}" st
    let st := emitLabel mergeLbl st
    let (phiR, st) := freshReg "pwsphi" st
    let st := emitLine s!"  {phiR} = phi {resLlvm} [ {okVal}, %{okEnd} ], [ {errValR}, %{errEnd} ]" st
    .ok (phiR, st)
  | .processCloseStdin, [chAtom] => do
    let chStr <- renderAtom vmap chAtom
    let (rawCh, st) := freshReg "pcsraw" st
    let st := emitLine s!"  {rawCh} = extractvalue \{ i64 } {chStr}, 0" st
    .ok ("0", emitLine s!"  call void @xylem_process_close_stdin(i64 {rawCh})" st)
  | .processReadStdout, [chAtom, nAtom, tokAtom, msAtom] => do
    let resName <- match retTy with | .adt n => .ok n | _ => .error "unexpected return type for Process.readStdout"
    let chStr <- renderAtom vmap chAtom
    let nStr <- renderAtom vmap nAtom
    let tokStr <- renderAtom vmap tokAtom
    let msStr <- renderAtom vmap msAtom
    let (rawCh, st) := freshReg "proraw" st
    let (rawTok, st) := freshReg "protok" st
    let (errSlot, st) := emitEntryAlloca "proerrp" "i64" st
    let (arrPtr, st) := freshReg "proarr" st
    let (errVal, st) := freshReg "proerr" st
    let st := emitLine s!"  {rawCh} = extractvalue \{ i64 } {chStr}, 0" st
    let st := emitLine s!"  {rawTok} = extractvalue \{ i64 } {tokStr}, 0" st
    let st := emitLine s!"  {arrPtr} = call ptr @xylem_process_read_stdout(i64 {rawCh}, i64 {nStr}, i64 {rawTok}, i64 {msStr}, ptr {errSlot})" st
    let st := emitLine s!"  {errVal} = load i64, ptr {errSlot}" st
    emitResultPtrNonNull prog resName arrPtr errVal true st
  | .processReadStderr, [chAtom, nAtom, tokAtom, msAtom] => do
    let resName <- match retTy with | .adt n => .ok n | _ => .error "unexpected return type for Process.readStderr"
    let chStr <- renderAtom vmap chAtom
    let nStr <- renderAtom vmap nAtom
    let tokStr <- renderAtom vmap tokAtom
    let msStr <- renderAtom vmap msAtom
    let (rawCh, st) := freshReg "preraw" st
    let (rawTok, st) := freshReg "pretok" st
    let (errSlot, st) := emitEntryAlloca "preerrp" "i64" st
    let (arrPtr, st) := freshReg "prearr" st
    let (errVal, st) := freshReg "preerr" st
    let st := emitLine s!"  {rawCh} = extractvalue \{ i64 } {chStr}, 0" st
    let st := emitLine s!"  {rawTok} = extractvalue \{ i64 } {tokStr}, 0" st
    let st := emitLine s!"  {arrPtr} = call ptr @xylem_process_read_stderr(i64 {rawCh}, i64 {nStr}, i64 {rawTok}, i64 {msStr}, ptr {errSlot})" st
    let st := emitLine s!"  {errVal} = load i64, ptr {errSlot}" st
    emitResultPtrNonNull prog resName arrPtr errVal true st
  | .processKill, [chAtom] => do
    let resName <- match retTy with | .adt n => .ok n | _ => .error "unexpected return type for Process.kill"
    let chStr <- renderAtom vmap chAtom
    let (rawCh, st) := freshReg "pklraw" st
    let (errCode, st) := freshReg "pklrc" st
    let st := emitLine s!"  {rawCh} = extractvalue \{ i64 } {chStr}, 0" st
    let st := emitLine s!"  {errCode} = call i64 @xylem_process_kill(i64 {rawCh})" st
    emitResultUnitFromErr prog resName errCode true st
  | .processWaitCancel, [chAtom, tokAtom, msAtom] => do
    let resName <- match retTy with | .adt n => .ok n | _ => .error "unexpected return type for Process.waitCancel"
    let resLlvm <- llvmTyChecked prog (.adt resName)
    let chStr <- renderAtom vmap chAtom
    let tokStr <- renderAtom vmap tokAtom
    let msStr <- renderAtom vmap msAtom
    let (rawCh, st) := freshReg "pwcraw" st
    let (rawTok, st) := freshReg "pwctok" st
    let (codeSlot, st) := emitEntryAlloca "pwccode" "i64" st
    let (errCode, st) := freshReg "pwcrc" st
    let (isOk, st) := freshReg "pwcok" st
    let (okLbl, st) := freshLbl "pwc_ok" st
    let (errLbl, st) := freshLbl "pwc_err" st
    let (mergeLbl, st) := freshLbl "pwc_merge" st
    let st := emitLine s!"  {rawCh} = extractvalue \{ i64 } {chStr}, 0" st
    let st := emitLine s!"  {rawTok} = extractvalue \{ i64 } {tokStr}, 0" st
    let st := emitLine s!"  {errCode} = call i64 @xylem_process_wait_cancel(i64 {rawCh}, i64 {rawTok}, i64 {msStr}, ptr {codeSlot})" st
    let st := emitLine s!"  {isOk} = icmp eq i64 {errCode}, 0" st
    let st := emitLine s!"  br i1 {isOk}, label %{okLbl}, label %{errLbl}" st
    let st := emitLabel okLbl st
    let (codeVal, st) := freshReg "pwcv" st
    let st := emitLine s!"  {codeVal} = load i64, ptr {codeSlot}" st
    let (okVal, st) <- emitMakeCtor prog resName 1 [("i64", codeVal)] st
    let okEnd := st.currentBlock
    let st := emitLine s!"  br label %{mergeLbl}" st
    let st := emitLabel errLbl st
    let (ioTy, ioVal, st) <- emitIoErrorFromCode prog errCode st
    let (errValR, st) <- emitMakeCtor prog resName 0 [(ioTy, ioVal)] st
    let errEnd := st.currentBlock
    let st := emitLine s!"  br label %{mergeLbl}" st
    let st := emitLabel mergeLbl st
    let (phiR, st) := freshReg "pwcphi" st
    let st := emitLine s!"  {phiR} = phi {resLlvm} [ {okVal}, %{okEnd} ], [ {errValR}, %{errEnd} ]" st
    .ok (phiR, st)
  | .processClose, [chAtom] => do
    let chStr <- renderAtom vmap chAtom
    let (rawCh, st) := freshReg "pclraw" st
    let (codeVal, st) := freshReg "pclcode" st
    let st := emitLine s!"  {rawCh} = extractvalue \{ i64 } {chStr}, 0" st
    let st := emitLine s!"  {codeVal} = call i64 @xylem_process_close(i64 {rawCh})" st
    .ok (codeVal, st)
  | .dirCwd, [_] => do
    let resName <- match retTy with | .adt n => .ok n | _ => .error "unexpected return type for Dir.cwd"
    let (errSlot, st) := emitEntryAlloca "dcwde" "i64" st
    let (sPtr, st) := freshReg "dcwds" st
    let (errVal, st) := freshReg "dcwdev" st
    let st := emitLine s!"  {sPtr} = call ptr @xylem_dir_cwd(ptr {errSlot})" st
    let st := emitLine s!"  {errVal} = load i64, ptr {errSlot}" st
    emitResultPtrNonNull prog resName sPtr errVal true st
  | .fileIsDir, [pAtom] => do
    let pStr <- renderAtom vmap pAtom
    let (r, st) := freshReg "fisdir" st
    .ok (r, emitLine s!"  {r} = call zeroext i1 @xylem_file_is_dir(ptr {pStr})" st)
  | .fileStat, [pAtom] => do
    let resName <- match retTy with | .adt n => .ok n | _ => .error "unexpected return type for File.stat"
    let resLlvm <- llvmTyChecked prog (.adt resName)
    let pStr <- renderAtom vmap pAtom
    let statLlvm := llvmStructTy ["i1", "i1", "i1", "i64", "i64"]
    let (fSlot, st) := emitEntryAlloca "fstf" "i8" st
    let (dSlot, st) := emitEntryAlloca "fstd" "i8" st
    let (lSlot, st) := emitEntryAlloca "fstl" "i8" st
    let (szSlot, st) := emitEntryAlloca "fstsz" "i64" st
    let (mtSlot, st) := emitEntryAlloca "fstmt" "i64" st
    let (errCode, st) := freshReg "fstrc" st
    let (isOk, st) := freshReg "fstok" st
    let (okLbl, st) := freshLbl "fst_ok" st
    let (errLbl, st) := freshLbl "fst_err" st
    let (mergeLbl, st) := freshLbl "fst_merge" st
    let st := emitLine s!"  {errCode} = call i64 @xylem_file_stat(ptr {pStr}, ptr {fSlot}, ptr {dSlot}, ptr {lSlot}, ptr {szSlot}, ptr {mtSlot})" st
    let st := emitLine s!"  {isOk} = icmp eq i64 {errCode}, 0" st
    let st := emitLine s!"  br i1 {isOk}, label %{okLbl}, label %{errLbl}" st
    let st := emitLabel okLbl st
    let (fb, st) := freshReg "fstfb" st
    let (db, st) := freshReg "fstdb" st
    let (lb, st) := freshReg "fstlb" st
    let (f1, st) := freshReg "fstf1" st
    let (d1, st) := freshReg "fstd1" st
    let (l1, st) := freshReg "fstl1" st
    let (szv, st) := freshReg "fstszv" st
    let (mtv, st) := freshReg "fstmtv" st
    let (s1, st) := freshReg "fsts1" st
    let (s2, st) := freshReg "fsts2" st
    let (s3, st) := freshReg "fsts3" st
    let (s4, st) := freshReg "fsts4" st
    let (s5, st) := freshReg "fsts5" st
    let st := emitLine s!"  {fb} = load i8, ptr {fSlot}" st
    let st := emitLine s!"  {db} = load i8, ptr {dSlot}" st
    let st := emitLine s!"  {lb} = load i8, ptr {lSlot}" st
    let st := emitLine s!"  {f1} = icmp ne i8 {fb}, 0" st
    let st := emitLine s!"  {d1} = icmp ne i8 {db}, 0" st
    let st := emitLine s!"  {l1} = icmp ne i8 {lb}, 0" st
    let st := emitLine s!"  {szv} = load i64, ptr {szSlot}" st
    let st := emitLine s!"  {mtv} = load i64, ptr {mtSlot}" st
    let st := emitLine s!"  {s1} = insertvalue {statLlvm} undef, i1 {f1}, 0" st
    let st := emitLine s!"  {s2} = insertvalue {statLlvm} {s1}, i1 {d1}, 1" st
    let st := emitLine s!"  {s3} = insertvalue {statLlvm} {s2}, i1 {l1}, 2" st
    let st := emitLine s!"  {s4} = insertvalue {statLlvm} {s3}, i64 {szv}, 3" st
    let st := emitLine s!"  {s5} = insertvalue {statLlvm} {s4}, i64 {mtv}, 4" st
    let (okVal, st) <- emitMakeCtor prog resName 1 [(statLlvm, s5)] st
    let okEnd := st.currentBlock
    let st := emitLine s!"  br label %{mergeLbl}" st
    let st := emitLabel errLbl st
    let (ioTy, ioVal, st) <- emitIoErrorFromCode prog errCode st
    let (errValR, st) <- emitMakeCtor prog resName 0 [(ioTy, ioVal)] st
    let errEnd := st.currentBlock
    let st := emitLine s!"  br label %{mergeLbl}" st
    let st := emitLabel mergeLbl st
    let (phiR, st) := freshReg "fstphi" st
    let st := emitLine s!"  {phiR} = phi {resLlvm} [ {okVal}, %{okEnd} ], [ {errValR}, %{errEnd} ]" st
    .ok (phiR, st)
  | .fileSeek, [fAtom, offAtom] => do
    let resName <- match retTy with | .tuple [_, .adt n] => .ok n | _ => .error "unexpected return type for File.seek"
    let resLlvm <- llvmTyChecked prog (.adt resName)
    let fStr <- renderAtom vmap fAtom
    let offStr <- renderAtom vmap offAtom
    let (posSlot, st) := emitEntryAlloca "fskpos" "i64" st
    let (errCode, st) := freshReg "fskrc" st
    let (isOk, st) := freshReg "fskok" st
    let (okLbl, st) := freshLbl "fsk_ok" st
    let (errLbl, st) := freshLbl "fsk_err" st
    let (mergeLbl, st) := freshLbl "fsk_merge" st
    let st := emitLine s!"  {errCode} = call i64 @xylem_file_seek(ptr {fStr}, i64 {offStr}, ptr {posSlot})" st
    let st := emitLine s!"  {isOk} = icmp eq i64 {errCode}, 0" st
    let st := emitLine s!"  br i1 {isOk}, label %{okLbl}, label %{errLbl}" st
    let st := emitLabel okLbl st
    let (posVal, st) := freshReg "fskv" st
    let st := emitLine s!"  {posVal} = load i64, ptr {posSlot}" st
    let (okVal, st) <- emitMakeCtor prog resName 1 [("i64", posVal)] st
    let okEnd := st.currentBlock
    let st := emitLine s!"  br label %{mergeLbl}" st
    let st := emitLabel errLbl st
    let (ioTy, ioVal, st) <- emitIoErrorFromCode prog errCode st
    let (errValR, st) <- emitMakeCtor prog resName 0 [(ioTy, ioVal)] st
    let errEnd := st.currentBlock
    let st := emitLine s!"  br label %{mergeLbl}" st
    let st := emitLabel mergeLbl st
    let (phiR, st) := freshReg "fskphi" st
    let st := emitLine s!"  {phiR} = phi {resLlvm} [ {okVal}, %{okEnd} ], [ {errValR}, %{errEnd} ]" st
    .ok (emitMakePair "ptr" fStr resLlvm phiR st)
  | .fileTryLock, [fAtom] => do
    let resName <- match retTy with | .tuple [_, .adt n] => .ok n | _ => .error "unexpected return type for File.tryLock"
    let resLlvm <- llvmTyChecked prog (.adt resName)
    let fStr <- renderAtom vmap fAtom
    let (lkSlot, st) := emitEntryAlloca "ftlk" "i8" st
    let (errCode, st) := freshReg "ftlkrc" st
    let (isOk, st) := freshReg "ftlkok" st
    let (okLbl, st) := freshLbl "ftlk_ok" st
    let (errLbl, st) := freshLbl "ftlk_err" st
    let (mergeLbl, st) := freshLbl "ftlk_merge" st
    let st := emitLine s!"  {errCode} = call i64 @xylem_file_try_lock(ptr {fStr}, ptr {lkSlot})" st
    let st := emitLine s!"  {isOk} = icmp eq i64 {errCode}, 0" st
    let st := emitLine s!"  br i1 {isOk}, label %{okLbl}, label %{errLbl}" st
    let st := emitLabel okLbl st
    let (lkB, st) := freshReg "ftlkb" st
    let (lk1, st) := freshReg "ftlk1" st
    let st := emitLine s!"  {lkB} = load i8, ptr {lkSlot}" st
    let st := emitLine s!"  {lk1} = icmp ne i8 {lkB}, 0" st
    let (okVal, st) <- emitMakeCtor prog resName 1 [("i1", lk1)] st
    let okEnd := st.currentBlock
    let st := emitLine s!"  br label %{mergeLbl}" st
    let st := emitLabel errLbl st
    let (ioTy, ioVal, st) <- emitIoErrorFromCode prog errCode st
    let (errValR, st) <- emitMakeCtor prog resName 0 [(ioTy, ioVal)] st
    let errEnd := st.currentBlock
    let st := emitLine s!"  br label %{mergeLbl}" st
    let st := emitLabel mergeLbl st
    let (phiR, st) := freshReg "ftlkphi" st
    let st := emitLine s!"  {phiR} = phi {resLlvm} [ {okVal}, %{okEnd} ], [ {errValR}, %{errEnd} ]" st
    .ok (emitMakePair "ptr" fStr resLlvm phiR st)
  | .envAll, [_] => do
    let resName <- match retTy with | .adt n => .ok n | _ => .error "unexpected return type for Env.all"
    let (errSlot, st) := emitEntryAlloca "envae" "i64" st
    let (arrPtr, st) := freshReg "envaa" st
    let (errVal, st) := freshReg "envaev" st
    let st := emitLine s!"  {arrPtr} = call ptr @xylem_env_all(ptr {errSlot})" st
    let st := emitLine s!"  {errVal} = load i64, ptr {errSlot}" st
    emitResultPtrNonNull prog resName arrPtr errVal true st
  | .trapCatchPure, [envAtom, fnAtom] => do
    let resName <- match retTy with | .adt n => .ok n | _ => .error "unexpected return type for Trap.catchPure"
    let okTy <- match fnAtom.ty.unborrow with | .fn _ r => .ok r | _ => .error "unexpected callback type for Trap.catchPure"
    let resLlvm <- llvmTyChecked prog (.adt resName)
    let argLlvm <- llvmTyChecked prog envAtom.ty
    let okLlvm <- llvmTyChecked prog okTy
    let envStr <- renderAtom vmap envAtom
    let fnStr <- renderAtom vmap fnAtom
    let (argSlot, st) := emitEntryAlloca "tcparg" argLlvm st
    let (outSlot, st) := emitEntryAlloca "tcpout" okLlvm st
    let (errSlot, st) := emitEntryAlloca "tcperr" "ptr" st
    let (okReg, st) := freshReg "tcpok" st
    let (okLbl, st) := freshLbl "tcp_ok" st
    let (errLbl, st) := freshLbl "tcp_err" st
    let (mergeLbl, st) := freshLbl "tcp_merge" st
    let st := emitLine s!"  store {argLlvm} {envStr}, ptr {argSlot}" st
    let st := emitLine s!"  {okReg} = call zeroext i1 @xylem_trap_catch_pure(ptr {llvmTrapCatchRunnerName envAtom.ty okTy}, ptr {fnStr}, ptr {argSlot}, ptr {outSlot}, ptr {errSlot})" st
    let st := emitLine s!"  call void {llvmDropName fnAtom.ty}(ptr {fnStr})" st
    let st := emitLine s!"  br i1 {okReg}, label %{okLbl}, label %{errLbl}" st
    let st := emitLabel okLbl st
    let (okValRaw, st) := freshReg "tcpv" st
    let st := emitLine s!"  {okValRaw} = load {okLlvm}, ptr {outSlot}" st
    let (okVal, st) <- emitMakeCtor prog resName 1 [(okLlvm, okValRaw)] st
    let okEnd := st.currentBlock
    let st := emitLine s!"  br label %{mergeLbl}" st
    let st := emitLabel errLbl st
    let (errStrPtr, st) := freshReg "tcpe" st
    let st := emitLine s!"  {errStrPtr} = load ptr, ptr {errSlot}" st
    let (errVal, st) <- emitMakeCtor prog resName 0 [("ptr", errStrPtr)] st
    let errEnd := st.currentBlock
    let st := emitLine s!"  br label %{mergeLbl}" st
    let st := emitLabel mergeLbl st
    let (phiR, st) := freshReg "tcpphi" st
    let st := emitLine s!"  {phiR} = phi {resLlvm} [ {okVal}, %{okEnd} ], [ {errVal}, %{errEnd} ]" st
    .ok (phiR, st)
  | .arrayPop, [arrAtom] => do
    let (elemTy, mbName) <-
      match retTy with
      | .tuple [.array e, .adt mn] => .ok (e, mn)
      | _ => .error "unexpected return type for Array.pop"
    let elemLlvm <- llvmTyChecked prog elemTy
    let mbLlvm <- llvmTyChecked prog (.adt mbName)
    let arrStr <- renderAtom vmap arrAtom
    let (slot, st) := freshReg "apops" st
    let (isNull, st) := freshReg "apopn" st
    let (justLbl, st) := freshLbl "apop_just" st
    let (nothLbl, st) := freshLbl "apop_noth" st
    let (mergeLbl, st) := freshLbl "apop_merge" st
    let st := emitLine s!"  {slot} = call ptr @xylem_arr_pop_slot(ptr {arrStr})" st
    let st := emitLine s!"  {isNull} = icmp eq ptr {slot}, null" st
    let st := emitLine s!"  br i1 {isNull}, label %{nothLbl}, label %{justLbl}" st
    let st := emitLabel justLbl st
    let (valR, st) := freshReg "apopv" st
    let st := emitLine s!"  {valR} = load {elemLlvm}, ptr {slot}" st
    let (jVal, st) <- emitMakeCtor prog mbName 1 [(elemLlvm, valR)] st
    let justEnd := st.currentBlock
    let st := emitLine s!"  br label %{mergeLbl}" st
    let st := emitLabel nothLbl st
    let (nVal, st) <- emitMakeCtor prog mbName 0 [] st
    let nothEnd := st.currentBlock
    let st := emitLine s!"  br label %{mergeLbl}" st
    let st := emitLabel mergeLbl st
    let (phiR, st) := freshReg "apopm" st
    let st := emitLine s!"  {phiR} = phi {mbLlvm} [ {jVal}, %{justEnd} ], [ {nVal}, %{nothEnd} ]" st
    .ok (emitMakePair "ptr" arrStr mbLlvm phiR st)
  | .arrayReplace, [arrAtom, idxAtom, valAtom] => do
    let elemTy <- match retTy with | .tuple [.array _, e] => .ok e | _ => .error "unexpected return type for Array.replace"
    let elemLlvm <- llvmTyChecked prog elemTy
    let arrStr <- renderAtom vmap arrAtom
    let idxStr <- renderAtom vmap idxAtom
    let valStr <- renderAtom vmap valAtom
    let (slot, st) := emitInlineArrSlotPtr arrStr idxStr elemLlvm st
    let (oldV, st) := freshReg "arepo" st
    let st := emitLine s!"  {oldV} = load {elemLlvm}, ptr {slot}" st
    let st := emitLine s!"  store {elemLlvm} {valStr}, ptr {slot}" st
    .ok (emitMakePair "ptr" arrStr elemLlvm oldV st)
  | .arraySlice, [arrAtom, startAtom, endAtom] => do
    let elemTy <- match retTy with | .slice e => .ok e | _ => .error "unexpected return type for Array.slice"
    let elemLlvm <- llvmTyChecked prog elemTy
    let arrStr <- renderAtom vmap arrAtom
    let sStr <- renderAtom vmap startAtom
    let eStr <- renderAtom vmap endAtom
    let (basePtr, st) := freshReg "aslp" st
    let (ge0, st) := freshReg "asl0" st
    let (leE, st) := freshReg "asl1" st
    let (leL, st) := freshReg "asl2" st
    let (ok0, st) := freshReg "aslo0" st
    let (ok, st) := freshReg "aslo" st
    let (trapLbl, st) := freshLbl "asl_trap" st
    let (okLbl, st) := freshLbl "asl_ok" st
    let st := emitLine s!"  {basePtr} = call ptr @xylem_arr_data_ptr(ptr {arrStr})" st
    let (baseLen, st) := emitArrLen arrStr st
    let st := emitLine s!"  {ge0} = icmp sge i64 {sStr}, 0" st
    let st := emitLine s!"  {leE} = icmp sle i64 {sStr}, {eStr}" st
    let st := emitLine s!"  {leL} = icmp sle i64 {eStr}, {baseLen}" st
    let st := emitLine s!"  {ok0} = and i1 {ge0}, {leE}" st
    let st := emitLine s!"  {ok} = and i1 {ok0}, {leL}" st
    let st := emitLine s!"  br i1 {ok}, label %{okLbl}, label %{trapLbl}" st
    let st := emitLabel trapLbl st
    let st := emitTrapBranch "@.str.trap.oob" st
    let st := emitLabel okLbl st
    .ok (emitSliceRangeView elemLlvm basePtr baseLen sStr eStr st)
  | .arrayTrySlice, [arrAtom, startAtom, endAtom] => do
    let mbName <- match retTy with | .adt n => .ok n | _ => .error "unexpected return type for Array.trySlice"
    let mbLlvm <- llvmTyChecked prog (.adt mbName)
    let elemTy <- match arrAtom.ty.unborrow with | .array e => .ok e | _ => .error "Array.trySlice target must be Array"
    let elemLlvm <- llvmTyChecked prog elemTy
    let arrStr <- renderAtom vmap arrAtom
    let sStr <- renderAtom vmap startAtom
    let eStr <- renderAtom vmap endAtom
    let (basePtr, st) := freshReg "atsp" st
    let (ge0, st) := freshReg "ats0" st
    let (leE, st) := freshReg "ats1" st
    let (leL, st) := freshReg "ats2" st
    let (ok0, st) := freshReg "atso0" st
    let (ok, st) := freshReg "atso" st
    let (justLbl, st) := freshLbl "ats_just" st
    let (nothLbl, st) := freshLbl "ats_noth" st
    let (mergeLbl, st) := freshLbl "ats_merge" st
    let st := emitLine s!"  {basePtr} = call ptr @xylem_arr_data_ptr(ptr {arrStr})" st
    let (baseLen, st) := emitArrLen arrStr st
    let st := emitLine s!"  {ge0} = icmp sge i64 {sStr}, 0" st
    let st := emitLine s!"  {leE} = icmp sle i64 {sStr}, {eStr}" st
    let st := emitLine s!"  {leL} = icmp sle i64 {eStr}, {baseLen}" st
    let st := emitLine s!"  {ok0} = and i1 {ge0}, {leE}" st
    let st := emitLine s!"  {ok} = and i1 {ok0}, {leL}" st
    let st := emitLine s!"  br i1 {ok}, label %{justLbl}, label %{nothLbl}" st
    let st := emitLabel justLbl st
    let (view, st) := emitSliceRangeView elemLlvm basePtr baseLen sStr eStr st
    let (jVal, st) <- emitMakeCtor prog mbName 1 [("{ ptr, i64 }", view)] st
    let justEnd := st.currentBlock
    let st := emitLine s!"  br label %{mergeLbl}" st
    let st := emitLabel nothLbl st
    let (nVal, st) <- emitMakeCtor prog mbName 0 [] st
    let nothEnd := st.currentBlock
    let st := emitLine s!"  br label %{mergeLbl}" st
    let st := emitLabel mergeLbl st
    let (phiR, st) := freshReg "atsm" st
    .ok (phiR, emitLine s!"  {phiR} = phi {mbLlvm} [ {jVal}, %{justEnd} ], [ {nVal}, %{nothEnd} ]" st)
  | .sliceTryGet, [slAtom, idxAtom] => do
    let mbName <- match retTy with | .adt n => .ok n | _ => .error "unexpected return type for Slice.tryGet"
    let mbLlvm <- llvmTyChecked prog (.adt mbName)
    let elemTy <- match slAtom.ty.unborrow with | .slice e => .ok e | _ => .error "Slice.tryGet target must be Slice"
    let elemLlvm <- llvmTyChecked prog elemTy
    let slStr <- renderAtom vmap slAtom
    let iStr <- renderAtom vmap idxAtom
    let (sPtr, st) := freshReg "stgp" st
    let (sLen, st) := freshReg "stgl" st
    let (ge0, st) := freshReg "stg0" st
    let (ltL, st) := freshReg "stg1" st
    let (ok, st) := freshReg "stgo" st
    let (justLbl, st) := freshLbl "stg_just" st
    let (nothLbl, st) := freshLbl "stg_noth" st
    let (mergeLbl, st) := freshLbl "stg_merge" st
    let st := emitLine s!"  {sPtr} = extractvalue \{ ptr, i64 } {slStr}, 0" st
    let st := emitLine s!"  {sLen} = extractvalue \{ ptr, i64 } {slStr}, 1" st
    let st := emitLine s!"  {ge0} = icmp sge i64 {iStr}, 0" st
    let st := emitLine s!"  {ltL} = icmp slt i64 {iStr}, {sLen}" st
    let st := emitLine s!"  {ok} = and i1 {ge0}, {ltL}" st
    let st := emitLine s!"  br i1 {ok}, label %{justLbl}, label %{nothLbl}" st
    let st := emitLabel justLbl st
    let (slot, st) := freshReg "stgs" st
    let (val, st) := freshReg "stgv" st
    let st := emitLine s!"  {slot} = getelementptr inbounds {elemLlvm}, ptr {sPtr}, i64 {iStr}" st
    let st := emitLine s!"  {val} = load {elemLlvm}, ptr {slot}" st
    let (jVal, st) <- emitMakeCtor prog mbName 1 [(elemLlvm, val)] st
    let justEnd := st.currentBlock
    let st := emitLine s!"  br label %{mergeLbl}" st
    let st := emitLabel nothLbl st
    let (nVal, st) <- emitMakeCtor prog mbName 0 [] st
    let nothEnd := st.currentBlock
    let st := emitLine s!"  br label %{mergeLbl}" st
    let st := emitLabel mergeLbl st
    let (phiR, st) := freshReg "stgm" st
    .ok (phiR, emitLine s!"  {phiR} = phi {mbLlvm} [ {jVal}, %{justEnd} ], [ {nVal}, %{nothEnd} ]" st)
  | .sliceSub, [slAtom, startAtom, endAtom] => do
    let elemTy <- match retTy with | .slice e => .ok e | _ => .error "unexpected return type for Slice.sub"
    let elemLlvm <- llvmTyChecked prog elemTy
    let slStr <- renderAtom vmap slAtom
    let sStr <- renderAtom vmap startAtom
    let eStr <- renderAtom vmap endAtom
    let (basePtr, st) := freshReg "ssbp" st
    let (baseLen, st) := freshReg "ssbl" st
    let (ge0, st) := freshReg "ssb0" st
    let (leE, st) := freshReg "ssb1" st
    let (leL, st) := freshReg "ssb2" st
    let (ok0, st) := freshReg "ssbo0" st
    let (ok, st) := freshReg "ssbo" st
    let (trapLbl, st) := freshLbl "ssb_trap" st
    let (okLbl, st) := freshLbl "ssb_ok" st
    let st := emitLine s!"  {basePtr} = extractvalue \{ ptr, i64 } {slStr}, 0" st
    let st := emitLine s!"  {baseLen} = extractvalue \{ ptr, i64 } {slStr}, 1" st
    let st := emitLine s!"  {ge0} = icmp sge i64 {sStr}, 0" st
    let st := emitLine s!"  {leE} = icmp sle i64 {sStr}, {eStr}" st
    let st := emitLine s!"  {leL} = icmp sle i64 {eStr}, {baseLen}" st
    let st := emitLine s!"  {ok0} = and i1 {ge0}, {leE}" st
    let st := emitLine s!"  {ok} = and i1 {ok0}, {leL}" st
    let st := emitLine s!"  br i1 {ok}, label %{okLbl}, label %{trapLbl}" st
    let st := emitLabel trapLbl st
    let st := emitTrapBranch "@.str.trap.oob" st
    let st := emitLabel okLbl st
    .ok (emitSliceRangeView elemLlvm basePtr baseLen sStr eStr st)
  | .sliceTrySub, [slAtom, startAtom, endAtom] => do
    let mbName <- match retTy with | .adt n => .ok n | _ => .error "unexpected return type for Slice.trySub"
    let mbLlvm <- llvmTyChecked prog (.adt mbName)
    let elemTy <- match slAtom.ty.unborrow with | .slice e => .ok e | _ => .error "Slice.trySub target must be Slice"
    let elemLlvm <- llvmTyChecked prog elemTy
    let slStr <- renderAtom vmap slAtom
    let sStr <- renderAtom vmap startAtom
    let eStr <- renderAtom vmap endAtom
    let (basePtr, st) := freshReg "stsubp" st
    let (baseLen, st) := freshReg "stsubl" st
    let (ge0, st) := freshReg "stsub0" st
    let (leE, st) := freshReg "stsub1" st
    let (leL, st) := freshReg "stsub2" st
    let (ok0, st) := freshReg "stsubo0" st
    let (ok, st) := freshReg "stsubo" st
    let (justLbl, st) := freshLbl "stsub_just" st
    let (nothLbl, st) := freshLbl "stsub_noth" st
    let (mergeLbl, st) := freshLbl "stsub_merge" st
    let st := emitLine s!"  {basePtr} = extractvalue \{ ptr, i64 } {slStr}, 0" st
    let st := emitLine s!"  {baseLen} = extractvalue \{ ptr, i64 } {slStr}, 1" st
    let st := emitLine s!"  {ge0} = icmp sge i64 {sStr}, 0" st
    let st := emitLine s!"  {leE} = icmp sle i64 {sStr}, {eStr}" st
    let st := emitLine s!"  {leL} = icmp sle i64 {eStr}, {baseLen}" st
    let st := emitLine s!"  {ok0} = and i1 {ge0}, {leE}" st
    let st := emitLine s!"  {ok} = and i1 {ok0}, {leL}" st
    let st := emitLine s!"  br i1 {ok}, label %{justLbl}, label %{nothLbl}" st
    let st := emitLabel justLbl st
    let (view, st) := emitSliceRangeView elemLlvm basePtr baseLen sStr eStr st
    let (jVal, st) <- emitMakeCtor prog mbName 1 [("{ ptr, i64 }", view)] st
    let justEnd := st.currentBlock
    let st := emitLine s!"  br label %{mergeLbl}" st
    let st := emitLabel nothLbl st
    let (nVal, st) <- emitMakeCtor prog mbName 0 [] st
    let nothEnd := st.currentBlock
    let st := emitLine s!"  br label %{mergeLbl}" st
    let st := emitLabel mergeLbl st
    let (phiR, st) := freshReg "stsubm" st
    .ok (phiR, emitLine s!"  {phiR} = phi {mbLlvm} [ {jVal}, %{justEnd} ], [ {nVal}, %{nothEnd} ]" st)
  | .stringSlice, [strAtom, startAtom, endAtom] => do
    let strStr <- renderAtom vmap strAtom
    let sStr <- renderAtom vmap startAtom
    let eStr <- renderAtom vmap endAtom
    let (basePtr, st) := freshReg "stsp" st
    let (baseLen, st) := freshReg "stsl" st
    let (ge0, st) := freshReg "sts0" st
    let (leE, st) := freshReg "sts1" st
    let (leL, st) := freshReg "sts2" st
    let (b1, st) := freshReg "stsb1" st
    let (b2, st) := freshReg "stsb2" st
    let (o1, st) := freshReg "stso1" st
    let (o2, st) := freshReg "stso2" st
    let (o3, st) := freshReg "stso3" st
    let (ok, st) := freshReg "stso" st
    let (trapLbl, st) := freshLbl "sts_trap" st
    let (okLbl, st) := freshLbl "sts_ok" st
    let st := emitLine s!"  {basePtr} = call ptr @xylem_str_data_ptr(ptr {strStr})" st
    let st := emitLine s!"  {baseLen} = call i64 @xylem_str_len(ptr {strStr})" st
    let st := emitLine s!"  {ge0} = icmp sge i64 {sStr}, 0" st
    let st := emitLine s!"  {leE} = icmp sle i64 {sStr}, {eStr}" st
    let st := emitLine s!"  {leL} = icmp sle i64 {eStr}, {baseLen}" st
    let st := emitLine s!"  {b1} = call zeroext i1 @xylem_utf8_is_boundary(ptr {basePtr}, i64 {baseLen}, i64 {sStr})" st
    let st := emitLine s!"  {b2} = call zeroext i1 @xylem_utf8_is_boundary(ptr {basePtr}, i64 {baseLen}, i64 {eStr})" st
    let st := emitLine s!"  {o1} = and i1 {ge0}, {leE}" st
    let st := emitLine s!"  {o2} = and i1 {o1}, {leL}" st
    let st := emitLine s!"  {o3} = and i1 {o2}, {b1}" st
    let st := emitLine s!"  {ok} = and i1 {o3}, {b2}" st
    let st := emitLine s!"  br i1 {ok}, label %{okLbl}, label %{trapLbl}" st
    let st := emitLabel trapLbl st
    let st := emitTrapBranch "@.str.trap.oob" st
    let st := emitLabel okLbl st
    .ok (emitSliceRangeView "i8" basePtr baseLen sStr eStr st)
  | .stringTrySlice, [strAtom, startAtom, endAtom] => do
    let mbName <- match retTy with | .adt n => .ok n | _ => .error "unexpected return type for String.trySlice"
    let mbLlvm <- llvmTyChecked prog (.adt mbName)
    let strStr <- renderAtom vmap strAtom
    let sStr <- renderAtom vmap startAtom
    let eStr <- renderAtom vmap endAtom
    let (basePtr, st) := freshReg "sttsp" st
    let (baseLen, st) := freshReg "sttsl" st
    let (ge0, st) := freshReg "stts0" st
    let (leE, st) := freshReg "stts1" st
    let (leL, st) := freshReg "stts2" st
    let (b1, st) := freshReg "sttsb1" st
    let (b2, st) := freshReg "sttsb2" st
    let (o1, st) := freshReg "sttso1" st
    let (o2, st) := freshReg "sttso2" st
    let (o3, st) := freshReg "sttso3" st
    let (ok, st) := freshReg "sttso" st
    let (justLbl, st) := freshLbl "stts_just" st
    let (nothLbl, st) := freshLbl "stts_noth" st
    let (mergeLbl, st) := freshLbl "stts_merge" st
    let st := emitLine s!"  {basePtr} = call ptr @xylem_str_data_ptr(ptr {strStr})" st
    let st := emitLine s!"  {baseLen} = call i64 @xylem_str_len(ptr {strStr})" st
    let st := emitLine s!"  {ge0} = icmp sge i64 {sStr}, 0" st
    let st := emitLine s!"  {leE} = icmp sle i64 {sStr}, {eStr}" st
    let st := emitLine s!"  {leL} = icmp sle i64 {eStr}, {baseLen}" st
    let st := emitLine s!"  {b1} = call zeroext i1 @xylem_utf8_is_boundary(ptr {basePtr}, i64 {baseLen}, i64 {sStr})" st
    let st := emitLine s!"  {b2} = call zeroext i1 @xylem_utf8_is_boundary(ptr {basePtr}, i64 {baseLen}, i64 {eStr})" st
    let st := emitLine s!"  {o1} = and i1 {ge0}, {leE}" st
    let st := emitLine s!"  {o2} = and i1 {o1}, {leL}" st
    let st := emitLine s!"  {o3} = and i1 {o2}, {b1}" st
    let st := emitLine s!"  {ok} = and i1 {o3}, {b2}" st
    let st := emitLine s!"  br i1 {ok}, label %{justLbl}, label %{nothLbl}" st
    let st := emitLabel justLbl st
    let (view, st) := emitSliceRangeView "i8" basePtr baseLen sStr eStr st
    let (jVal, st) <- emitMakeCtor prog mbName 1 [("{ ptr, i64 }", view)] st
    let justEnd := st.currentBlock
    let st := emitLine s!"  br label %{mergeLbl}" st
    let st := emitLabel nothLbl st
    let (nVal, st) <- emitMakeCtor prog mbName 0 [] st
    let nothEnd := st.currentBlock
    let st := emitLine s!"  br label %{mergeLbl}" st
    let st := emitLabel mergeLbl st
    let (phiR, st) := freshReg "sttsm" st
    .ok (phiR, emitLine s!"  {phiR} = phi {mbLlvm} [ {jVal}, %{justEnd} ], [ {nVal}, %{nothEnd} ]" st)
  | .strSliceSub, [slAtom, startAtom, endAtom] => do
    let slStr <- renderAtom vmap slAtom
    let sStr <- renderAtom vmap startAtom
    let eStr <- renderAtom vmap endAtom
    let (basePtr, st) := freshReg "sssubp" st
    let (baseLen, st) := freshReg "sssubl" st
    let (ge0, st) := freshReg "sssub0" st
    let (leE, st) := freshReg "sssub1" st
    let (leL, st) := freshReg "sssub2" st
    let (b1, st) := freshReg "sssubb1" st
    let (b2, st) := freshReg "sssubb2" st
    let (o1, st) := freshReg "sssubo1" st
    let (o2, st) := freshReg "sssubo2" st
    let (o3, st) := freshReg "sssubo3" st
    let (ok, st) := freshReg "sssubo" st
    let (trapLbl, st) := freshLbl "sssub_trap" st
    let (okLbl, st) := freshLbl "sssub_ok" st
    let st := emitLine s!"  {basePtr} = extractvalue \{ ptr, i64 } {slStr}, 0" st
    let st := emitLine s!"  {baseLen} = extractvalue \{ ptr, i64 } {slStr}, 1" st
    let st := emitLine s!"  {ge0} = icmp sge i64 {sStr}, 0" st
    let st := emitLine s!"  {leE} = icmp sle i64 {sStr}, {eStr}" st
    let st := emitLine s!"  {leL} = icmp sle i64 {eStr}, {baseLen}" st
    let st := emitLine s!"  {b1} = call zeroext i1 @xylem_utf8_is_boundary(ptr {basePtr}, i64 {baseLen}, i64 {sStr})" st
    let st := emitLine s!"  {b2} = call zeroext i1 @xylem_utf8_is_boundary(ptr {basePtr}, i64 {baseLen}, i64 {eStr})" st
    let st := emitLine s!"  {o1} = and i1 {ge0}, {leE}" st
    let st := emitLine s!"  {o2} = and i1 {o1}, {leL}" st
    let st := emitLine s!"  {o3} = and i1 {o2}, {b1}" st
    let st := emitLine s!"  {ok} = and i1 {o3}, {b2}" st
    let st := emitLine s!"  br i1 {ok}, label %{okLbl}, label %{trapLbl}" st
    let st := emitLabel trapLbl st
    let st := emitTrapBranch "@.str.trap.oob" st
    let st := emitLabel okLbl st
    .ok (emitSliceRangeView "i8" basePtr baseLen sStr eStr st)
  | .strSliceTrySub, [slAtom, startAtom, endAtom] => do
    let mbName <- match retTy with | .adt n => .ok n | _ => .error "unexpected return type for StrSlice.trySub"
    let mbLlvm <- llvmTyChecked prog (.adt mbName)
    let slStr <- renderAtom vmap slAtom
    let sStr <- renderAtom vmap startAtom
    let eStr <- renderAtom vmap endAtom
    let (basePtr, st) := freshReg "sttsubp" st
    let (baseLen, st) := freshReg "sttsubl" st
    let (ge0, st) := freshReg "sttsub0" st
    let (leE, st) := freshReg "sttsub1" st
    let (leL, st) := freshReg "sttsub2" st
    let (b1, st) := freshReg "sttsubb1" st
    let (b2, st) := freshReg "sttsubb2" st
    let (o1, st) := freshReg "sttsubo1" st
    let (o2, st) := freshReg "sttsubo2" st
    let (o3, st) := freshReg "sttsubo3" st
    let (ok, st) := freshReg "sttsubo" st
    let (justLbl, st) := freshLbl "sttsub_just" st
    let (nothLbl, st) := freshLbl "sttsub_noth" st
    let (mergeLbl, st) := freshLbl "sttsub_merge" st
    let st := emitLine s!"  {basePtr} = extractvalue \{ ptr, i64 } {slStr}, 0" st
    let st := emitLine s!"  {baseLen} = extractvalue \{ ptr, i64 } {slStr}, 1" st
    let st := emitLine s!"  {ge0} = icmp sge i64 {sStr}, 0" st
    let st := emitLine s!"  {leE} = icmp sle i64 {sStr}, {eStr}" st
    let st := emitLine s!"  {leL} = icmp sle i64 {eStr}, {baseLen}" st
    let st := emitLine s!"  {b1} = call zeroext i1 @xylem_utf8_is_boundary(ptr {basePtr}, i64 {baseLen}, i64 {sStr})" st
    let st := emitLine s!"  {b2} = call zeroext i1 @xylem_utf8_is_boundary(ptr {basePtr}, i64 {baseLen}, i64 {eStr})" st
    let st := emitLine s!"  {o1} = and i1 {ge0}, {leE}" st
    let st := emitLine s!"  {o2} = and i1 {o1}, {leL}" st
    let st := emitLine s!"  {o3} = and i1 {o2}, {b1}" st
    let st := emitLine s!"  {ok} = and i1 {o3}, {b2}" st
    let st := emitLine s!"  br i1 {ok}, label %{justLbl}, label %{nothLbl}" st
    let st := emitLabel justLbl st
    let (view, st) := emitSliceRangeView "i8" basePtr baseLen sStr eStr st
    let (jVal, st) <- emitMakeCtor prog mbName 1 [("{ ptr, i64 }", view)] st
    let justEnd := st.currentBlock
    let st := emitLine s!"  br label %{mergeLbl}" st
    let st := emitLabel nothLbl st
    let (nVal, st) <- emitMakeCtor prog mbName 0 [] st
    let nothEnd := st.currentBlock
    let st := emitLine s!"  br label %{mergeLbl}" st
    let st := emitLabel mergeLbl st
    let (phiR, st) := freshReg "sttsubm" st
    .ok (phiR, emitLine s!"  {phiR} = phi {mbLlvm} [ {jVal}, %{justEnd} ], [ {nVal}, %{nothEnd} ]" st)
  | .strSliceCharAt, [slAtom, idxAtom] => do
    let mbName <- match retTy with | .adt n => .ok n | _ => .error "unexpected return type for StrSlice.charAt"
    let mbLlvm <- llvmTyChecked prog (.adt mbName)
    let slStr <- renderAtom vmap slAtom
    let iStr <- renderAtom vmap idxAtom
    let (basePtr, st) := freshReg "stcap" st
    let (baseLen, st) := freshReg "stcal" st
    let (cp, st) := freshReg "stcac" st
    let (ok, st) := freshReg "stcao" st
    let (justLbl, st) := freshLbl "stca_just" st
    let (nothLbl, st) := freshLbl "stca_noth" st
    let (mergeLbl, st) := freshLbl "stca_merge" st
    let st := emitLine s!"  {basePtr} = extractvalue \{ ptr, i64 } {slStr}, 0" st
    let st := emitLine s!"  {baseLen} = extractvalue \{ ptr, i64 } {slStr}, 1" st
    let st := emitLine s!"  {cp} = call i32 @xylem_strslice_char_at(ptr {basePtr}, i64 {baseLen}, i64 {iStr})" st
    let st := emitLine s!"  {ok} = icmp sge i32 {cp}, 0" st
    let st := emitLine s!"  br i1 {ok}, label %{justLbl}, label %{nothLbl}" st
    let st := emitLabel justLbl st
    let (jVal, st) <- emitMakeCtor prog mbName 1 [("i32", cp)] st
    let justEnd := st.currentBlock
    let st := emitLine s!"  br label %{mergeLbl}" st
    let st := emitLabel nothLbl st
    let (nVal, st) <- emitMakeCtor prog mbName 0 [] st
    let nothEnd := st.currentBlock
    let st := emitLine s!"  br label %{mergeLbl}" st
    let st := emitLabel mergeLbl st
    let (phiR, st) := freshReg "stcam" st
    .ok (phiR, emitLine s!"  {phiR} = phi {mbLlvm} [ {jVal}, %{justEnd} ], [ {nVal}, %{nothEnd} ]" st)
  | _, _ => .error "arity/type mismatch in Core IR primCall LLVM emission"

private structure TailCtx where
  retLlvm : String
  callerParamLlvmTys : List String

private def finishLeaf (tailCtx? : Option TailCtx) (val : String) (st : EmitState) : String × EmitState :=
  match tailCtx? with
  | none => (val, st)
  | some tc => ("", emitLine s!"  ret {tc.retLlvm} {val}" st)

private def emitLeafExpr (prog : CoreProgram) (strTbl : StrTable) (vmap : VarMap)
    (expr : CoreExpr) (st : EmitState) : Except String (String × EmitState) :=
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
      emitUnaryOp prog op aStr arg.ty resTy st
    | .binary op lhs rhs resTy => do
      let lStr <- renderAtom vmap lhs
      let rStr <- renderAtom vmap rhs
      emitBinOp prog op lStr rStr lhs.ty rhs.ty resTy st
    | .callForeign cSymbol args retTy => do
      let _ <- llvmTyChecked prog retTy
      let isZeroArgUnit :=
        match args with
        | [a] => a.ty.unborrow == Ty.unit
        | _ => false
      let mut stCur := st
      let mut argStrs : List String := []
      let mut ownedArr? : Option (String × Ty × String × String) := none
      if !isZeroArgUnit then
        for (a : Atom) in args do
          let _ <- llvmTyChecked prog a.ty
          let av <- renderAtom vmap a
          match a.ty with
          | .array elemTy =>
            let (dPtr, s1) := freshReg "ffidp" stCur
            let (dLen, s2) := freshReg "ffidl" s1
            let s3 := emitLine s!"  {dPtr} = call ptr @xylem_arr_data_ptr(ptr {av})" s2
            let s4 := emitLine s!"  {dLen} = call i64 @xylem_arr_len(ptr {av})" s3
            let (view, s5) := emitMakePair "ptr" dPtr "i64" dLen s4
            stCur := s5
            argStrs := argStrs ++ [s!"\{ ptr, i64 } {view}"]
            ownedArr? := some (av, elemTy, dPtr, dLen)
          | .borrow (.array _) =>
            let (dPtr, s1) := freshReg "ffirp" stCur
            let (dLen, s2) := freshReg "ffirl" s1
            let s3 := emitLine s!"  {dPtr} = call ptr @xylem_arr_data_ptr(ptr {av})" s2
            let s4 := emitLine s!"  {dLen} = call i64 @xylem_arr_len(ptr {av})" s3
            let (view, s5) := emitMakePair "ptr" dPtr "i64" dLen s4
            stCur := s5
            argStrs := argStrs ++ [s!"\{ ptr, i64 } {view}"]
          | _ =>
            argStrs := argStrs ++ [s!"{ffiParamTyStr prog a.ty} {av}"]
      let validateOwnedArr (sIn : EmitState) : Except String EmitState :=
        match ownedArr? with
        | none => .ok sIn
        | some (_, elemTy, dPtr, dLen) =>
          if !ffiElemNeedsValidation 32 prog elemTy then .ok sIn
          else do
            let elemLlvm <- llvmTyChecked prog elemTy
            let (loopLbl, s) := freshLbl "ffiv_loop" sIn
            let (bodyLbl, s) := freshLbl "ffiv_body" s
            let (latchLbl, s) := freshLbl "ffiv_latch" s
            let (doneLbl, s) := freshLbl "ffiv_done" s
            let (iPhi, s) := freshReg "ffivi" s
            let (cond, s) := freshReg "ffivc" s
            let (slot, s) := freshReg "ffivs" s
            let (valR, s) := freshReg "ffivv" s
            let (nextI, s) := freshReg "ffivn" s
            let preBlk := s.currentBlock
            let s := emitLine s!"  br label %{loopLbl}" s
            let s := emitLabel loopLbl s
            let s := emitLine s!"  {iPhi} = phi i64 [ 0, %{preBlk} ], [ {nextI}, %{latchLbl} ]" s
            let s := emitLine s!"  {cond} = icmp slt i64 {iPhi}, {dLen}" s
            let s := emitLine s!"  br i1 {cond}, label %{bodyLbl}, label %{doneLbl}" s
            let s := emitLabel bodyLbl s
            let s := emitLine s!"  {slot} = getelementptr inbounds {elemLlvm}, ptr {dPtr}, i64 {iPhi}" s
            let s := emitLine s!"  {valR} = load {elemLlvm}, ptr {slot}" s
            let s := emitValidateFfiElem 32 prog elemTy valR s
            let s := emitLine s!"  br label %{latchLbl}" s
            let s := emitLabel latchLbl s
            let s := emitLine s!"  {nextI} = add nuw i64 {iPhi}, 1" s
            let s := emitLine s!"  br label %{loopLbl}" s
            .ok (emitLabel doneLbl s)
      let validatePrimRet (pTy : Ty) (r : String) (sIn : EmitState) : String × EmitState :=
        match pTy.unborrow with
        | .float => emitCheckFinite r sIn
        | .float32 => emitCheckFiniteF32 r sIn
        | .char => emitCheckCharScalar r sIn
        | _ => (r, sIn)
      match retTy.unborrow, ownedArr? with
      | .array _, some (arrReg, _, _, _) =>
        let s1 := emitLine s!"  call void @{cSymbol}({String.intercalate ", " argStrs})" stCur
        let s2 <- validateOwnedArr s1
        .ok (arrReg, s2)
      | .tuple [.array _, primRet], some (arrReg, _, _, _) =>
        let primLlvm <- llvmTyChecked prog primRet
        let (r, s1) := freshReg "ffi" stCur
        let s2 := emitLine s!"  {r} = call {ffiRetTyStr prog retTy} @{cSymbol}({String.intercalate ", " argStrs})" s1
        let s3 <- validateOwnedArr s2
        let (rOk, s4) := validatePrimRet primRet r s3
        .ok (emitMakePair "ptr" arrReg primLlvm rOk s4)
      | .unit, _ =>
        let s1 := emitLine s!"  call void @{cSymbol}({String.intercalate ", " argStrs})" stCur
        .ok ("0", s1)
      | _, _ =>
        let (r, s1) := freshReg "ffi" stCur
        let s2 := emitLine s!"  {r} = call {ffiRetTyStr prog retTy} @{cSymbol}({String.intercalate ", " argStrs})" s1
        .ok (validatePrimRet retTy r s2)
    | .primCall op args retTy =>
      emitPrimCall prog vmap op args retTy st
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
    | .makeTuple elems _ => do
      let elemPairs <- elems.mapM fun a => do
        let aty <- llvmTyChecked prog a.ty
        let av <- renderAtom vmap a
        .ok (aty, av)
      let structTy := llvmStructTy (elemPairs.map Prod.fst)
      .ok (emitInsertFields structTy elemPairs st)
    | .tupleProj target idx resTy => do
      let _ <- llvmTyChecked prog resTy
      let elemTys <-
        match target.ty.unborrow with
        | .tuple ts => ts.mapM (llvmTyChecked prog)
        | _ => .error "tupleProj applied to non-tuple target in LLVM codegen"
      let structTy := llvmStructTy elemTys
      let tStr <- renderAtom vmap target
      let (r, st1) := freshReg "tproj" st
      .ok (r, emitLine s!"  {r} = extractvalue {structTy} {tStr}, {idx}" st1)
    | .makeRecord _ fields _ => do
      let fieldPairs <- fields.mapM fun a => do
        let aty <- llvmTyChecked prog a.ty
        let av <- renderAtom vmap a
        .ok (aty, av)
      let structTy := llvmStructTy (fieldPairs.map Prod.fst)
      .ok (emitInsertFields structTy fieldPairs st)
    | .recordProj target monoName idx resTy => do
      let _ <- llvmTyChecked prog resTy
      let fieldTys <-
        match findMonoRecord prog monoName with
        | some r => r.fields.mapM (fun (_, t) => llvmTyChecked prog t)
        | none => .error s!"unknown monomorphic record `{monoName}` in recordProj"
      let structTy := llvmStructTy fieldTys
      let tStr <- renderAtom vmap target
      let (r, st1) := freshReg "rproj" st
      .ok (r, emitLine s!"  {r} = extractvalue {structTy} {tStr}, {idx}" st1)
    | .recordSetInPlace target monoName idx val _ => do
      let valLlvm <- llvmTyChecked prog val.ty
      let fieldTys <-
        match findMonoRecord prog monoName with
        | some r => r.fields.mapM (fun (_, t) => llvmTyChecked prog t)
        | none => .error s!"unknown monomorphic record `{monoName}` in recordSetInPlace"
      let structTy := llvmStructTy fieldTys
      let tStr <- renderAtom vmap target
      let vStr <- renderAtom vmap val
      let (r, st1) := freshReg "rupd" st
      .ok (r, emitLine s!"  {r} = insertvalue {structTy} {tStr}, {valLlvm} {vStr}, {idx}" st1)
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
        | .unboxedTagged =>
          match madt.ctors with
          | [_] => .ok ("0", st)
          | _ =>
            let adtTy <- llvmTyChecked prog (.adt monoName)
            let (t32, st1) := freshReg "tag32" st
            let (t64, st2) := freshReg "tag" st1
            let st3 := emitLine s!"  {t32} = extractvalue {adtTy} {tStr}, 0" st2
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
        | .unboxedTagged =>
          let fieldTys <-
            match madt.ctors.find? (fun c => c.tag == tag) with
            | some c => c.fields.mapM (llvmTyChecked prog)
            | none => .error s!"unknown constructor tag {tag} on ADT `{monoName}`"
          match madt.ctors with
          | [_] =>
            let structTy := llvmStructTy fieldTys
            let (r, st1) := freshReg "cproj" st
            .ok (r, emitLine s!"  {r} = extractvalue {structTy} {tStr}, {idx}" st1)
          | _ =>
            let adtTy <- llvmTyChecked prog (.adt monoName)
            let (slot, st0) := emitEntryAlloca "cpslot" adtTy st
            let st1 := emitLine s!"  store {adtTy} {tStr}, ptr {slot}" st0
            let (payPtr, st2) := freshReg "cppay" st1
            let st3 := emitLine s!"  {payPtr} = getelementptr inbounds {adtTy}, ptr {slot}, i32 0, i32 1" st2
            let payStructTy := llvmStructTy fieldTys
            .ok (emitLoadField payStructTy payPtr idx resLlvm st3)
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
      let (slot, st) := emitInlineArrSlotPtr arrStr idxStr elemLlvm st
      let st :=
        if tyOwnsHeap prog elemTy then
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
      if tyOwnsHeap prog ownedTy then
        let lt <- llvmTyChecked prog ownedTy
        let (r, st) := freshReg "cln" st
        .ok (r, emitLine s!"  {r} = call {lt} {llvmCloneName ownedTy}({lt} {srcStr})" st)
      else
        .ok (srcStr, st)
    | .dropVal target ty => do
      let ownedTy := ty.unborrow
      let tStr <- renderAtom vmap target
      if tyOwnsHeap prog ownedTy then
        let lt <- llvmTyChecked prog ownedTy
        let st := emitLine s!"  call void {llvmDropName ownedTy}({lt} {tStr})" st
        .ok ("0", st)
      else
        .ok ("0", st)
    | .freeShallow _ =>
      -- Stage 5: All tuples, records, and non-recursive ADTs are unboxed inline by value (no outer box to free!).
      .ok ("0", st)
    | _ => .error "unexpected control-flow or call CoreExpr in emitLeafExpr"

private def emitExpr (fuel : Nat) (prog : CoreProgram) (strTbl : StrTable) (vmap : VarMap)
    (tailCtx? : Option TailCtx) (expr : CoreExpr) (st : EmitState) : Except String (String × EmitState) :=
  match fuel with
  | 0 => .error "LLVM emission recursion depth limit exceeded"
  | fuel' + 1 =>
    match expr with
    | .callDirect fnName args retTy => do
      let retLlvm <- llvmTyChecked prog retTy
      let argPairs <- args.mapM fun a => do
        let aty <- llvmTyChecked prog a.ty
        let av <- renderAtom vmap a
        .ok (aty, s!"{aty} {av}")
      let argLlvmTys := argPairs.map Prod.fst
      let argStrs := argPairs.map Prod.snd
      let (r, st) := freshReg "call" st
      let tailPrefix :=
        match tailCtx? with
        | none => ""
        | some tc =>
          if retLlvm == tc.retLlvm && argLlvmTys == tc.callerParamLlvmTys then "musttail "
          else "tail "
      if st.loopSelf == some fnName && tailPrefix != "musttail " then
        throw s!"`recur` in `{fnName}` cannot be emitted as `musttail`; check outstanding drops and the call ABI"
      let callLine := s!"  {r} = {tailPrefix}call {retLlvm} {llvmFnName fnName}({String.intercalate ", " argStrs})"
      let st1 := emitLine callLine st
      .ok (finishLeaf tailCtx? r st1)
    | .callClosure callee args retTy => do
      let retLlvm <- llvmTyChecked prog retTy
      let cloPtr <- renderAtom vmap callee
      let cloStructTy := "{ ptr, ptr }"
      let vtabStructTy := "{ ptr, ptr, ptr }"
      let (vtabPtr, st1) := emitLoadField cloStructTy cloPtr 0 "ptr" st
      let (envPtr, st2) := emitLoadField cloStructTy cloPtr 1 "ptr" st1
      let (fnPtr, st3) := emitLoadField vtabStructTy vtabPtr 0 "ptr" st2
      let argPairs <- args.mapM fun a => do
        let aty <- llvmTyChecked prog a.ty
        let av <- renderAtom vmap a
        .ok (aty, s!"{aty} {av}")
      let argLlvmTys := "ptr" :: argPairs.map Prod.fst
      let argStrs := ("ptr " ++ envPtr) :: argPairs.map Prod.snd
      let (r, st4) := freshReg "icall" st3
      let tailPrefix :=
        match tailCtx? with
        | none => ""
        | some tc =>
          if retLlvm == tc.retLlvm && argLlvmTys == tc.callerParamLlvmTys then "musttail "
          else "tail "
      let callLine := s!"  {r} = {tailPrefix}call {retLlvm} {fnPtr}({String.intercalate ", " argStrs})"
      let st5 := emitLine callLine st4
      .ok (finishLeaf tailCtx? r st5)
    | .letVal name _ rhs body => do
      let (rhsReg, st1) <- emitExpr fuel' prog strTbl vmap none rhs st
      emitExpr fuel' prog strTbl ((name, rhsReg) :: vmap) tailCtx? body st1
    | .caseBool scrut onTrue onFalse resTy => do
      let resLlvm <- llvmTyChecked prog resTy
      let scrutStr <- renderAtom vmap scrut
      let (thenLbl, st) := freshLbl "then" st
      let (elseLbl, st) := freshLbl "else" st
      match tailCtx? with
      | some _ =>
        let st := emitLine s!"  br i1 {scrutStr}, label %{thenLbl}, label %{elseLbl}" st
        let st := emitLabel thenLbl st
        let (_, st) <- emitExpr fuel' prog strTbl vmap tailCtx? onTrue st
        let st := emitLabel elseLbl st
        let (_, st) <- emitExpr fuel' prog strTbl vmap tailCtx? onFalse st
        .ok ("", st)
      | none =>
        let (mergeLbl, st) := freshLbl "merge" st
        let st := emitLine s!"  br i1 {scrutStr}, label %{thenLbl}, label %{elseLbl}" st
        let st := emitLabel thenLbl st
        let (thenVal, st) <- emitExpr fuel' prog strTbl vmap none onTrue st
        let thenEnd := st.currentBlock
        let st := emitLine s!"  br label %{mergeLbl}" st
        let st := emitLabel elseLbl st
        let (elseVal, st) <- emitExpr fuel' prog strTbl vmap none onFalse st
        let elseEnd := st.currentBlock
        let st := emitLine s!"  br label %{mergeLbl}" st
        let st := emitLabel mergeLbl st
        let (phiReg, st) := freshReg "phi" st
        let st := emitLine s!"  {phiReg} = phi {resLlvm} [ {thenVal}, %{thenEnd} ], [ {elseVal}, %{elseEnd} ]" st
        .ok (phiReg, st)
    | .caseInt scrut branches defaultBranch resTy => do
      let uniqueBranches := dedupIntBranches branches
      match uniqueBranches with
      | [] => emitExpr fuel' prog strTbl vmap tailCtx? defaultBranch st
      | _ =>
        let resLlvm <- llvmTyChecked prog resTy
        let scrutStr <- renderAtom vmap scrut
        let (defLbl, st0) := freshLbl "sw_def" st
        match tailCtx? with
        | some _ =>
          let mut st := st0
          let mut labeledBranches : List (Int × String × CoreExpr) := []
          for (k, brExpr) in uniqueBranches do
            let (lbl, st') := freshLbl "sw_arm" st
            st := st'
            labeledBranches := labeledBranches ++ [(k, lbl, brExpr)]
          let casesStr := String.intercalate " "
            (labeledBranches.map (fun (k, lbl, _) => s!"i64 {k}, label %{lbl}"))
          st := emitLine s!"  switch i64 {scrutStr}, label %{defLbl} [ {casesStr} ]" st
          for (_, lbl, brExpr) in labeledBranches do
            st := emitLabel lbl st
            let (_, st') <- emitExpr fuel' prog strTbl vmap tailCtx? brExpr st
            st := st'
          st := emitLabel defLbl st
          let (_, st') <- emitExpr fuel' prog strTbl vmap tailCtx? defaultBranch st
          .ok ("", st')
        | none =>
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
            let (bVal, st') <- emitExpr fuel' prog strTbl vmap none brExpr st
            let endBlk := st'.currentBlock
            st := emitLine s!"  br label %{mergeLbl}" st'
            phiEntries := phiEntries ++ [(bVal, endBlk)]
          st := emitLabel defLbl st
          let (defVal, st') <- emitExpr fuel' prog strTbl vmap none defaultBranch st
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
      match tailCtx? with
      | some _ =>
        .ok ("", emitTrapBranch (trapGlobalFor reason) st)
      | none =>
        let (trapLbl, st1) := freshLbl "trap_unreach" st
        let (contLbl, st2) := freshLbl "after_trap" st1
        let st3 := emitLine s!"  br label %{trapLbl}" st2
        let st4 := emitLabel trapLbl st3
        let st5 := emitTrapBranch (trapGlobalFor reason) st4
        let st6 := emitLabel contLbl st5
        .ok (dummyValFor resLlvm, st6)
    | other => do
      let (val, st1) <- emitLeafExpr prog strTbl vmap other st
      .ok (finishLeaf tailCtx? val st1)

/-! Collect string literals, drop/clone types, and Stage 2/3 trampolines exhaustively across `CoreProgram`. -/
private structure MetaAcc where
  strs : List String := []
  dropTys : List Ty := []
  cloneTys : List Ty := []
  hasGcCompact : Bool := false
  parJoinTys : List Ty := []
  parMapPairs : List (Ty × Ty) := []
  taskSpawnPairs : List (Ty × Ty) := []
  trapCatchPairs : List (Ty × Ty) := []

private def MetaAcc.addStr (s : String) (m : MetaAcc) : MetaAcc :=
  if m.strs.contains s then m else { m with strs := m.strs ++ [s] }

private def MetaAcc.addDrop (t : Ty) (m : MetaAcc) : MetaAcc :=
  let u := t.unborrow
  if m.dropTys.contains u then m else { m with dropTys := m.dropTys ++ [u] }

private def MetaAcc.addClone (t : Ty) (m : MetaAcc) : MetaAcc :=
  let u := t.unborrow
  if m.cloneTys.contains u then m else { m with cloneTys := m.cloneTys ++ [u] }

private def MetaAcc.addParJoin (t : Ty) (m : MetaAcc) : MetaAcc :=
  let u := t.unborrow
  if m.parJoinTys.any (fun x => mangleLlvmTy x == mangleLlvmTy u) then m
  else { m with parJoinTys := m.parJoinTys ++ [u] }

private def MetaAcc.addParMap (inTy outTy : Ty) (m : MetaAcc) : MetaAcc :=
  let ui := inTy.unborrow
  let uo := outTy.unborrow
  if m.parMapPairs.any (fun (a, b) => mangleLlvmTy a == mangleLlvmTy ui && mangleLlvmTy b == mangleLlvmTy uo) then m
  else { m with parMapPairs := m.parMapPairs ++ [(ui, uo)] }

private def MetaAcc.addTaskSpawn (pTy fnTy : Ty) (m : MetaAcc) : MetaAcc :=
  let up := pTy.unborrow
  let uf := fnTy.unborrow
  if m.taskSpawnPairs.any (fun (a, b) => mangleLlvmTy a == mangleLlvmTy up && mangleLlvmTy b == mangleLlvmTy uf) then m
  else { m with taskSpawnPairs := m.taskSpawnPairs ++ [(up, uf)] }

private def MetaAcc.addTrapCatch (argTy resTy : Ty) (m : MetaAcc) : MetaAcc :=
  let ua := argTy.unborrow
  let ur := resTy.unborrow
  if m.trapCatchPairs.any (fun (a, b) => mangleLlvmTy a == mangleLlvmTy ua && mangleLlvmTy b == mangleLlvmTy ur) then m
  else { m with trapCatchPairs := m.trapCatchPairs ++ [(ua, ur)] }

private def collectExprMeta (fuel : Nat) (acc : MetaAcc) (e : CoreExpr) : Except String MetaAcc :=
  match fuel with
  | 0 => .error "LLVM metadata collection recursion depth limit exceeded"
  | fuel' + 1 =>
    match e with
    | .stringLit s => .ok (acc.addStr s)
    | .dropVal _ ty => .ok (acc.addDrop ty)
    | .cloneVal _ ty => .ok (acc.addClone ty)
    | .arraySet _ _ _ ety => .ok (acc.addDrop ety)
    | .unary .chanNew _ (.tuple [.sender eTy, _]) => .ok (acc.addDrop eTy)
    | .unary .reqChanNew _ (.tuple [.reqSender qTy _, _]) => .ok (acc.addDrop qTy)
    | .unary .secMapClear _ (.secondaryMap _ valTy) => .ok (acc.addDrop valTy)
    | .unary .sliceToArray _ (.array elemTy) => .ok (acc.addClone elemTy)
    | .binary .arrayAppendSlice _ _ (.array elemTy) => .ok (acc.addClone elemTy)
    | .binary .arrayReplicate _ _ (.array elemTy) => .ok (acc.addClone elemTy |>.addDrop elemTy)
    | .primCall .slotMapSet [_, _, valAtom] _ => .ok (acc.addDrop valAtom.ty)
    | .primCall .slotMapUpdate [_, _, fnAtom] _ => .ok (acc.addDrop fnAtom.ty)
    | .primCall .slotMapDrain [_, _, fnAtom] _ => .ok (acc.addDrop fnAtom.ty)
    | .primCall .compactSlotMapSet [_, _, valAtom] _ => .ok (acc.addDrop valAtom.ty)
    | .primCall .compactSlotMapUpdate [_, _, fnAtom] _ => .ok (acc.addDrop fnAtom.ty)
    | .primCall .compactSlotMapDrain [_, _, fnAtom] _ => .ok (acc.addDrop fnAtom.ty)
    | .primCall .secMapSet [_, _, valAtom] _ => .ok (acc.addDrop valAtom.ty)
    | .primCall .compactSecMapSet [_, _, valAtom] _ => .ok (acc.addDrop valAtom.ty)
    | .primCall .gcArenaSet [_, _, valAtom] _ => .ok (acc.addDrop valAtom.ty)
    | .primCall .gcArenaCompact [_, _, chFnAtom, rmFnAtom] (.tuple [.gcArena eTy, _]) =>
      .ok ({ acc.addDrop eTy |>.addDrop chFnAtom.ty |>.addDrop rmFnAtom.ty with hasGcCompact := true })
    | .primCall .parJoin [fAtom, gAtom] (.tuple [aTy, bTy]) =>
      .ok (acc.addDrop fAtom.ty |>.addDrop gAtom.ty |>.addParJoin aTy |>.addParJoin bTy)
    | .primCall .parMap [arrAtom, fAtom] (.array outElemTy) =>
      let inElemTy := match arrAtom.ty.unborrow with | .array e => e | other => other
      .ok (acc.addDrop fAtom.ty |>.addParMap inElemTy outElemTy)
    | .primCall .taskScope [bodyAtom] _ => .ok (acc.addDrop bodyAtom.ty)
    | .primCall .taskScopeWith [_, bodyAtom] _ => .ok (acc.addDrop bodyAtom.ty)
    | .primCall .taskSpawn [_, pAtom, fnAtom] _ =>
      .ok (acc.addDrop fnAtom.ty |>.addTaskSpawn pAtom.ty fnAtom.ty)
    | .primCall .trapCatchPure [envAtom, fnAtom] _ =>
      let resTy := match fnAtom.ty.unborrow with | .fn _ r => r | _ => .unit
      .ok (acc.addDrop fnAtom.ty |>.addTrapCatch envAtom.ty resTy)
    | .letVal _ _ rhs body => do
      let a1 <- collectExprMeta fuel' acc rhs
      collectExprMeta fuel' a1 body
    | .caseBool _ onT onF _ => do
      let a1 <- collectExprMeta fuel' acc onT
      collectExprMeta fuel' a1 onF
    | .caseInt _ brs defB _ => do
      let a1 <- brs.foldlM (fun a (_, be) => collectExprMeta fuel' a be) acc
      collectExprMeta fuel' a1 defB
    | .atom _ | .unary _ _ _ | .binary _ _ _ _ | .callDirect _ _ _ | .callForeign _ _ _
    | .primCall _ _ _
    | .makeClosure _ _ _ | .callClosure _ _ _ | .makeTuple _ _ | .tupleProj _ _ _
    | .makeRecord _ _ _ | .recordProj _ _ _ _ | .recordSetInPlace _ _ _ _ _
    | .makeCtor _ _ _ _ | .ctorTag _ _ | .ctorProj _ _ _ _ _
    | .makeArray _ _ | .arraySwap _ _ _ _ | .borrowVal _ _ | .takeOwned _ _
    | .freeShallow _ | .trap _ _ =>
      .ok acc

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
        if !tyOwnsHeap prog u || done.any (fun x => mangleLlvmTy x == mangleLlvmTy u) then
          go fuel' rest done
        else
          let children? : Except String (List Ty) :=
            match u with
            | .array e | .box e | .arena e | .slotMap e | .compactSlotMap e | .gcArena e => .ok [e]
            | .secondaryMap _ v => .ok [v]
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
                | .unboxedTagged => .ok (a.ctors.foldl (fun acc c => acc ++ c.fields) [])
              | none => .error s!"unknown monomorphic ADT `{mn}` during drop/clone expansion"
            | .string | .strSlice | .slice _ | .fn _ _ | .int | .int32 | .uint32 | .uint64 | .byte | .float | .float32
            | .vec2 | .vec3 | .vec4 | .bool | .char | .unit
            | .console | .file | .arenaId _ | .slotId _ | .compactSlotId _ | .gcId _
            | .scope | .sender _ | .receiver _ | .reply _ | .awaiter _
            | .reqSender _ _ | .reqReceiver _ _ | .borrow _ => .ok []
          match children? with
          | .error err => .error err
          | .ok children => go fuel' (children ++ rest) (done ++ [u])
  go 1024 seeds []

private def emitDropHelper (prog : CoreProgram) (ty : Ty) : String :=
  let u := ty.unborrow
  let lt := llvmTy prog u
  let header := s!"define void {llvmDropName u}({lt} %v) \{"
  let st0 : EmitState := { nextId := 0, currentBlock := "entry", lines := [] }
  let stEnd : EmitState :=
    match u with
    | .string =>
      emitLine "  call void @xylem_str_free(ptr %v)" st0
    | .box elemTy =>
      let st1 :=
        if tyOwnsHeap prog elemTy then
          let elt := llvmTy prog elemTy
          let (elR, s) := freshReg "bel" st0
          let s := emitLine s!"  {elR} = load {elt}, ptr %v" s
          emitLine s!"  call void {llvmDropName elemTy}({elt} {elR})" s
        else st0
      emitLine "  call void @xylem_free(ptr %v)" st1
    | .array elemTy =>
      let st1 :=
        if tyOwnsHeap prog elemTy then
          let elemLlvm := llvmTy prog elemTy
          let (lenR, s) := emitArrLen "%v" st0
          let (dataR, s) := emitArrDataPtrRaw "%v" s
          let (loopLbl, s) := freshLbl "arr_drop_loop" s
          let (bodyLbl, s) := freshLbl "arr_drop_body" s
          let (doneLbl, s) := freshLbl "arr_drop_done" s
          let (iPhi, s) := freshReg "i" s
          let (condR, s) := freshReg "cond" s
          let (slotR, s) := freshReg "slot" s
          let (elR, s) := freshReg "el" s
          let (nextI, s) := freshReg "ni" s
          let s := emitLine s!"  br label %{loopLbl}" s
          let s := emitLabel loopLbl s
          let s := emitLine s!"  {iPhi} = phi i64 [ 0, %entry ], [ {nextI}, %{bodyLbl} ]" s
          let s := emitLine s!"  {condR} = icmp slt i64 {iPhi}, {lenR}" s
          let s := emitLine s!"  br i1 {condR}, label %{bodyLbl}, label %{doneLbl}" s
          let s := emitLabel bodyLbl s
          let s := emitLine s!"  {slotR} = getelementptr inbounds {elemLlvm}, ptr {dataR}, i64 {iPhi}" s
          let s := emitLine s!"  {elR} = load {elemLlvm}, ptr {slotR}" s
          let s := emitLine s!"  call void {llvmDropName elemTy}({elemLlvm} {elR})" s
          let s := emitLine s!"  {nextI} = add nuw i64 {iPhi}, 1" s
          let s := emitLine s!"  br label %{loopLbl}" s
          emitLabel doneLbl s
        else st0
      emitLine "  call void @xylem_arr_free(ptr %v)" st1
    | .arena elemTy | .gcArena elemTy =>
      let st1 :=
        if tyOwnsHeap prog elemTy then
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
    | .slotMap elemTy =>
      let st1 :=
        if tyOwnsHeap prog elemTy then
          let elemLlvm := llvmTy prog elemTy
          let (capR, s) := freshReg "cap" st0
          let (loopLbl, s) := freshLbl "sm_drop_loop" s
          let (bodyLbl, s) := freshLbl "sm_drop_body" s
          let (occLbl, s) := freshLbl "sm_drop_occ" s
          let (nextLbl, s) := freshLbl "sm_drop_next" s
          let (doneLbl, s) := freshLbl "sm_drop_done" s
          let (iPhi, s) := freshReg "i" s
          let (condR, s) := freshReg "cond" s
          let (occR, s) := freshReg "occ" s
          let (slotR, s) := freshReg "slot" s
          let (elR, s) := freshReg "el" s
          let (nextI, s) := freshReg "ni" s
          let s := emitLine s!"  {capR} = call i64 @xylem_slotmap_cap(ptr %v)" s
          let s := emitLine s!"  br label %{loopLbl}" s
          let s := emitLabel loopLbl s
          let s := emitLine s!"  {iPhi} = phi i64 [ 0, %entry ], [ {nextI}, %{nextLbl} ]" s
          let s := emitLine s!"  {condR} = icmp slt i64 {iPhi}, {capR}" s
          let s := emitLine s!"  br i1 {condR}, label %{bodyLbl}, label %{doneLbl}" s
          let s := emitLabel bodyLbl s
          let s := emitLine s!"  {occR} = call zeroext i1 @xylem_slotmap_slot_occupied(ptr %v, i64 {iPhi})" s
          let s := emitLine s!"  br i1 {occR}, label %{occLbl}, label %{nextLbl}" s
          let s := emitLabel occLbl s
          let s := emitLine s!"  {slotR} = call ptr @xylem_slotmap_slot_ptr_raw(ptr %v, i64 {iPhi})" s
          let s := emitLine s!"  {elR} = load {elemLlvm}, ptr {slotR}" s
          let s := emitLine s!"  call void {llvmDropName elemTy}({elemLlvm} {elR})" s
          let s := emitLine s!"  br label %{nextLbl}" s
          let s := emitLabel nextLbl s
          let s := emitLine s!"  {nextI} = add i64 {iPhi}, 1" s
          let s := emitLine s!"  br label %{loopLbl}" s
          emitLabel doneLbl s
        else st0
      emitLine "  call void @xylem_slotmap_free(ptr %v)" st1
    | .compactSlotMap elemTy =>
      let st1 :=
        if tyOwnsHeap prog elemTy then
          let elemLlvm := llvmTy prog elemTy
          let (capR, s) := freshReg "cap" st0
          let (loopLbl, s) := freshLbl "csm_drop_loop" s
          let (bodyLbl, s) := freshLbl "csm_drop_body" s
          let (occLbl, s) := freshLbl "csm_drop_occ" s
          let (nextLbl, s) := freshLbl "csm_drop_next" s
          let (doneLbl, s) := freshLbl "csm_drop_done" s
          let (iPhi, s) := freshReg "i" s
          let (condR, s) := freshReg "cond" s
          let (occR, s) := freshReg "occ" s
          let (slotR, s) := freshReg "slot" s
          let (elR, s) := freshReg "el" s
          let (nextI, s) := freshReg "ni" s
          let s := emitLine s!"  {capR} = call i64 @xylem_cslotmap_cap(ptr %v)" s
          let s := emitLine s!"  br label %{loopLbl}" s
          let s := emitLabel loopLbl s
          let s := emitLine s!"  {iPhi} = phi i64 [ 0, %entry ], [ {nextI}, %{nextLbl} ]" s
          let s := emitLine s!"  {condR} = icmp slt i64 {iPhi}, {capR}" s
          let s := emitLine s!"  br i1 {condR}, label %{bodyLbl}, label %{doneLbl}" s
          let s := emitLabel bodyLbl s
          let s := emitLine s!"  {occR} = call zeroext i1 @xylem_cslotmap_slot_occupied(ptr %v, i64 {iPhi})" s
          let s := emitLine s!"  br i1 {occR}, label %{occLbl}, label %{nextLbl}" s
          let s := emitLabel occLbl s
          let s := emitLine s!"  {slotR} = call ptr @xylem_cslotmap_slot_ptr_raw(ptr %v, i64 {iPhi})" s
          let s := emitLine s!"  {elR} = load {elemLlvm}, ptr {slotR}" s
          let s := emitLine s!"  call void {llvmDropName elemTy}({elemLlvm} {elR})" s
          let s := emitLine s!"  br label %{nextLbl}" s
          let s := emitLabel nextLbl s
          let s := emitLine s!"  {nextI} = add i64 {iPhi}, 1" s
          let s := emitLine s!"  br label %{loopLbl}" s
          emitLabel doneLbl s
        else st0
      emitLine "  call void @xylem_cslotmap_free(ptr %v)" st1
    | .secondaryMap _ valTy =>
      let st1 :=
        if tyOwnsHeap prog valTy then
          let valLlvm := llvmTy prog valTy
          let (capR, s) := freshReg "cap" st0
          let (loopLbl, s) := freshLbl "sec_drop_loop" s
          let (bodyLbl, s) := freshLbl "sec_drop_body" s
          let (occLbl, s) := freshLbl "sec_drop_occ" s
          let (nextLbl, s) := freshLbl "sec_drop_next" s
          let (doneLbl, s) := freshLbl "sec_drop_done" s
          let (iPhi, s) := freshReg "i" s
          let (condR, s) := freshReg "cond" s
          let (occR, s) := freshReg "occ" s
          let (slotR, s) := freshReg "slot" s
          let (elR, s) := freshReg "el" s
          let (nextI, s) := freshReg "ni" s
          let s := emitLine s!"  {capR} = call i64 @xylem_secmap_cap(ptr %v)" s
          let s := emitLine s!"  br label %{loopLbl}" s
          let s := emitLabel loopLbl s
          let s := emitLine s!"  {iPhi} = phi i64 [ 0, %entry ], [ {nextI}, %{nextLbl} ]" s
          let s := emitLine s!"  {condR} = icmp slt i64 {iPhi}, {capR}" s
          let s := emitLine s!"  br i1 {condR}, label %{bodyLbl}, label %{doneLbl}" s
          let s := emitLabel bodyLbl s
          let s := emitLine s!"  {occR} = call zeroext i1 @xylem_secmap_slot_occupied(ptr %v, i64 {iPhi})" s
          let s := emitLine s!"  br i1 {occR}, label %{occLbl}, label %{nextLbl}" s
          let s := emitLabel occLbl s
          let s := emitLine s!"  {slotR} = call ptr @xylem_secmap_slot_ptr_raw(ptr %v, i64 {iPhi})" s
          let s := emitLine s!"  {elR} = load {valLlvm}, ptr {slotR}" s
          let s := emitLine s!"  call void {llvmDropName valTy}({valLlvm} {elR})" s
          let s := emitLine s!"  br label %{nextLbl}" s
          let s := emitLabel nextLbl s
          let s := emitLine s!"  {nextI} = add i64 {iPhi}, 1" s
          let s := emitLine s!"  br label %{loopLbl}" s
          emitLabel doneLbl s
        else st0
      emitLine "  call void @xylem_secmap_free(ptr %v)" st1
    | .tuple es =>
      let structTy := llvmStructTy (es.map (llvmTy prog))
      (es.foldl (fun (idx, s) ety =>
        if tyOwnsHeap prog ety then
          let elt := llvmTy prog ety
          let (ev, s1) := freshReg "tdv" s
          let s2 := emitLine s!"  {ev} = extractvalue {structTy} %v, {idx}" s1
          (idx + 1, emitLine s!"  call void {llvmDropName ety}({elt} {ev})" s2)
        else (idx + 1, s)) (0, st0)).2
    | .record mn =>
      let fields := match findMonoRecord prog mn with | some r => r.fields | none => []
      let structTy := llvmStructTy (fields.map (fun (_, t) => llvmTy prog t))
      (fields.foldl (fun (idx, s) (_, fty) =>
        if tyOwnsHeap prog fty then
          let flt := llvmTy prog fty
          let (fv, s1) := freshReg "rdv" s
          let s2 := emitLine s!"  {fv} = extractvalue {structTy} %v, {idx}" s1
          (idx + 1, emitLine s!"  call void {llvmDropName fty}({flt} {fv})" s2)
        else (idx + 1, s)) (0, st0)).2
    | .adt mn =>
      match findMonoAdt prog mn with
      | some madt =>
        match madt.repr with
        | .fieldlessEnum => st0
        | .unboxedWrapper inner =>
          if tyOwnsHeap prog inner then
            emitLine s!"  call void {llvmDropName inner}({llvmTy prog inner} %v)" st0
          else st0
        | .unboxedTagged =>
          match madt.ctors with
          | [single] =>
            let structTy := llvmStructTy (single.fields.map (llvmTy prog))
            (single.fields.foldl (fun (idx, s) fty =>
              if tyOwnsHeap prog fty then
                let flt := llvmTy prog fty
                let (fv, s1) := freshReg "adv" s
                let s2 := emitLine s!"  {fv} = extractvalue {structTy} %v, {idx}" s1
                (idx + 1, emitLine s!"  call void {llvmDropName fty}({flt} {fv})" s2)
              else (idx + 1, s)) (0, st0)).2
          | _ =>
            Id.run do
              let mut s := st0
              let (slot, s0) := emitEntryAlloca "dslot" lt s
              s := emitLine s!"  store {lt} %v, ptr {slot}" s0
              let (tagR, s1) := freshReg "dtag" s
              let (doneLbl, s2) := freshLbl "adt_drop_done" s1
              s := emitLine s!"  {tagR} = extractvalue {lt} %v, 0" s2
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
                if c.fields.any (tyOwnsHeap prog) then
                  let (payPtr, sp1) := freshReg "dpay" s
                  s := emitLine s!"  {payPtr} = getelementptr inbounds {lt}, ptr {slot}, i32 0, i32 1" sp1
                  let payStructTy := llvmStructTy (c.fields.map (llvmTy prog))
                  let mut idx : Nat := 0
                  for fty in c.fields do
                    if tyOwnsHeap prog fty then
                      let flt := llvmTy prog fty
                      let (fv, s1) := emitLoadField payStructTy payPtr idx flt s
                      s := emitLine s!"  call void {llvmDropName fty}({flt} {fv})" s1
                    idx := idx + 1
                s := emitLine s!"  br label %{doneLbl}" s
              return emitLabel doneLbl s
      | none => st0
    | .fn _ _ =>
      let (vtab, s1) := emitLoadField "{ ptr, ptr }" "%v" 0 "ptr" st0
      let (env, s2) := emitLoadField "{ ptr, ptr }" "%v" 1 "ptr" s1
      let (dropFn, s3) := emitLoadField "{ ptr, ptr, ptr }" vtab 1 "ptr" s2
      let s4 := emitLine s!"  call void {dropFn}(ptr {env})" s3
      emitLine "  call void @xylem_free(ptr %v)" s4
    | .int | .int32 | .uint32 | .uint64 | .byte | .float | .float32
    | .vec2 | .vec3 | .vec4 | .bool | .char | .unit | .console | .file
    | .slice _ | .strSlice
    | .arenaId _ | .slotId _ | .compactSlotId _ | .gcId _ | .scope
    | .sender _ | .receiver _ | .reply _ | .awaiter _
    | .reqSender _ _ | .reqReceiver _ _ | .borrow _ => st0
  finishFunctionLines header (emitLine "  ret void" stEnd)

private def emitDropSlotHelper (prog : CoreProgram) (ty : Ty) : String :=
  let u := ty.unborrow
  let lt := llvmTy prog u
  String.intercalate "\n"
    [ s!"define void {llvmDropSlotName u}(ptr %slot) \{"
    , "entry:"
    , s!"  %v = load {lt}, ptr %slot"
    , s!"  call void {llvmDropName u}({lt} %v)"
    , "  ret void"
    , "}"
    ]

private def emitGcRemapSupport : String :=
  String.intercalate "\n"
    [ "define i64 @xy_gc_remap_call(ptr %bfs, i64 %gid) {"
    , "entry:"
    , "  %ngid = call i64 @xylem_gc_bfs_remap(ptr %bfs, i64 %gid)"
    , "  ret i64 %ngid"
    , "}"
    , ""
    , "define void @xy_gc_remap_drop_env(ptr %bfs) {"
    , "entry:"
    , "  ret void"
    , "}"
    , ""
    , "define ptr @xy_gc_remap_clone_env(ptr %bfs) {"
    , "entry:"
    , "  ret ptr %bfs"
    , "}"
    , ""
    , "@xy_vtab_gc_remap = private constant { ptr, ptr, ptr } { ptr @xy_gc_remap_call, ptr @xy_gc_remap_drop_env, ptr @xy_gc_remap_clone_env }"
    ]

private def emitParJoinThunk (prog : CoreProgram) (retTy : Ty) : String :=
  let u := retTy.unborrow
  let rlt := llvmTy prog u
  let ctxTy := llvmStructTy ["ptr", rlt]
  String.intercalate "\n"
    [ s!"define void {llvmParJoinThunkName u}(ptr %ctx) \{"
    , "entry:"
    , "  %clo = load ptr, ptr %ctx"
    , "  %vtab = load ptr, ptr %clo"
    , "  %envp = getelementptr inbounds { ptr, ptr }, ptr %clo, i32 0, i32 1"
    , "  %env = load ptr, ptr %envp"
    , "  %fn = load ptr, ptr %vtab"
    , s!"  %res = call {rlt} %fn(ptr %env, i8 0)"
    , s!"  %resp = getelementptr inbounds {ctxTy}, ptr %ctx, i32 0, i32 1"
    , s!"  store {rlt} %res, ptr %resp"
    , "  ret void"
    , "}"
    ]

private def emitParMapChunk (prog : CoreProgram) (inTy outTy : Ty) : String :=
  let ui := inTy.unborrow
  let uo := outTy.unborrow
  let ilt := llvmTy prog ui
  let olt := llvmTy prog uo
  String.intercalate "\n"
    [ s!"define void {llvmParMapChunkName ui uo}(ptr %ctx, i64 %start, i64 %end) \{"
    , "entry:"
    , "  %inArr = load ptr, ptr %ctx"
    , "  %outp = getelementptr inbounds { ptr, ptr, ptr }, ptr %ctx, i32 0, i32 1"
    , "  %outArr = load ptr, ptr %outp"
    , "  %clop = getelementptr inbounds { ptr, ptr, ptr }, ptr %ctx, i32 0, i32 2"
    , "  %clo = load ptr, ptr %clop"
    , "  %vtab = load ptr, ptr %clo"
    , "  %envp = getelementptr inbounds { ptr, ptr }, ptr %clo, i32 0, i32 1"
    , "  %env = load ptr, ptr %envp"
    , "  %fn = load ptr, ptr %vtab"
    , "  %inDataP = getelementptr inbounds { i64, i64, i64, ptr }, ptr %inArr, i32 0, i32 3"
    , "  %inData = load ptr, ptr %inDataP"
    , "  %outDataP = getelementptr inbounds { i64, i64, i64, ptr }, ptr %outArr, i32 0, i32 3"
    , "  %outData = load ptr, ptr %outDataP"
    , "  br label %pm_loop"
    , "pm_loop:"
    , "  %i = phi i64 [ %start, %entry ], [ %ni, %pm_body ]"
    , "  %cond = icmp slt i64 %i, %end"
    , "  br i1 %cond, label %pm_body, label %pm_done"
    , "pm_body:"
    , s!"  %inslot = getelementptr inbounds {ilt}, ptr %inData, i64 %i"
    , s!"  %inval = load {ilt}, ptr %inslot"
    , s!"  %outval = call {olt} %fn(ptr %env, {ilt} %inval)"
    , s!"  %outslot = getelementptr inbounds {olt}, ptr %outData, i64 %i"
    , s!"  store {olt} %outval, ptr %outslot"
    , "  %ni = add nuw i64 %i, 1"
    , "  br label %pm_loop"
    , "pm_done:"
    , "  ret void"
    , "}"
    ]

private def emitTaskSpawnRunner (prog : CoreProgram) (payloadTy fnTy : Ty) : String :=
  let up := payloadTy.unborrow
  let uf := fnTy.unborrow
  let plt := llvmTy prog up
  let ctxTy := llvmStructTy ["ptr", plt]
  String.intercalate "\n"
    [ s!"define void {llvmTaskSpawnRunnerName up uf}(ptr %ctx) \{"
    , "entry:"
    , "  %clo = load ptr, ptr %ctx"
    , s!"  %pp = getelementptr inbounds {ctxTy}, ptr %ctx, i32 0, i32 1"
    , s!"  %payload = load {plt}, ptr %pp"
    , "  call void @xylem_free(ptr %ctx)"
    , "  %vtab = load ptr, ptr %clo"
    , "  %envp = getelementptr inbounds { ptr, ptr }, ptr %clo, i32 0, i32 1"
    , "  %env = load ptr, ptr %envp"
    , "  %fn = load ptr, ptr %vtab"
    , s!"  %_u = call i8 %fn(ptr %env, {plt} %payload)"
    , s!"  call void {llvmDropName uf}(ptr %clo)"
    , "  ret void"
    , "}"
    ]

private def emitTrapCatchRunner (prog : CoreProgram) (argTy resTy : Ty) : String :=
  let ua := argTy.unborrow
  let ur := resTy.unborrow
  let alt := llvmTy prog ua
  let rlt := llvmTy prog ur
  String.intercalate "\n"
    [ s!"define void {llvmTrapCatchRunnerName ua ur}(ptr %clo, ptr %argPtr, ptr %outPtr) \{"
    , "entry:"
    , s!"  %arg = load {alt}, ptr %argPtr"
    , "  %vtab = load ptr, ptr %clo"
    , "  %envp = getelementptr inbounds { ptr, ptr }, ptr %clo, i32 0, i32 1"
    , "  %env = load ptr, ptr %envp"
    , "  %fn = load ptr, ptr %vtab"
    , s!"  %res = call {rlt} %fn(ptr %env, {alt} %arg)"
    , s!"  store {rlt} %res, ptr %outPtr"
    , "  ret void"
    , "}"
    ]

private def emitCloneHelper (prog : CoreProgram) (ty : Ty) : String :=
  let u := ty.unborrow
  let lt := llvmTy prog u
  let header := s!"define {lt} {llvmCloneName u}({lt} %v) \{"
  let st0 : EmitState := { nextId := 0, currentBlock := "entry", lines := [] }
  let (retV, stEnd) : String × EmitState :=
    match u with
    | .string =>
      let (r, s) := freshReg "sc" st0
      (r, emitLine s!"  {r} = call ptr @xylem_str_clone(ptr %v)" s)
    | .box elemTy =>
      let elt := llvmTy prog elemTy
      let (elR, s) := freshReg "bel" st0
      let s := emitLine s!"  {elR} = load {elt}, ptr %v" s
      let (cv, s) :=
        if tyOwnsHeap prog elemTy then
          let (r, sa) := freshReg "bcel" s
          (r, emitLine s!"  {r} = call {elt} {llvmCloneName elemTy}({elt} {elR})" sa)
        else (elR, s)
      let (dst, s) := emitAllocStruct elt s
      (dst, emitLine s!"  store {elt} {cv}, ptr {dst}" s)
    | .array elemTy =>
      if !tyOwnsHeap prog elemTy then
        let (r, s) := freshReg "ac" st0
        (r, emitLine s!"  {r} = call ptr @xylem_arr_clone_raw(ptr %v)" s)
      else
        let elemLlvm := llvmTy prog elemTy
        let (lenR, s) := emitArrLen "%v" st0
        let (srcData, s) := emitArrDataPtrRaw "%v" s
        let (esz, s) := emitSizeOf elemLlvm s
        let (dstR, s) := freshReg "dst" s
        let s := emitLine s!"  {dstR} = call ptr @xylem_arr_new_filled_zero(i64 {esz}, i64 {lenR})" s
        let (dstData, s) := emitArrDataPtrRaw dstR s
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
        let s := emitLine s!"  br label %{loopLbl}" s
        let s := emitLabel loopLbl s
        let s := emitLine s!"  {iPhi} = phi i64 [ 0, %entry ], [ {nextI}, %{bodyLbl} ]" s
        let s := emitLine s!"  {condR} = icmp slt i64 {iPhi}, {lenR}" s
        let s := emitLine s!"  br i1 {condR}, label %{bodyLbl}, label %{doneLbl}" s
        let s := emitLabel bodyLbl s
        let s := emitLine s!"  {srcSlot} = getelementptr inbounds {elemLlvm}, ptr {srcData}, i64 {iPhi}" s
        let s := emitLine s!"  {elR} = load {elemLlvm}, ptr {srcSlot}" s
        let s := emitLine s!"  {clnR} = call {elemLlvm} {llvmCloneName elemTy}({elemLlvm} {elR})" s
        let s := emitLine s!"  {dstSlot} = getelementptr inbounds {elemLlvm}, ptr {dstData}, i64 {iPhi}" s
        let s := emitLine s!"  store {elemLlvm} {clnR}, ptr {dstSlot}" s
        let s := emitLine s!"  {nextI} = add nuw i64 {iPhi}, 1" s
        let s := emitLine s!"  br label %{loopLbl}" s
        (dstR, emitLabel doneLbl s)
    | .arena elemTy | .gcArena elemTy =>
      let elemLlvm := llvmTy prog elemTy
      let (lenR, s) := freshReg "len" st0
      let (dstR, s) := freshReg "dst" s
      let (dummyId, s) := emitEntryAlloca "did" "i64" s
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
      let s := emitLine s!"  {dstR} = call ptr @xylem_arena_clone_shell(ptr %v)" s
      let s := emitLine s!"  br label %{loopLbl}" s
      let s := emitLabel loopLbl s
      let s := emitLine s!"  {iPhi} = phi i64 [ 0, %entry ], [ {nextI}, %{bodyLbl} ]" s
      let s := emitLine s!"  {condR} = icmp slt i64 {iPhi}, {lenR}" s
      let s := emitLine s!"  br i1 {condR}, label %{bodyLbl}, label %{doneLbl}" s
      let s := emitLabel bodyLbl s
      let s := emitLine s!"  {srcSlot} = call ptr @xylem_arena_slot_ptr(ptr %v, i64 {iPhi})" s
      let s := emitLine s!"  {elR} = load {elemLlvm}, ptr {srcSlot}" s
      let (valToStore, s) :=
        if tyOwnsHeap prog elemTy then
          let (clnR, s1) := freshReg "cel" s
          (clnR, emitLine s!"  {clnR} = call {elemLlvm} {llvmCloneName elemTy}({elemLlvm} {elR})" s1)
        else (elR, s)
      let s := emitLine s!"  {dstSlot} = call ptr @xylem_arena_alloc_slot(ptr {dstR}, ptr {dummyId})" s
      let s := emitLine s!"  store {elemLlvm} {valToStore}, ptr {dstSlot}" s
      let s := emitLine s!"  {nextI} = add i64 {iPhi}, 1" s
      let s := emitLine s!"  br label %{loopLbl}" s
      (dstR, emitLabel doneLbl s)
    | .slotMap elemTy =>
      let (dstR, s) := freshReg "smdst" st0
      let s := emitLine s!"  {dstR} = call ptr @xylem_slotmap_clone_shell(ptr %v)" s
      if !tyOwnsHeap prog elemTy then
        (dstR, s)
      else
        let elemLlvm := llvmTy prog elemTy
        let (capR, s) := freshReg "cap" s
        let (loopLbl, s) := freshLbl "sm_cln_loop" s
        let (bodyLbl, s) := freshLbl "sm_cln_body" s
        let (occLbl, s) := freshLbl "sm_cln_occ" s
        let (nextLbl, s) := freshLbl "sm_cln_next" s
        let (doneLbl, s) := freshLbl "sm_cln_done" s
        let (iPhi, s) := freshReg "i" s
        let (condR, s) := freshReg "cond" s
        let (occR, s) := freshReg "occ" s
        let (slotR, s) := freshReg "slot" s
        let (elR, s) := freshReg "el" s
        let (clnR, s) := freshReg "cel" s
        let (nextI, s) := freshReg "ni" s
        let s := emitLine s!"  {capR} = call i64 @xylem_slotmap_cap(ptr {dstR})" s
        let s := emitLine s!"  br label %{loopLbl}" s
        let s := emitLabel loopLbl s
        let s := emitLine s!"  {iPhi} = phi i64 [ 0, %entry ], [ {nextI}, %{nextLbl} ]" s
        let s := emitLine s!"  {condR} = icmp slt i64 {iPhi}, {capR}" s
        let s := emitLine s!"  br i1 {condR}, label %{bodyLbl}, label %{doneLbl}" s
        let s := emitLabel bodyLbl s
        let s := emitLine s!"  {occR} = call zeroext i1 @xylem_slotmap_slot_occupied(ptr {dstR}, i64 {iPhi})" s
        let s := emitLine s!"  br i1 {occR}, label %{occLbl}, label %{nextLbl}" s
        let s := emitLabel occLbl s
        let s := emitLine s!"  {slotR} = call ptr @xylem_slotmap_slot_ptr_raw(ptr {dstR}, i64 {iPhi})" s
        let s := emitLine s!"  {elR} = load {elemLlvm}, ptr {slotR}" s
        let s := emitLine s!"  {clnR} = call {elemLlvm} {llvmCloneName elemTy}({elemLlvm} {elR})" s
        let s := emitLine s!"  store {elemLlvm} {clnR}, ptr {slotR}" s
        let s := emitLine s!"  br label %{nextLbl}" s
        let s := emitLabel nextLbl s
        let s := emitLine s!"  {nextI} = add i64 {iPhi}, 1" s
        let s := emitLine s!"  br label %{loopLbl}" s
        (dstR, emitLabel doneLbl s)
    | .compactSlotMap elemTy =>
      let (dstR, s) := freshReg "csmdst" st0
      let s := emitLine s!"  {dstR} = call ptr @xylem_cslotmap_clone_shell(ptr %v)" s
      if !tyOwnsHeap prog elemTy then
        (dstR, s)
      else
        let elemLlvm := llvmTy prog elemTy
        let (capR, s) := freshReg "cap" s
        let (loopLbl, s) := freshLbl "csm_cln_loop" s
        let (bodyLbl, s) := freshLbl "csm_cln_body" s
        let (occLbl, s) := freshLbl "csm_cln_occ" s
        let (nextLbl, s) := freshLbl "csm_cln_next" s
        let (doneLbl, s) := freshLbl "csm_cln_done" s
        let (iPhi, s) := freshReg "i" s
        let (condR, s) := freshReg "cond" s
        let (occR, s) := freshReg "occ" s
        let (slotR, s) := freshReg "slot" s
        let (elR, s) := freshReg "el" s
        let (clnR, s) := freshReg "cel" s
        let (nextI, s) := freshReg "ni" s
        let s := emitLine s!"  {capR} = call i64 @xylem_cslotmap_cap(ptr {dstR})" s
        let s := emitLine s!"  br label %{loopLbl}" s
        let s := emitLabel loopLbl s
        let s := emitLine s!"  {iPhi} = phi i64 [ 0, %entry ], [ {nextI}, %{nextLbl} ]" s
        let s := emitLine s!"  {condR} = icmp slt i64 {iPhi}, {capR}" s
        let s := emitLine s!"  br i1 {condR}, label %{bodyLbl}, label %{doneLbl}" s
        let s := emitLabel bodyLbl s
        let s := emitLine s!"  {occR} = call zeroext i1 @xylem_cslotmap_slot_occupied(ptr {dstR}, i64 {iPhi})" s
        let s := emitLine s!"  br i1 {occR}, label %{occLbl}, label %{nextLbl}" s
        let s := emitLabel occLbl s
        let s := emitLine s!"  {slotR} = call ptr @xylem_cslotmap_slot_ptr_raw(ptr {dstR}, i64 {iPhi})" s
        let s := emitLine s!"  {elR} = load {elemLlvm}, ptr {slotR}" s
        let s := emitLine s!"  {clnR} = call {elemLlvm} {llvmCloneName elemTy}({elemLlvm} {elR})" s
        let s := emitLine s!"  store {elemLlvm} {clnR}, ptr {slotR}" s
        let s := emitLine s!"  br label %{nextLbl}" s
        let s := emitLabel nextLbl s
        let s := emitLine s!"  {nextI} = add i64 {iPhi}, 1" s
        let s := emitLine s!"  br label %{loopLbl}" s
        (dstR, emitLabel doneLbl s)
    | .secondaryMap _ valTy =>
      let (dstR, s) := freshReg "secdst" st0
      let s := emitLine s!"  {dstR} = call ptr @xylem_secmap_clone_shell(ptr %v)" s
      if !tyOwnsHeap prog valTy then
        (dstR, s)
      else
        let valLlvm := llvmTy prog valTy
        let (capR, s) := freshReg "cap" s
        let (loopLbl, s) := freshLbl "sec_cln_loop" s
        let (bodyLbl, s) := freshLbl "sec_cln_body" s
        let (occLbl, s) := freshLbl "sec_cln_occ" s
        let (nextLbl, s) := freshLbl "sec_cln_next" s
        let (doneLbl, s) := freshLbl "sec_cln_done" s
        let (iPhi, s) := freshReg "i" s
        let (condR, s) := freshReg "cond" s
        let (occR, s) := freshReg "occ" s
        let (slotR, s) := freshReg "slot" s
        let (elR, s) := freshReg "el" s
        let (clnR, s) := freshReg "cel" s
        let (nextI, s) := freshReg "ni" s
        let s := emitLine s!"  {capR} = call i64 @xylem_secmap_cap(ptr {dstR})" s
        let s := emitLine s!"  br label %{loopLbl}" s
        let s := emitLabel loopLbl s
        let s := emitLine s!"  {iPhi} = phi i64 [ 0, %entry ], [ {nextI}, %{nextLbl} ]" s
        let s := emitLine s!"  {condR} = icmp slt i64 {iPhi}, {capR}" s
        let s := emitLine s!"  br i1 {condR}, label %{bodyLbl}, label %{doneLbl}" s
        let s := emitLabel bodyLbl s
        let s := emitLine s!"  {occR} = call zeroext i1 @xylem_secmap_slot_occupied(ptr {dstR}, i64 {iPhi})" s
        let s := emitLine s!"  br i1 {occR}, label %{occLbl}, label %{nextLbl}" s
        let s := emitLabel occLbl s
        let s := emitLine s!"  {slotR} = call ptr @xylem_secmap_slot_ptr_raw(ptr {dstR}, i64 {iPhi})" s
        let s := emitLine s!"  {elR} = load {valLlvm}, ptr {slotR}" s
        let s := emitLine s!"  {clnR} = call {valLlvm} {llvmCloneName valTy}({valLlvm} {elR})" s
        let s := emitLine s!"  store {valLlvm} {clnR}, ptr {slotR}" s
        let s := emitLine s!"  br label %{nextLbl}" s
        let s := emitLabel nextLbl s
        let s := emitLine s!"  {nextI} = add i64 {iPhi}, 1" s
        let s := emitLine s!"  br label %{loopLbl}" s
        (dstR, emitLabel doneLbl s)
    | .tuple es =>
      let structTy := llvmStructTy (es.map (llvmTy prog))
      let (_, dstV, sEnd) := es.foldl (fun (idx, acc, s) ety =>
        if tyOwnsHeap prog ety then
          let elt := llvmTy prog ety
          let (ev, s1) := freshReg "tev" s
          let s2 := emitLine s!"  {ev} = extractvalue {structTy} {acc}, {idx}" s1
          let (cv, s3) := freshReg "tc" s2
          let s4 := emitLine s!"  {cv} = call {elt} {llvmCloneName ety}({elt} {ev})" s3
          let (nv, s5) := freshReg "tins" s4
          (idx + 1, nv, emitLine s!"  {nv} = insertvalue {structTy} {acc}, {elt} {cv}, {idx}" s5)
        else (idx + 1, acc, s)) (0, "%v", st0)
      (dstV, sEnd)
    | .record mn =>
      let fields := match findMonoRecord prog mn with | some r => r.fields | none => []
      let structTy := llvmStructTy (fields.map (fun (_, t) => llvmTy prog t))
      let (_, dstV, sEnd) := fields.foldl (fun (idx, acc, s) (_, fty) =>
        if tyOwnsHeap prog fty then
          let flt := llvmTy prog fty
          let (fv, s1) := freshReg "rev" s
          let s2 := emitLine s!"  {fv} = extractvalue {structTy} {acc}, {idx}" s1
          let (cv, s3) := freshReg "rc" s2
          let s4 := emitLine s!"  {cv} = call {flt} {llvmCloneName fty}({flt} {fv})" s3
          let (nv, s5) := freshReg "rins" s4
          (idx + 1, nv, emitLine s!"  {nv} = insertvalue {structTy} {acc}, {flt} {cv}, {idx}" s5)
        else (idx + 1, acc, s)) (0, "%v", st0)
      (dstV, sEnd)
    | .adt mn =>
      match findMonoAdt prog mn with
      | some madt =>
        match madt.repr with
        | .fieldlessEnum => ("%v", st0)
        | .unboxedWrapper inner =>
          if tyOwnsHeap prog inner then
            let (r, s) := freshReg "uc" st0
            (r, emitLine s!"  {r} = call {lt} {llvmCloneName inner}({lt} %v)" s)
          else ("%v", st0)
        | .unboxedTagged =>
          match madt.ctors with
          | [single] =>
            let structTy := llvmStructTy (single.fields.map (llvmTy prog))
            let (_, dstV, sEnd) := single.fields.foldl (fun (idx, acc, s) fty =>
              if tyOwnsHeap prog fty then
                let flt := llvmTy prog fty
                let (fv, s1) := freshReg "aev" s
                let s2 := emitLine s!"  {fv} = extractvalue {structTy} {acc}, {idx}" s1
                let (cv, s3) := freshReg "ac" s2
                let s4 := emitLine s!"  {cv} = call {flt} {llvmCloneName fty}({flt} {fv})" s3
                let (nv, s5) := freshReg "ains" s4
                (idx + 1, nv, emitLine s!"  {nv} = insertvalue {structTy} {acc}, {flt} {cv}, {idx}" s5)
              else (idx + 1, acc, s)) (0, "%v", st0)
            (dstV, sEnd)
          | _ =>
            Id.run do
              let mut s := st0
              let (srcSlot, s0a) := emitEntryAlloca "csrc" lt s
              let (dstSlot, s0b) := emitEntryAlloca "cdst" lt s0a
              s := emitLine s!"  store {lt} %v, ptr {srcSlot}" s0b
              let (tagR, s1) := freshReg "ctag" s
              let (defLbl, s2) := freshLbl "cln_def" s1
              let (mergeLbl, s3) := freshLbl "cln_merge" s2
              s := emitLine s!"  {tagR} = extractvalue {lt} %v, 0" s3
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
                if !c.fields.any (tyOwnsHeap prog) then
                  let endBlk := s.currentBlock
                  s := emitLine s!"  br label %{mergeLbl}" s
                  phiEntries := phiEntries ++ [("%v", endBlk)]
                else
                  s := emitLine s!"  store {lt} zeroinitializer, ptr {dstSlot}" s
                  s := emitLine s!"  store i32 {c.tag}, ptr {dstSlot}" s
                  let (srcPay, sp1) := freshReg "cspay" s
                  let (dstPay, sp2) := freshReg "cdpay" sp1
                  s := emitLine s!"  {srcPay} = getelementptr inbounds {lt}, ptr {srcSlot}, i32 0, i32 1" sp2
                  s := emitLine s!"  {dstPay} = getelementptr inbounds {lt}, ptr {dstSlot}, i32 0, i32 1" s
                  let payStructTy := llvmStructTy (c.fields.map (llvmTy prog))
                  let mut idx : Nat := 0
                  for fty in c.fields do
                    let flt := llvmTy prog fty
                    let (fv, s1) := emitLoadField payStructTy srcPay idx flt s
                    let (cv, s2) :=
                      if tyOwnsHeap prog fty then
                        let (r, sa) := freshReg "fc" s1
                        (r, emitLine s!"  {r} = call {flt} {llvmCloneName fty}({flt} {fv})" sa)
                      else (fv, s1)
                    s := emitStoreField payStructTy dstPay idx flt cv s2
                    idx := idx + 1
                  let (cval, sL) := freshReg "cval" s
                  s := emitLine s!"  {cval} = load {lt}, ptr {dstSlot}" sL
                  let endBlk := s.currentBlock
                  s := emitLine s!"  br label %{mergeLbl}" s
                  phiEntries := phiEntries ++ [(cval, endBlk)]
              s := emitLabel defLbl s
              s := emitTrapBranch "@.str.trap.unreach" s
              s := emitLabel mergeLbl s
              let (phiR, sFin) := freshReg "acln" s
              let phiStr := String.intercalate ", " (phiEntries.map (fun (v, b) => s!"[ {v}, %{b} ]"))
              s := emitLine s!"  {phiR} = phi {lt} {phiStr}" sFin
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
    | .int | .int32 | .uint32 | .uint64 | .byte | .float | .float32
    | .vec2 | .vec3 | .vec4 | .bool | .char | .unit | .console | .file
    | .slice _ | .strSlice
    | .arenaId _ | .slotId _ | .compactSlotId _ | .gcId _ | .scope
    | .sender _ | .receiver _ | .reply _ | .awaiter _
    | .reqSender _ _ | .reqReceiver _ _ | .borrow _ => ("%v", st0)
  finishFunctionLines header (emitLine s!"  ret {lt} {retV}" stEnd)

private def emitClosureSupport (prog : CoreProgram) (clo : CoreClosureFn) : String :=
  let encName := encodeLlvmIdent clo.name
  let dropFnName := s!"@xy_drop_env_{encName}"
  let cloneFnName := s!"@xy_clone_env_{encName}"
  let dropBlock :=
    if clo.captures.isEmpty then
      s!"define void {dropFnName}(ptr %env) \{\nentry:\n  ret void\n}"
    else
      let envStructTy := llvmStructTy (clo.captures.map (fun (_, t) => llvmTy prog t))
      let st0 : EmitState := { nextId := 0, currentBlock := "entry", lines := [] }
      let (_, st1) := clo.captures.foldl (fun (idx, s) (_, cty) =>
        if tyOwnsHeap prog cty then
          let clt := llvmTy prog cty
          let (cv, s1) := emitLoadField envStructTy "%env" idx clt s
          (idx + 1, emitLine s!"  call void {llvmDropName cty}({clt} {cv})" s1)
        else (idx + 1, s)) (0, st0)
      let st2 := emitLine "  call void @xylem_free(ptr %env)" st1
      finishFunctionLines s!"define void {dropFnName}(ptr %env) \{" (emitLine "  ret void" st2)
  let cloneBlock :=
    if clo.captures.isEmpty then
      s!"define ptr {cloneFnName}(ptr %env) \{\nentry:\n  ret ptr null\n}"
    else
      let envStructTy := llvmStructTy (clo.captures.map (fun (_, t) => llvmTy prog t))
      let st0 : EmitState := { nextId := 0, currentBlock := "entry", lines := [] }
      let (dst, s0) := emitAllocStruct envStructTy st0
      let (_, sEnd) := clo.captures.foldl (fun (idx, s) (_, cty) =>
        let clt := llvmTy prog cty
        let (cv, s1) := emitLoadField envStructTy "%env" idx clt s
        let (ncv, s2) :=
          if tyOwnsHeap prog cty then
            let (r, sa) := freshReg "cc" s1
            (r, emitLine s!"  {r} = call {clt} {llvmCloneName cty}({clt} {cv})" sa)
          else (cv, s1)
        (idx + 1, emitStoreField envStructTy dst idx clt ncv s2)) (0, s0)
      finishFunctionLines s!"define ptr {cloneFnName}(ptr %env) \{" (emitLine s!"  ret ptr {dst}" sEnd)
  let vtabLine :=
    s!"{llvmVtabName clo.name} = private constant \{ ptr, ptr, ptr } \{ ptr {llvmCloFnName clo.name}, ptr {dropFnName}, ptr {cloneFnName} }"
  String.intercalate "\n\n" [dropBlock, cloneBlock, vtabLine]

private def emitFunction (prog : CoreProgram) (strTbl : StrTable) (fn : CoreFn) : Except String String := do
  let retLlvm <- llvmTyChecked prog fn.retTy
  let mut callerParamLlvmTys : List String := []
  for (_, t) in fn.params do
    let lt <- llvmTyChecked prog t
    callerParamLlvmTys := callerParamLlvmTys ++ [lt]
  let paramDefs := fn.params.map (fun (n, t) => s!"{llvmParamAttr prog t} {llvmParamName n}")
  let initMap : VarMap := fn.params.map (fun (n, _) => (n, llvmParamName n))
  let header := s!"define {retLlvm} {llvmFnName fn.name}({String.intercalate ", " paramDefs}) \{"
  let st0 : EmitState :=
    { nextId := 0, currentBlock := "entry", lines := [], loopSelf := if isLoopInstance fn.name then some fn.name else none }
  let tailCtx : TailCtx := { retLlvm := retLlvm, callerParamLlvmTys := callerParamLlvmTys }
  let (_, st1) <- emitExpr (llvmExprDepth fn.body + 1) prog strTbl initMap (some tailCtx) fn.body st0
  .ok (finishFunctionLines header st1)

private def emitClosureFunction (prog : CoreProgram) (strTbl : StrTable) (clo : CoreClosureFn) :
    Except String String := do
  let retLlvm <- llvmTyChecked prog clo.retTy
  let mut callerParamLlvmTys : List String := ["ptr"]
  for (_, t) in clo.params do
    let lt <- llvmTyChecked prog t
    callerParamLlvmTys := callerParamLlvmTys ++ [lt]
  for (_, t) in clo.captures do
    let _ <- llvmTyChecked prog t
  let paramDefs :=
    "ptr %env_ptr" :: clo.params.map (fun (n, t) => s!"{llvmParamAttr prog t} {llvmParamName n}")
  let header := s!"define {retLlvm} {llvmCloFnName clo.name}({String.intercalate ", " paramDefs}) \{"
  let st0 : EmitState := { nextId := 0, currentBlock := "entry", lines := [] }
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
  let tailCtx : TailCtx := { retLlvm := retLlvm, callerParamLlvmTys := callerParamLlvmTys }
  let (_, st2) <- emitExpr (llvmExprDepth clo.body + 1) prog strTbl initMap (some tailCtx) clo.body st1
  .ok (finishFunctionLines header st2)

private def emitMainWrapper (mainFn : CoreFn) : Except String String := do
  let bodyLines : List String <-
    match mainFn.params, mainFn.retTy with
    | [(_, .console)], .console =>
      .ok
        [ "  %_c = call i8 @xy_fn_main(i8 0)"
        , "  call void @xylem_check_leaks_if_enabled()"
        , "  ret i32 0"
        ]
    | [(_, .console)], .tuple [.console, .int] =>
      .ok
        [ "  %res = call { i8, i64 } @xy_fn_main(i8 0)"
        , "  %code64 = extractvalue { i8, i64 } %res, 1"
        , "  %code32 = trunc i64 %code64 to i32"
        , "  call void @xylem_check_leaks_if_enabled()"
        , "  ret i32 %code32"
        ]
    | [], .int =>
      .ok
        [ "  %res = call i64 @xy_fn_main()"
        , "  call void @xylem_print_i64(i64 %res)"
        , "  call void @xylem_check_leaks_if_enabled()"
        , "  ret i32 0"
        ]
    | [], .int32 =>
      .ok
        [ "  %res = call i32 @xy_fn_main()"
        , "  call void @xylem_print_i32(i32 %res)"
        , "  call void @xylem_check_leaks_if_enabled()"
        , "  ret i32 0"
        ]
    | [], .uint32 =>
      .ok
        [ "  %res = call i32 @xy_fn_main()"
        , "  call void @xylem_print_u32(i32 %res)"
        , "  call void @xylem_check_leaks_if_enabled()"
        , "  ret i32 0"
        ]
    | [], .uint64 =>
      .ok
        [ "  %res = call i64 @xy_fn_main()"
        , "  call void @xylem_print_u64(i64 %res)"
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
    | [], .float32 =>
      .ok
        [ "  %res = call float @xy_fn_main()"
        , "  call void @xylem_print_f32(float %res)"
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
    ([ "define i32 @main(i32 %argc, ptr %argv) {"
     , "entry:"
     , "  call void @xylem_init_args(i32 %argc, ptr %argv)"
     ] ++ bodyLines ++ [ "}" ])

/-- Emit a complete standalone LLVM IR module (`.ll`) from a Milestone 3 `CoreProgram`.
    Fails closed (`.error`) if expression depth, type nesting, metadata expansion, or
    variable/string resolution limits are exceeded. -/
def emitLlvmModule (prog : CoreProgram) (includeMainWrapper : Bool := true) : Except String String := do
  -- 1. Collect all string literals + drop/clone seed types + Stage 2/3 trampolines across the program.
  let mut macc : MetaAcc := {}
  for f in prog.functions do
    macc <- collectExprMeta (llvmExprDepth f.body + 1) macc f.body
  for c in prog.closures do
    macc <- collectExprMeta (llvmExprDepth c.body + 1) macc c.body
    for (_, cty) in c.captures do
      if tyOwnsHeap prog cty then
        macc := macc.addDrop cty |>.addClone cty
  if let some mf := prog.functions.find? (fun f => f.name == "main") then
    if tyOwnsHeap prog mf.retTy && mf.retTy != .string then
      macc := macc.addDrop mf.retTy

  let strTbl : StrTable :=
    (List.range macc.strs.length).zip macc.strs |>.map fun (idx, s) =>
      (s, s!"@.str.lit.{idx}", s.toUTF8.size)

  let strGlobalLines : List String :=
    strTbl.map fun (s, gName, byteLen) =>
      s!"{gName} = private unnamed_addr constant [{byteLen + 1} x i8] {formatLlvmBytes s.toUTF8}"

  let mut seenCSyms : List (String × String) := []
  let mut foreignDeclLines : List String := []
  for ff in prog.foreigns do
    for pt in ff.paramTys do
      let _ <- llvmTyChecked prog pt
    let _ <- llvmTyChecked prog ff.retTy
    let ps :=
      match ff.paramTys with
      | [.unit] => []
      | pts => pts.map (ffiParamTyStr prog)
    let declLine := s!"declare {ffiRetTyStr prog ff.retTy} @{ff.cSymbol}({String.intercalate ", " ps})"
    match seenCSyms.find? (fun (sym, _) => sym == ff.cSymbol) with
    | some (_, prevLine) =>
      if prevLine != declLine then
        .error s!"conflicting C ABI declarations for foreign symbol `@{ff.cSymbol}` (`{prevLine}` vs `{declLine}`)"
    | none =>
      seenCSyms := (ff.cSymbol, declLine) :: seenCSyms
      foreignDeclLines := foreignDeclLines ++ [declLine]

  for a in prog.adts do
    let _ <- llvmTyChecked prog (.adt a.monoName)
  for r in prog.records do
    let _ <- llvmTyChecked prog (.record r.monoName)

  let allDropTys <- expandTransitiveTys prog macc.dropTys
  let allCloneTys <- expandTransitiveTys prog macc.cloneTys
  for dt in allDropTys do
    let _ <- llvmTyChecked prog dt
  for ct in allCloneTys do
    let _ <- llvmTyChecked prog ct

  let preamble : List String :=
    [ s!"; Xylem compiled module: {prog.moduleName} (layer: {prog.layer.name})"
    , "@.str.trap.ovf = private unnamed_addr constant [17 x i8] c\"integer overflow\\00\""
    , "@.str.trap.div0 = private unnamed_addr constant [17 x i8] c\"division by zero\\00\""
    , "@.str.trap.shift = private unnamed_addr constant [21 x i8] c\"invalid shift amount\\00\""
    , "@.str.trap.nan = private unnamed_addr constant [17 x i8] c\"non-finite float\\00\""
    , "@.str.trap.bovf = private unnamed_addr constant [14 x i8] c\"byte overflow\\00\""
    , "@.str.trap.oob = private unnamed_addr constant [20 x i8] c\"index out of bounds\\00\""
    , "@.str.trap.handle = private unnamed_addr constant [15 x i8] c\"invalid handle\\00\""
    , "@.str.trap.assert = private unnamed_addr constant [17 x i8] c\"assertion failed\\00\""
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
       , "declare void @xylem_print_i32(i32)"
       , "declare void @xylem_print_u32(i32)"
       , "declare void @xylem_print_u64(i64)"
       , "declare void @xylem_print_byte(i8 zeroext)"
       , "declare void @xylem_print_f64(double)"
       , "declare void @xylem_print_f32(float)"
       , "declare double @xylem_f64_sin(double)"
       , "declare double @xylem_f64_cos(double)"
       , "declare double @xylem_f64_tan(double)"
       , "declare double @xylem_f64_asin(double)"
       , "declare double @xylem_f64_acos(double)"
       , "declare double @xylem_f64_floor(double)"
       , "declare double @xylem_f64_ceil(double)"
       , "declare double @xylem_f64_round(double)"
       , "declare double @xylem_f64_exp(double)"
       , "declare double @xylem_f64_log(double)"
       , "declare double @xylem_f64_atan2(double, double)"
       , "declare double @xylem_f64_pow(double, double)"
       , "declare float @xylem_f32_sin(float)"
       , "declare float @xylem_f32_cos(float)"
       , "declare float @xylem_f32_tan(float)"
       , "declare float @xylem_f32_asin(float)"
       , "declare float @xylem_f32_acos(float)"
       , "declare float @xylem_f32_floor(float)"
       , "declare float @xylem_f32_ceil(float)"
       , "declare float @xylem_f32_round(float)"
       , "declare float @xylem_f32_exp(float)"
       , "declare float @xylem_f32_log(float)"
       , "declare float @xylem_f32_atan2(float, float)"
       , "declare float @xylem_f32_pow(float, float)"
       , "declare void @xylem_print_bool(i1 zeroext)"
       , "declare void @xylem_print_char(i32)"
       , "declare void @xylem_print_str(ptr)"
       , "declare void @xylem_print_unit()"
       , "declare ptr @xylem_str_from_lit(ptr, i64)"
       , "declare ptr @xylem_str_clone(ptr)"
       , "declare void @xylem_str_free(ptr)"
       , "declare i64 @xylem_str_len(ptr)"
       , "declare ptr @xylem_str_append(ptr, ptr)"
       , "declare ptr @xylem_str_append_slice(ptr, ptr, i64)"
       , "declare ptr @xylem_str_push_char(ptr, i32)"
       , "declare i32 @xylem_strslice_char_at(ptr, i64, i64)"
       , "declare ptr @xylem_str_from_int(i64)"
       , "declare zeroext i1 @xylem_str_eq(ptr, ptr)"
       , "declare i32 @xylem_str_cmp(ptr, ptr)"
       , "declare zeroext i8 @xylem_str_byte_at(ptr, i64)"
       , "declare ptr @xylem_str_from_utf8_arr(ptr, ptr)"
       , "declare ptr @xylem_str_from_utf8_lossy(ptr)"
       , "declare ptr @xylem_arr_new(i64, i64)"
       , "declare ptr @xylem_arr_new_filled_zero(i64, i64)"
       , "declare i64 @xylem_arr_len(ptr)"
       , "declare ptr @xylem_arr_slot_ptr(ptr, i64)"
       , "declare ptr @xylem_arr_push_slot(ptr)"
       , "declare ptr @xylem_arr_pop_slot(ptr)"
       , "declare void @xylem_arr_swap(ptr, i64, i64)"
       , "declare ptr @xylem_arr_append(ptr, ptr)"
       , "declare ptr @xylem_arr_append_slice_raw(ptr, ptr, i64)"
       , "declare i64 @xylem_arr_ensure_extra(ptr, i64)"
       , "declare void @xylem_arr_set_len(ptr, i64)"
       , "declare ptr @xylem_arr_from_raw_bytes(ptr, i64)"
       , "declare ptr @xylem_arr_clone_raw(ptr)"
       , "declare void @xylem_arr_free(ptr)"
       , "declare ptr @xylem_empty_buf_ptr()"
       , "declare ptr @xylem_arr_data_ptr(ptr)"
       , "declare ptr @xylem_str_data_ptr(ptr)"
       , "declare zeroext i1 @xylem_utf8_is_boundary(ptr, i64, i64)"
       , "declare zeroext i1 @xylem_strslice_eq(ptr, i64, ptr, i64)"
       , "declare i32 @xylem_strslice_cmp(ptr, i64, ptr, i64)"
       , "declare ptr @xylem_strslice_to_string(ptr, i64)"
       , "declare i64 @xylem_hash_bytes(ptr, i64)"
       , "declare i64 @xylem_hash_str(ptr)"
       , "declare ptr @xylem_debug_const(i64)"
       , "declare ptr @xylem_debug_uint64(i64)"
       , "declare ptr @xylem_debug_float(double)"
       , "declare ptr @xylem_debug_vec2(float, float)"
       , "declare ptr @xylem_debug_vec3(float, float, float)"
       , "declare ptr @xylem_debug_vec4(float, float, float, float)"
       , "declare ptr @xylem_debug_char(i32)"
       , "declare ptr @xylem_debug_quote_bytes(ptr, i64)"
       , "declare ptr @xylem_debug_quote_str(ptr)"
       , "declare ptr @xylem_debug_handle2(i64, i64)"
       , "declare ptr @xylem_debug_handle3(i64, i64, i64)"
       , "declare ptr @xylem_arena_new(i64)"
       , "declare i32 @xylem_arena_uid(ptr)"
       , "declare ptr @xylem_arena_clone_shell(ptr)"
       , "declare i64 @xylem_arena_len(ptr)"
       , "declare ptr @xylem_arena_alloc_slot(ptr, ptr)"
       , "declare ptr @xylem_arena_slot_ptr(ptr, i64)"
       , "declare ptr @xylem_arena_slot_ptr_checked(ptr, i64)"
       , "declare ptr @xylem_arena_try_slot_ptr(ptr, i64)"
       , "declare zeroext i1 @xylem_arena_next(ptr, ptr, ptr)"
       , "declare void @xylem_arena_free(ptr)"
       , "declare ptr @xylem_slotmap_new(i64)"
       , "declare i64 @xylem_slotmap_uid(ptr)"
       , "declare i64 @xylem_slotmap_len(ptr)"
       , "declare i64 @xylem_slotmap_cap(ptr)"
       , "declare zeroext i1 @xylem_slotmap_slot_occupied(ptr, i64)"
       , "declare ptr @xylem_slotmap_slot_ptr_raw(ptr, i64)"
       , "declare ptr @xylem_slotmap_insert_slot(ptr, ptr, ptr)"
       , "declare ptr @xylem_slotmap_try_slot_ptr(ptr, i64, i32, i32)"
       , "declare zeroext i1 @xylem_slotmap_next(ptr, ptr, ptr)"
       , "declare zeroext i1 @xylem_slotmap_remove_slot(ptr, i64, i32, i32, ptr)"
       , "declare ptr @xylem_slotmap_clone_shell(ptr)"
       , "declare void @xylem_slotmap_free(ptr)"
       , "declare ptr @xylem_cslotmap_new(i64)"
       , "declare i64 @xylem_cslotmap_uid(ptr)"
       , "declare i64 @xylem_cslotmap_len(ptr)"
       , "declare i64 @xylem_cslotmap_cap(ptr)"
       , "declare zeroext i1 @xylem_cslotmap_slot_occupied(ptr, i64)"
       , "declare ptr @xylem_cslotmap_slot_ptr_raw(ptr, i64)"
       , "declare ptr @xylem_cslotmap_insert_slot(ptr, ptr)"
       , "declare ptr @xylem_cslotmap_try_slot_ptr(ptr, i64)"
       , "declare zeroext i1 @xylem_cslotmap_next(ptr, ptr, ptr)"
       , "declare zeroext i1 @xylem_cslotmap_remove_slot(ptr, i64, ptr)"
       , "declare ptr @xylem_cslotmap_clone_shell(ptr)"
       , "declare void @xylem_cslotmap_free(ptr)"
       , "declare ptr @xylem_secmap_new(i64, i64)"
       , "declare i64 @xylem_secmap_len(ptr)"
       , "declare i64 @xylem_secmap_cap(ptr)"
       , "declare zeroext i1 @xylem_secmap_slot_occupied(ptr, i64)"
       , "declare ptr @xylem_secmap_slot_ptr_raw(ptr, i64)"
       , "declare ptr @xylem_secmap_prepare_set(ptr, i64, i32, i32, ptr)"
       , "declare ptr @xylem_secmap_try_slot_ptr(ptr, i64, i32, i32)"
       , "declare zeroext i1 @xylem_secmap_remove_slot(ptr, i64, i32, i32, ptr)"
       , "declare void @xylem_secmap_clear_meta(ptr)"
       , "declare ptr @xylem_secmap_clone_shell(ptr)"
       , "declare void @xylem_secmap_free(ptr)"
       , "declare ptr @xylem_gc_bfs_new(i32, i32, i64)"
       , "declare void @xylem_gc_bfs_mark(ptr, i64)"
       , "declare i64 @xylem_gc_bfs_pop(ptr)"
       , "declare i64 @xylem_gc_bfs_live_count(ptr)"
       , "declare i64 @xylem_gc_bfs_order_at(ptr, i64)"
       , "declare i64 @xylem_gc_bfs_fwd_at(ptr, i64)"
       , "declare i64 @xylem_gc_bfs_remap(ptr, i64)"
       , "declare void @xylem_gc_bfs_free(ptr)"
       , "declare void @xylem_par_join_run(ptr, ptr, ptr, ptr)"
       , "declare void @xylem_par_for(i64, ptr, ptr)"
       , "declare ptr @xylem_scope_new()"
       , "declare void @xylem_scope_spawn(ptr, ptr, ptr)"
       , "declare void @xylem_scope_join_and_free(ptr)"
       , "declare ptr @xylem_chan_new(i64, ptr)"
       , "declare ptr @xylem_chan_clone_sender(ptr)"
       , "declare zeroext i1 @xylem_chan_send(ptr, ptr)"
       , "declare void @xylem_chan_close_sender(ptr)"
       , "declare zeroext i1 @xylem_chan_recv(ptr, ptr)"
       , "declare i32 @xylem_chan_try_recv(ptr, ptr)"
       , "declare i32 @xylem_chan_recv_timeout(ptr, i64, ptr)"
       , "declare i32 @xylem_chan_select2(ptr, ptr, i1 zeroext, i64, ptr, ptr)"
       , "declare void @xylem_chan_close_receiver(ptr)"
       , "declare ptr @xylem_oneshot_new(i64)"
       , "declare void @xylem_oneshot_send(ptr, ptr)"
       , "declare void @xylem_oneshot_recv(ptr, ptr)"
       , "declare ptr @xylem_reqchan_new(i64, i64, ptr)"
       , "declare ptr @xylem_reqchan_clone_sender(ptr)"
       , "declare zeroext i1 @xylem_reqchan_call(ptr, ptr, ptr)"
       , "declare void @xylem_reqchan_close_sender(ptr)"
       , "declare zeroext i1 @xylem_reqchan_accept(ptr, ptr, ptr)"
       , "declare i32 @xylem_reqchan_accept_timeout(ptr, i64, ptr, ptr)"
       , "declare void @xylem_reqchan_close_receiver(ptr)"
       , "declare i64 @xylem_cancel_new()"
       , "declare i64 @xylem_cancel_clone_token(i64)"
       , "declare void @xylem_cancel_trigger(i64)"
       , "declare void @xylem_cancel_close_trigger(i64)"
       , "declare zeroext i1 @xylem_cancel_is_cancelled(i64)"
       , "declare void @xylem_cancel_close_token(i64)"
       , "declare void @xylem_init_args(i32, ptr)"
       , "declare zeroext i1 @xylem_float_parse(ptr, i64, ptr)"
       , "declare void @xylem_console_print(ptr)"
       , "declare void @xylem_console_print_raw(ptr)"
       , "declare void @xylem_console_eprint(ptr)"
       , "declare void @xylem_console_eprint_raw(ptr)"
       , "declare ptr @xylem_console_read_line(ptr)"
       , "declare ptr @xylem_console_read_line_cancel(i64, i64, ptr)"
       , "declare ptr @xylem_file_open_write(ptr, ptr)"
       , "declare ptr @xylem_file_open_append(ptr, ptr)"
       , "declare ptr @xylem_file_open_read(ptr, ptr)"
       , "declare i64 @xylem_file_write(ptr, ptr)"
       , "declare i64 @xylem_file_write_bytes(ptr, ptr)"
       , "declare ptr @xylem_file_read_all(ptr, ptr)"
       , "declare ptr @xylem_file_read_bytes(ptr, ptr)"
       , "declare i64 @xylem_file_close(ptr)"
       , "declare zeroext i1 @xylem_file_exists(ptr)"
       , "declare i64 @xylem_file_remove(ptr)"
       , "declare i64 @xylem_file_rename(ptr, ptr)"
       , "declare i64 @xylem_file_sync(ptr)"
       , "declare i64 @xylem_file_size(ptr, ptr)"
       , "declare ptr @xylem_file_read_chunk(ptr, i64, ptr)"
       , "declare i64 @xylem_file_chmod(ptr, i64)"
       , "declare i64 @xylem_file_lock(ptr)"
       , "declare i64 @xylem_file_try_lock(ptr, ptr)"
       , "declare i64 @xylem_file_unlock(ptr)"
       , "declare zeroext i1 @xylem_trap_catch_pure(ptr, ptr, ptr, ptr, ptr)"
       , "declare i64 @xylem_crash_snap_open(ptr, ptr)"
       , "declare void @xylem_crash_snap_commit(i64, ptr)"
       , "declare void @xylem_crash_snap_close(i64)"
       , "declare void @xylem_signal_install_interrupt()"
       , "declare zeroext i1 @xylem_signal_was_interrupted()"
       , "declare void @xylem_signal_clear_interrupt()"
       , "declare ptr @xylem_os_random_bytes(i64, ptr)"
       , "declare ptr @xylem_dir_list(ptr, ptr)"
       , "declare i64 @xylem_dir_create_all(ptr)"
       , "declare i64 @xylem_dir_remove_all(ptr)"
       , "declare ptr @xylem_dir_cwd(ptr)"
       , "declare zeroext i1 @xylem_file_is_dir(ptr)"
       , "declare i64 @xylem_file_stat(ptr, ptr, ptr, ptr, ptr, ptr)"
       , "declare i64 @xylem_file_seek(ptr, i64, ptr)"
       , "declare ptr @xylem_env_all(ptr)"
       , "declare ptr @xylem_process_args(ptr)"
       , "declare i64 @xylem_process_run(ptr, ptr, ptr, ptr, ptr)"
       , "declare i64 @xylem_process_run_cancel(ptr, ptr, i64, i64, ptr, ptr, ptr)"
       , "declare i64 @xylem_process_run_bytes(ptr, ptr, ptr, ptr, ptr, i64, i64, ptr, ptr, ptr)"
       , "declare i64 @xylem_process_spawn(ptr, ptr, ptr, ptr, ptr)"
       , "declare i64 @xylem_process_write_stdin(i64, ptr, ptr)"
       , "declare void @xylem_process_close_stdin(i64)"
       , "declare ptr @xylem_process_read_stdout(i64, i64, i64, i64, ptr)"
       , "declare ptr @xylem_process_read_stderr(i64, i64, i64, i64, ptr)"
       , "declare i64 @xylem_process_kill(i64)"
       , "declare i64 @xylem_process_wait_cancel(i64, i64, i64, ptr)"
       , "declare i64 @xylem_process_close(i64)"
       , "declare ptr @xylem_env_get(ptr, ptr, ptr)"
       , "declare i64 @xylem_time_now_ms()"
       , "declare i64 @xylem_time_monotonic_ms()"
       , "declare i64 @xylem_time_monotonic_ns()"
       , "declare void @xylem_time_sleep_ms(i64)"
       , "declare i64 @xylem_io_error_classify(i64, ptr)"
       , "declare { i64, i1 } @llvm.sadd.with.overflow.i64(i64, i64)"
       , "declare { i64, i1 } @llvm.ssub.with.overflow.i64(i64, i64)"
       , "declare { i64, i1 } @llvm.smul.with.overflow.i64(i64, i64)"
       , "declare { i32, i1 } @llvm.sadd.with.overflow.i32(i32, i32)"
       , "declare { i32, i1 } @llvm.ssub.with.overflow.i32(i32, i32)"
       , "declare { i32, i1 } @llvm.smul.with.overflow.i32(i32, i32)"
       , "declare { i64, i1 } @llvm.uadd.with.overflow.i64(i64, i64)"
       , "declare { i64, i1 } @llvm.usub.with.overflow.i64(i64, i64)"
       , "declare { i64, i1 } @llvm.umul.with.overflow.i64(i64, i64)"
       , "declare { i32, i1 } @llvm.uadd.with.overflow.i32(i32, i32)"
       , "declare { i32, i1 } @llvm.usub.with.overflow.i32(i32, i32)"
       , "declare { i32, i1 } @llvm.umul.with.overflow.i32(i32, i32)"
       , "declare { i8, i1 } @llvm.uadd.with.overflow.i8(i8, i8)"
       , "declare { i8, i1 } @llvm.usub.with.overflow.i8(i8, i8)"
       , "declare { i8, i1 } @llvm.umul.with.overflow.i8(i8, i8)"
       , "declare double @llvm.fabs.f64(double)"
       , "declare double @llvm.sqrt.f64(double)"
       , "declare float @llvm.fabs.f32(float)"
       , "declare float @llvm.sqrt.f32(float)"
       , "declare i64 @llvm.fshl.i64(i64, i64, i64)"
       , "declare i32 @llvm.fshl.i32(i32, i32, i32)"
       , "declare i8 @llvm.fshl.i8(i8, i8, i8)"
       , "declare i64 @llvm.fshr.i64(i64, i64, i64)"
       , "declare i32 @llvm.fshr.i32(i32, i32, i32)"
       , "declare i8 @llvm.fshr.i8(i8, i8, i8)"
       , "declare i64 @llvm.ctpop.i64(i64)"
       , "declare i32 @llvm.ctpop.i32(i32)"
       , "declare i8 @llvm.ctpop.i8(i8)"
       , "declare i64 @llvm.ctlz.i64(i64, i1)"
       , "declare i32 @llvm.ctlz.i32(i32, i1)"
       , "declare i8 @llvm.ctlz.i8(i8, i1)"
       , "declare i64 @llvm.cttz.i64(i64, i1)"
       , "declare i32 @llvm.cttz.i32(i32, i1)"
       , "declare i8 @llvm.cttz.i8(i8, i1)"
       ]
    ++ foreignDeclLines
    ++ [""]

  let dropBlocks := allDropTys.map (emitDropHelper prog)
  let dropSlotBlocks := allDropTys.map (emitDropSlotHelper prog)
  let cloneBlocks := allCloneTys.map (emitCloneHelper prog)
  let gcRemapBlocks := if macc.hasGcCompact then [emitGcRemapSupport] else []
  let parJoinBlocks := macc.parJoinTys.map (emitParJoinThunk prog)
  let parMapBlocks := macc.parMapPairs.map (fun (it, ot) => emitParMapChunk prog it ot)
  let taskSpawnBlocks := macc.taskSpawnPairs.map (fun (pt, ft) => emitTaskSpawnRunner prog pt ft)
  let trapCatchBlocks := macc.trapCatchPairs.map (fun (at_, rt) => emitTrapCatchRunner prog at_ rt)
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
    ++ dropSlotBlocks
    ++ cloneBlocks
    ++ gcRemapBlocks
    ++ parJoinBlocks
    ++ parMapBlocks
    ++ taskSpawnBlocks
    ++ trapCatchBlocks
    ++ cloSupportBlocks
    ++ cloBlocks
    ++ fnBlocks
    ++ mainBlock
  .ok (String.intercalate "\n\n" allBlocks ++ "\n")

end Xylem.Pure
