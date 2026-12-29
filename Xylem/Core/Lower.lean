import Xylem.Core.TypeCheck
import Xylem.Core.CoreIr

namespace Xylem.Core

/-!
Whole-program monomorphization, lifetime erasure, closure conversion, nested pattern compilation
(with speculative borrows + atomic ownership commit), zero-check in-place nested record updates,
`deriving (Eq, Ord)` synthesis, and ANF lowering (`List TModule → CoreProgram`).
- Rejects polymorphic recursion explicitly at compile time.
- Auto-unboxes non-linear, non-recursive single-constructor single-field ADTs (`.unboxedWrapper`).
- Pure and total (zero `partial`).
-/

structure LowerError where
  file : String := "<lowering>"
  span : Span
  message : String
  deriving Repr, BEq

private def withLowerFile {α : Type} (file : String) (r : Except LowerError α) : Except LowerError α :=
  match r with
  | .ok v => .ok v
  | .error e => .error (if e.file == "<lowering>" then { e with file := file } else e)

structure ProgramCtx where
  entryLayer : Layer
  entryModuleName : String
  entryExports : List String
  adts : List AdtInfo
  records : List RecordInfo
  functions : List (TFn × Subst)
  fnFiles : List (String × String) := []
  foreigns : List CoreForeignFn

/-! Provably injective structural type mangler for monomorphization (zero fuel truncation;
    length-prefixed nominal names prevent any collision between user type `Arr_Int_E` and `Array Int`,
    or `Foo__Int` and `Foo Int`, at arbitrary nesting depth). -/
mutual
  def mangleTyList : List Ty -> List String
    | [] => []
    | t :: ts => mangleTy t :: mangleTyList ts

  def mangleTy : Ty -> String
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
    | .array e => "Arr_" ++ mangleTy e ++ "_E"
    | .slice e => "Slc_" ++ mangleTy e ++ "_E"
    | .strSlice => "StrSlc"
    | .box e => "Box_" ++ mangleTy e ++ "_E"
    | .arena e => "Arn_" ++ mangleTy e ++ "_E"
    | .arenaId e => "Aid_" ++ mangleTy e ++ "_E"
    | .slotMap e => "Smp_" ++ mangleTy e ++ "_E"
    | .slotId e => "Sid_" ++ mangleTy e ++ "_E"
    | .compactSlotMap e => "Csmp_" ++ mangleTy e ++ "_E"
    | .compactSlotId e => "Csid_" ++ mangleTy e ++ "_E"
    | .secondaryMap k v => "Sec_" ++ mangleTy k ++ "_" ++ mangleTy v ++ "_E"
    | .gcArena e => "Gca_" ++ mangleTy e ++ "_E"
    | .gcId e => "Gid_" ++ mangleTy e ++ "_E"
    | .scope => "Scope"
    | .sender e => "Snd_" ++ mangleTy e ++ "_E"
    | .receiver e => "Rcv_" ++ mangleTy e ++ "_E"
    | .reply e => "Rpl_" ++ mangleTy e ++ "_E"
    | .awaiter e => "Awt_" ++ mangleTy e ++ "_E"
    | .reqSender q r => "Rqs_" ++ mangleTy q ++ "_" ++ mangleTy r ++ "_E"
    | .reqReceiver q r => "Rqr_" ++ mangleTy q ++ "_" ++ mangleTy r ++ "_E"
    | .borrow inner => "Ref_" ++ mangleTy inner
    | .tuple es => "Tup" ++ toString es.length ++ "_" ++ String.intercalate "_" (mangleTyList es) ++ "_E"
    | .adt n => "A" ++ toString n.length ++ "_" ++ n
    | .record n => "R" ++ toString n.length ++ "_" ++ n
    | .fn ps r => "Fn" ++ toString ps.length ++ "_" ++ String.intercalate "_" (mangleTyList ps) ++ "_R_" ++ mangleTy r ++ "_E"
end

/-- Provably injective generic instantiation mangler: uses `$$` (which NEVER appears in `qualifyName`
    output, as `qualifyName` has at most one `$`!) so `f__Int` and `f a` instantiated at `Int`
    (`f$$1_Int`) can NEVER collide, while preserving 0-arg names like `main` and `Unboxed$addId`. -/
def mangleInst (base : String) (args : List Ty) : String :=
  if args.isEmpty then base
  else base ++ "$$" ++ toString args.length ++ "_" ++ String.intercalate "_" (args.map mangleTy)

abbrev RenameEnv := List (String × String × Ty)

def lookupRename (name : String) : RenameEnv -> Option (String × Ty)
  | [] => none
  | (orig, unique, ty) :: rest =>
    if orig == name then some (unique, ty) else lookupRename name rest

structure MonoState where
  nextTemp : Nat
  nextClosure : Nat
  adts : List MonoAdt
  records : List MonoRecord
  functions : List CoreFn
  closures : List CoreClosureFn
  doneFns : List String
  activeFns : List (String × List Ty)
  doneTypes : List String
  activeTypes : List String
  cyclicTypes : List String := []
  doneEqs : List String
  doneCmps : List String
  doneHashes : List String := []
  doneDebugs : List String := []

def freshName (pfx : String) (st : MonoState) : String × MonoState :=
  (s!"{pfx}_{st.nextTemp}", { st with nextTemp := st.nextTemp + 1 })

/-- Allocate a fresh Core IR variable derived from a user identifier, prefixed with `u_` so
    NO user identifier (even `_drp` or `_ret`) can ever collide with `DropReuse`'s reserved
    `_drp_*` / `_ret_*` temporary namespaces (`ProgramNoReservedNames` by construction!). -/
def freshUserName (orig : String) (st : MonoState) : String × MonoState :=
  freshName s!"u_{orig}" st

def freshClosureName (st : MonoState) : String × MonoState :=
  (s!"clo_{st.nextClosure}", { st with nextClosure := st.nextClosure + 1 })

def findAdtInfo (pctx : ProgramCtx) (name : String) : Option AdtInfo :=
  pctx.adts.find? (fun a => a.name == name)

def findRecordInfo (pctx : ProgramCtx) (name : String) : Option RecordInfo :=
  pctx.records.find? (fun r => r.name == name)

def findTFn (pctx : ProgramCtx) (name : String) : Option (TFn × Subst) :=
  pctx.functions.find? (fun (f, _) => f.name == name)

def findMonoAdt (st : MonoState) (monoName : String) : Option MonoAdt :=
  st.adts.find? (fun a => a.monoName == monoName)

def findMonoRecord (st : MonoState) (monoName : String) : Option MonoRecord :=
  st.records.find? (fun r => r.monoName == monoName)

/-- Check whether `targetMonoName` occurs inside a `Ty` (prevents unboxing recursive 1-field ADTs). -/
def tyMentionsAdt (target : String) : Ty -> Bool :=
  let rec go (fuel : Nat) (t : Ty) : Bool :=
    match fuel with
    | 0 => true
    | fuel' + 1 =>
      match t with
      | .adt n => n == target
      | .tuple es => es.any (go fuel')
      | .array e | .slice e | .box e | .arena e | .arenaId e | .slotMap e | .slotId e | .compactSlotMap e | .compactSlotId e | .gcArena e | .gcId e
      | .sender e | .receiver e | .reply e | .awaiter e | .borrow e => go fuel' e
      | .reqSender q r | .reqReceiver q r | .secondaryMap q r => go fuel' q || go fuel' r
      | .fn ps r => ps.any (go fuel') || go fuel' r
      | .int | .int32 | .uint32 | .uint64 | .byte | .float | .float32 | .vec2 | .vec3 | .vec4
      | .bool | .char | .string | .strSlice | .unit | .console | .file | .scope | .record _ => false
  go 48

/-- Select representation strategy for a monomorphized ADT:
    fieldless enums get bare integer tags, non-linear non-recursive 1-ctor 1-field ADTs
    automatically unbox (`.unboxedWrapper`), and all others use inline `.unboxedTagged`. -/
def chooseAdtRepr (isLinear : Bool) (monoName : String) (mctors : List MonoCtor) : AdtRepr :=
  if mctors.all (fun c => c.fields.isEmpty) then
    .fieldlessEnum
  else
    match mctors with
    | [single] =>
      match single.fields with
      | [innerTy] =>
        if !isLinear && !tyMentionsAdt monoName innerTy then .unboxedWrapper innerTy
        else .unboxedTagged
      | _ => .unboxedTagged
    | _ => .unboxedTagged

/-- Check whether a concrete `Ty` satisfies `Eq`.
    Uses explicit `baseName` on `MonoAdt`/`MonoRecord` (never lossy `splitOn "__"`), tracks
    `visited` types for recursion, and fails CLOSED on fuel exhaustion! -/
def checkConcreteEq (pctx : ProgramCtx) (sp : Span) (t : Ty) (st : MonoState) :
    Except LowerError Unit := do
  let rec go (fuel : Nat) (visited : List String) (ty : Ty) : Except LowerError Unit := do
    match fuel with
    | 0 => throw { span := sp, message := "Eq check recursion depth exceeded during lowering" }
    | fuel' + 1 =>
      match ty with
      | .int | .int32 | .uint32 | .uint64 | .byte | .float | .float32 | .vec2 | .vec3 | .vec4
      | .bool | .char | .string | .strSlice | .unit
      | .arenaId _ | .slotId _ | .compactSlotId _ | .gcId _ => return ()
      | .borrow inner => go fuel' visited inner
      | .array elem | .slice elem | .box elem => go fuel' visited elem
      | .arena _ | .slotMap _ | .compactSlotMap _ | .secondaryMap _ _ | .gcArena _ =>
        throw { span := sp, message := "heap arena/slot-map containers do not satisfy `Eq`" }
      | .console | .file | .scope
      | .sender _ | .receiver _ | .reply _ | .awaiter _ | .reqSender _ _ | .reqReceiver _ _ =>
        throw { span := sp, message := "linear IO/concurrency capability types do not satisfy `Eq`" }
      | .fn _ _ =>
        throw { span := sp, message := "cannot compare function values with `==` or `!=` (does not satisfy `Eq`)" }
      | .tuple es =>
        for e in es do go fuel' visited e
      | .adt monoName =>
        if visited.contains monoName then return ()
        let vis' := monoName :: visited
        match findMonoAdt st monoName with
        | some madt =>
          let baseName := if madt.baseName.isEmpty then monoName else madt.baseName
          match findAdtInfo pctx baseName with
          | some adt =>
            if !adt.hasEq || adt.isLinear then
              throw { span := sp, message := s!"type `{adt.displayName}` does not derive `Eq`" }
          | none =>
            throw { span := sp, message := s!"internal error: unknown ADT `{baseName}` during concrete `Eq` check" }
          for c in madt.ctors do
            for fty in c.fields do
              go fuel' vis' fty
        | none =>
          match findAdtInfo pctx monoName with
          | some adt =>
            if !adt.hasEq || adt.isLinear then
              throw { span := sp, message := s!"type `{adt.displayName}` does not derive `Eq`" }
          | none =>
            throw { span := sp, message := s!"internal error: unknown ADT `{monoName}` during concrete `Eq` check" }
      | .record monoName =>
        if visited.contains monoName then return ()
        let vis' := monoName :: visited
        match findMonoRecord st monoName with
        | some mrec =>
          let baseName := if mrec.baseName.isEmpty then monoName else mrec.baseName
          match findRecordInfo pctx baseName with
          | some r =>
            if !r.hasEq || r.isLinear then
              throw { span := sp, message := s!"record `{r.displayName}` does not derive `Eq`" }
          | none =>
            throw { span := sp, message := s!"internal error: unknown record `{baseName}` during concrete `Eq` check" }
          for (_, fty) in mrec.fields do
            go fuel' vis' fty
        | none =>
          match findRecordInfo pctx monoName with
          | some r =>
            if !r.hasEq || r.isLinear then
              throw { span := sp, message := s!"record `{r.displayName}` does not derive `Eq`" }
          | none =>
            throw { span := sp, message := s!"internal error: unknown record `{monoName}` during concrete `Eq` check" }
  go 128 [] t

/-- Resolve an `InferTy` under the owning module's HM substitution (when `useSubst = true`) +
    current specialization `tyMap`, erasing lifetimes into `Ty.borrow` and registering any
    referenced monomorphized ADTs & records. -/
def resolveConcreteTy (fuel : Nat) (pctx : ProgramCtx) (fnSubst : Subst)
    (tyMap : List (Nat × Ty)) (sp : Span) (t : InferTy) (st : MonoState)
    (useSubst : Bool := true) : Except LowerError (Ty × MonoState) := do
  match fuel with
  | 0 => throw { span := sp, message := "type monomorphization depth limit exceeded" }
  | fuel' + 1 =>
    let resolved := if useSubst then applySubst fnSubst t else t
    match resolved with
    | .int => return (.int, st)
    | .int32 => return (.int32, st)
    | .uint32 => return (.uint32, st)
    | .uint64 => return (.uint64, st)
    | .byte => return (.byte, st)
    | .float => return (.float, st)
    | .float32 => return (.float32, st)
    | .vec2 => return (.vec2, st)
    | .vec3 => return (.vec3, st)
    | .vec4 => return (.vec4, st)
    | .bool => return (.bool, st)
    | .char => return (.char, st)
    | .string => return (.string, st)
    | .unit => return (.unit, st)
    | .console => return (.console, st)
    | .file => return (.file, st)
    | .scope => return (.scope, st)
    | .array e =>
      let (ce, s') <- resolveConcreteTy fuel' pctx fnSubst tyMap sp e st useSubst
      return (.array ce, s')
    | .slice _ e =>
      let (ce, s') <- resolveConcreteTy fuel' pctx fnSubst tyMap sp e st useSubst
      return (.slice ce, s')
    | .strSlice _ => return (.strSlice, st)
    | .box e =>
      let (ce, s') <- resolveConcreteTy fuel' pctx fnSubst tyMap sp e st useSubst
      return (.box ce, s')
    | .arena e =>
      let (ce, s') <- resolveConcreteTy fuel' pctx fnSubst tyMap sp e st useSubst
      return (.arena ce, s')
    | .arenaId e =>
      let (ce, s') <- resolveConcreteTy fuel' pctx fnSubst tyMap sp e st useSubst
      return (.arenaId ce, s')
    | .slotMap e =>
      let (ce, s') <- resolveConcreteTy fuel' pctx fnSubst tyMap sp e st useSubst
      return (.slotMap ce, s')
    | .slotId e =>
      let (ce, s') <- resolveConcreteTy fuel' pctx fnSubst tyMap sp e st useSubst
      return (.slotId ce, s')
    | .compactSlotMap e =>
      let (ce, s') <- resolveConcreteTy fuel' pctx fnSubst tyMap sp e st useSubst
      return (.compactSlotMap ce, s')
    | .compactSlotId e =>
      let (ce, s') <- resolveConcreteTy fuel' pctx fnSubst tyMap sp e st useSubst
      return (.compactSlotId ce, s')
    | .secondaryMap k v | .compactSecondaryMap k v =>
      let (ck, s1) <- resolveConcreteTy fuel' pctx fnSubst tyMap sp k st useSubst
      let (cv, s2) <- resolveConcreteTy fuel' pctx fnSubst tyMap sp v s1 useSubst
      return (.secondaryMap ck cv, s2)
    | .gcArena e =>
      let (ce, s') <- resolveConcreteTy fuel' pctx fnSubst tyMap sp e st useSubst
      return (.gcArena ce, s')
    | .gcId e =>
      let (ce, s') <- resolveConcreteTy fuel' pctx fnSubst tyMap sp e st useSubst
      return (.gcId ce, s')
    | .sender e =>
      let (ce, s') <- resolveConcreteTy fuel' pctx fnSubst tyMap sp e st useSubst
      return (.sender ce, s')
    | .receiver e =>
      let (ce, s') <- resolveConcreteTy fuel' pctx fnSubst tyMap sp e st useSubst
      return (.receiver ce, s')
    | .reply e =>
      let (ce, s') <- resolveConcreteTy fuel' pctx fnSubst tyMap sp e st useSubst
      return (.reply ce, s')
    | .awaiter e =>
      let (ce, s') <- resolveConcreteTy fuel' pctx fnSubst tyMap sp e st useSubst
      return (.awaiter ce, s')
    | .reqSender q r =>
      let (cq, s1) <- resolveConcreteTy fuel' pctx fnSubst tyMap sp q st useSubst
      let (cr, s2) <- resolveConcreteTy fuel' pctx fnSubst tyMap sp r s1 useSubst
      return (.reqSender cq cr, s2)
    | .reqReceiver q r =>
      let (cq, s1) <- resolveConcreteTy fuel' pctx fnSubst tyMap sp q st useSubst
      let (cr, s2) <- resolveConcreteTy fuel' pctx fnSubst tyMap sp r s1 useSubst
      return (.reqReceiver cq cr, s2)
    | .borrow _ inner =>
      let (ci, s') <- resolveConcreteTy fuel' pctx fnSubst tyMap sp inner st useSubst
      return (.borrow ci, s')
    | .tVar id =>
      match tyMap.find? (fun (k, _) => k == id) with
      | some (_, ct) => return (ct, st)
      | none =>
        throw { span := sp, message := s!"ambiguous unresolved type variable `?t{id}` during monomorphization (add a type annotation)" }
    | .tuple es =>
      let mut curSt := st
      let mut ces : List Ty := []
      for e in es do
        let (ce, s') <- resolveConcreteTy fuel' pctx fnSubst tyMap sp e curSt useSubst
        ces := ces ++ [ce]
        curSt := s'
      return (.tuple ces, curSt)
    | .fn ps r _ =>
      let mut curSt := st
      let mut cps : List Ty := []
      for p in ps do
        let (cp, s') <- resolveConcreteTy fuel' pctx fnSubst tyMap sp p curSt useSubst
        cps := cps ++ [cp]
        curSt := s'
      let (cr, s') <- resolveConcreteTy fuel' pctx fnSubst tyMap sp r curSt useSubst
      return (.fn cps cr, s')
    | .con name _lts args =>
      let mut curSt := st
      let mut cargs : List Ty := []
      for a in args do
        let (ca, s') <- resolveConcreteTy fuel' pctx fnSubst tyMap sp a curSt useSubst
        cargs := cargs ++ [ca]
        curSt := s'
      let monoName := mangleInst name cargs
      match findAdtInfo pctx name with
      | some adt =>
        if curSt.doneTypes.contains monoName then
          return (.adt monoName, curSt)
        if curSt.activeTypes.contains monoName then
          -- Back-edge in type resolution: mark every type on the active cycle so mutual
          -- single-field ADTs (`data A = A B; data B = B A`) NEVER form an unboxing cycle!
          let cyclePrefix := (curSt.activeTypes.takeWhile (· != monoName)) ++ [monoName]
          let cyc' := cyclePrefix.foldl (fun acc x => if acc.contains x then acc else x :: acc) curSt.cyclicTypes
          return (.adt monoName, { curSt with cyclicTypes := cyc' })
        curSt := { curSt with activeTypes := monoName :: curSt.activeTypes }
        let localMap := adt.typeParams.zip cargs
        let mut mctors : List MonoCtor := []
        for ci in adt.ctors do
          let mut fts : List Ty := []
          for fty in ci.fieldTys do
            let (cf, s') <- resolveConcreteTy fuel' pctx [] localMap sp fty curSt false
            fts := fts ++ [cf]
            curSt := s'
          mctors := mctors ++ [{ name := ci.name, tag := ci.tag, fields := fts }]
        let isCyclic := curSt.cyclicTypes.contains monoName
        let repr : AdtRepr := chooseAdtRepr (adt.isLinear || isCyclic) monoName mctors
        let madt : MonoAdt := { monoName := monoName, ctors := mctors, repr := repr, baseName := name }
        curSt := { curSt with
          adts := curSt.adts ++ [madt]
          doneTypes := monoName :: curSt.doneTypes
          activeTypes := curSt.activeTypes.filter (· != monoName)
        }
        return (.adt monoName, curSt)
      | none =>
        match findRecordInfo pctx name with
        | some rinfo =>
          if curSt.doneTypes.contains monoName || curSt.activeTypes.contains monoName then
            return (.record monoName, curSt)
          curSt := { curSt with activeTypes := monoName :: curSt.activeTypes }
          let localMap := rinfo.typeParams.zip cargs
          let mut mfields : List (String × Ty) := []
          for (fname, fty) in rinfo.fields do
            let (cf, s') <- resolveConcreteTy fuel' pctx [] localMap sp fty curSt false
            mfields := mfields ++ [(fname, cf)]
            curSt := s'
          let mrec : MonoRecord := { monoName := monoName, fields := mfields, baseName := name }
          curSt := { curSt with
            records := curSt.records ++ [mrec]
            doneTypes := monoName :: curSt.doneTypes
            activeTypes := curSt.activeTypes.filter (· != monoName)
          }
          return (.record monoName, curSt)
        | none =>
          throw { span := sp, message := s!"internal monomorphization error: unknown type `{name}`" }

/-- Ensure `Ordering` ADT is registered in `MonoState`. -/
private def ensureOrdering (pctx : ProgramCtx) (sp : Span) (st : MonoState) :
    Except LowerError (Ty × MonoState) :=
  resolveConcreteTy 64 pctx [] [] sp (.con "Ordering" [] []) st false

/-- Wrap an atom in `borrowVal` if it is not already borrowed (so `==`/`compare`/`copy` never move). -/
def ensureBorrowed (a : Atom) (st : MonoState) :
    (Atom × (CoreExpr -> CoreExpr)) × MonoState :=
  match a.ty with
  | .borrow _ => ((a, id), st)
  | t =>
    let (bName, st1) := freshName "_ref" st
    let bTy := Ty.borrow t
    ((.var bName bTy, fun k => .letVal bName bTy (.borrowVal a bTy) k), st1)

/-- Synthesize a Core IR equality expression between `lhs` and `rhs` of concrete type `ty`.
    Non-scalar helpers take `(Ty.borrow ty, Ty.borrow ty)` and are marked `isCompilerGenerated := true`
    so comparing values never moves or double-drops them. -/
def synthesizeEqExpr (fuel : Nat) (pctx : ProgramCtx) (sp : Span)
    (ty : Ty) (lhs rhs : Atom) (st : MonoState) : Except LowerError (CoreExpr × MonoState) := do
  match fuel with
  | 0 => throw { span := sp, message := "structural Eq synthesis depth exceeded" }
  | fuel' + 1 =>
    match ty with
    | .borrow inner => synthesizeEqExpr fuel' pctx sp inner lhs rhs st
    | .int => return (.binary .eqInt lhs rhs .bool, st)
    | .int32 => return (.binary (.fixedEq .i32) lhs rhs .bool, st)
    | .uint32 => return (.binary (.fixedEq .u32) lhs rhs .bool, st)
    | .uint64 => return (.binary (.fixedEq .u64) lhs rhs .bool, st)
    | .byte => return (.binary .eqByte lhs rhs .bool, st)
    | .float => return (.binary .eqFloat lhs rhs .bool, st)
    | .float32 => return (.binary .float32Eq lhs rhs .bool, st)
    | .vec2 => return (.binary (.vecEq 2) lhs rhs .bool, st)
    | .vec3 => return (.binary (.vecEq 3) lhs rhs .bool, st)
    | .vec4 => return (.binary (.vecEq 4) lhs rhs .bool, st)
    | .bool => return (.binary .eqBool lhs rhs .bool, st)
    | .char => return (.binary .eqChar lhs rhs .bool, st)
    | .unit => return (.binary .eqUnit lhs rhs .bool, st)
    | .arenaId _ => return (.binary .eqArenaId lhs rhs .bool, st)
    | .slotId _ => return (.binary .eqSlotId lhs rhs .bool, st)
    | .compactSlotId _ => return (.binary .eqCompactSlotId lhs rhs .bool, st)
    | .gcId _ => return (.binary .eqGcId lhs rhs .bool, st)
    | .box elemTy =>
      let ((bL, wL), st1) := ensureBorrowed lhs st
      let ((bR, wR), st2) := ensureBorrowed rhs st1
      let innerRefTy := Ty.borrow elemTy
      let (va, st3) := freshName "_bxa" st2
      let (vb, st4) := freshName "_bxb" st3
      let (eqInner, st5) <- synthesizeEqExpr fuel' pctx sp elemTy (.var va innerRefTy) (.var vb innerRefTy) st4
      return (wL (wR (.letVal va innerRefTy (.unary .boxGet bL innerRefTy)
        (.letVal vb innerRefTy (.unary .boxGet bR innerRefTy) eqInner))), st5)
    | .string =>
      let ((bL, wL), st1) := ensureBorrowed lhs st
      let ((bR, wR), st2) := ensureBorrowed rhs st1
      return (wL (wR (.binary .eqString bL bR .bool)), st2)
    | .strSlice =>
      return (.binary .eqStrSlice lhs rhs .bool, st)
    | .slice elemTy =>
      let eqFnName := s!"__eq_{mangleTy ty}"
      let loopFnName := s!"__eq_loop_{mangleTy ty}"
      let mut curSt := st
      if !curSt.doneEqs.contains eqFnName then
        curSt := { curSt with doneEqs := eqFnName :: curSt.doneEqs }
        let pA := "a_eq"
        let pB := "b_eq"
        let aAtom := Atom.var pA ty
        let bAtom := Atom.var pB ty
        let elemRefTy := Ty.borrow elemTy
        let pIdx := "idx_eq"
        let pLen := "len_eq"
        let (doneV, s1) := freshName "_done" curSt
        let (ea, s2) := freshName "_ea" s1
        let (eb, s3) := freshName "_eb" s2
        let (ec, s4) := freshName "_ec" s3
        let (nextI, s5) := freshName "_ni" s4
        let (eqElem, s6) <- synthesizeEqExpr fuel' pctx sp elemTy (.var ea elemRefTy) (.var eb elemRefTy) s5
        let loopBody : CoreExpr :=
          .letVal doneV .bool (.binary .ge (.var pIdx .int) (.var pLen .int) .bool)
            (.caseBool (.var doneV .bool)
              (.atom (.boolLit true))
              (.letVal ea elemRefTy (.binary .sliceGet aAtom (.var pIdx .int) elemRefTy)
                (.letVal eb elemRefTy (.binary .sliceGet bAtom (.var pIdx .int) elemRefTy)
                  (.letVal ec .bool eqElem
                    (.caseBool (.var ec .bool)
                      (.letVal nextI .int (.binary .add (.var pIdx .int) (.intLit 1) .int)
                        (.callDirect loopFnName [aAtom, bAtom, .var nextI .int, .var pLen .int] .bool))
                      (.atom (.boolLit false))
                      .bool))))
              .bool)
        let loopFn : CoreFn :=
          { name := loopFnName
          , params := [(pA, ty), (pB, ty), (pIdx, .int), (pLen, .int)]
          , retTy := .bool, body := loopBody, isCompilerGenerated := true }
        let (la, s7) := freshName "_la" s6
        let (lb, s8) := freshName "_lb" s7
        let (sameL, s9) := freshName "_sl" s8
        let mainBody : CoreExpr :=
          .letVal la .int (.unary .sliceLen aAtom .int)
            (.letVal lb .int (.unary .sliceLen bAtom .int)
              (.letVal sameL .bool (.binary .eqInt (.var la .int) (.var lb .int) .bool)
                (.caseBool (.var sameL .bool)
                  (.callDirect loopFnName [aAtom, bAtom, .intLit 0, .var la .int] .bool)
                  (.atom (.boolLit false))
                  .bool)))
        let eqFn : CoreFn :=
          { name := eqFnName, params := [(pA, ty), (pB, ty)]
          , retTy := .bool, body := mainBody, isCompilerGenerated := true }
        curSt := { s9 with functions := s9.functions ++ [loopFn, eqFn] }
      return (.callDirect eqFnName [lhs, rhs] .bool, curSt)
    | .console | .file | .scope
    | .arena _ | .slotMap _ | .compactSlotMap _ | .secondaryMap _ _ | .gcArena _
    | .sender _ | .receiver _ | .reply _ | .awaiter _ | .reqSender _ _ | .reqReceiver _ _
    | .fn _ _ =>
      throw { span := sp, message := s!"type `{ty.render}` does not satisfy `Eq`" }
    | .array elemTy =>
      let eqFnName := s!"__eq_{mangleTy ty}"
      let loopFnName := s!"__eq_loop_{mangleTy ty}"
      let refTy := Ty.borrow ty
      let mut curSt := st
      if !curSt.doneEqs.contains eqFnName then
        curSt := { curSt with doneEqs := eqFnName :: curSt.doneEqs }
        let pA := "a_eq"
        let pB := "b_eq"
        let aAtom := Atom.var pA refTy
        let bAtom := Atom.var pB refTy
        let elemRefTy := Ty.borrow elemTy
        -- Loop helper: `loop(a, b, idx, len)`
        let pIdx := "idx_eq"
        let pLen := "len_eq"
        let (doneV, s1) := freshName "_done" curSt
        let (ea, s2) := freshName "_ea" s1
        let (eb, s3) := freshName "_eb" s2
        let (ec, s4) := freshName "_ec" s3
        let (nextI, s5) := freshName "_ni" s4
        let (eqElem, s6) <- synthesizeEqExpr fuel' pctx sp elemTy (.var ea elemRefTy) (.var eb elemRefTy) s5
        let loopBody : CoreExpr :=
          .letVal doneV .bool (.binary .ge (.var pIdx .int) (.var pLen .int) .bool)
            (.caseBool (.var doneV .bool)
              (.atom (.boolLit true))
              (.letVal ea elemRefTy (.binary .arrayGet aAtom (.var pIdx .int) elemRefTy)
                (.letVal eb elemRefTy (.binary .arrayGet bAtom (.var pIdx .int) elemRefTy)
                  (.letVal ec .bool eqElem
                    (.caseBool (.var ec .bool)
                      (.letVal nextI .int (.binary .add (.var pIdx .int) (.intLit 1) .int)
                        (.callDirect loopFnName [aAtom, bAtom, .var nextI .int, .var pLen .int] .bool))
                      (.atom (.boolLit false))
                      .bool))))
              .bool)
        let loopFn : CoreFn :=
          { name := loopFnName
          , params := [(pA, refTy), (pB, refTy), (pIdx, .int), (pLen, .int)]
          , retTy := .bool, body := loopBody, isCompilerGenerated := true }
        let (la, s7) := freshName "_la" s6
        let (lb, s8) := freshName "_lb" s7
        let (sameL, s9) := freshName "_sl" s8
        let mainBody : CoreExpr :=
          .letVal la .int (.unary .arrayLength aAtom .int)
            (.letVal lb .int (.unary .arrayLength bAtom .int)
              (.letVal sameL .bool (.binary .eqInt (.var la .int) (.var lb .int) .bool)
                (.caseBool (.var sameL .bool)
                  (.callDirect loopFnName [aAtom, bAtom, .intLit 0, .var la .int] .bool)
                  (.atom (.boolLit false))
                  .bool)))
        let eqFn : CoreFn :=
          { name := eqFnName, params := [(pA, refTy), (pB, refTy)]
          , retTy := .bool, body := mainBody, isCompilerGenerated := true }
        curSt := { s9 with functions := s9.functions ++ [loopFn, eqFn] }
      let ((bL, wL), st1) := ensureBorrowed lhs curSt
      let ((bR, wR), st2) := ensureBorrowed rhs st1
      return (wL (wR (.callDirect eqFnName [bL, bR] .bool)), st2)
    | .tuple es =>
      let eqFnName := s!"__eq_{mangleTy ty}"
      let refTy := Ty.borrow ty
      let mut curSt := st
      if !curSt.doneEqs.contains eqFnName then
        curSt := { curSt with doneEqs := eqFnName :: curSt.doneEqs }
        let pA := "a_eq"
        let pB := "b_eq"
        let aAtom := Atom.var pA refTy
        let bAtom := Atom.var pB refTy
        let mut body : CoreExpr := .atom (.boolLit true)
        let mut idx := es.length
        for ety in es.reverse do
          idx := idx - 1
          let projTy := if tyNeedsDrop curSt.adts ety then Ty.borrow ety else ety
          let (va, s1) := freshName "_ea" curSt
          let (vb, s2) := freshName "_eb" s1
          let (vc, s3) := freshName "_ec" s2
          let (eqField, s4) <- synthesizeEqExpr fuel' pctx sp ety (.var va projTy) (.var vb projTy) s3
          body :=
            .letVal va projTy (.tupleProj aAtom idx projTy)
              (.letVal vb projTy (.tupleProj bAtom idx projTy)
                (.letVal vc .bool eqField
                  (.caseBool (.var vc .bool) body (.atom (.boolLit false)) .bool)))
          curSt := s4
        let fn : CoreFn :=
          { name := eqFnName, params := [(pA, refTy), (pB, refTy)]
          , retTy := .bool, body := body, isCompilerGenerated := true }
        curSt := { curSt with functions := curSt.functions ++ [fn] }
      let ((bL, wL), st1) := ensureBorrowed lhs curSt
      let ((bR, wR), st2) := ensureBorrowed rhs st1
      return (wL (wR (.callDirect eqFnName [bL, bR] .bool)), st2)
    | .record monoName =>
      let eqFnName := s!"__eq_{monoName}"
      let refTy := Ty.borrow ty
      let mut curSt := st
      if !curSt.doneEqs.contains eqFnName then
        curSt := { curSt with doneEqs := eqFnName :: curSt.doneEqs }
        let mrec <-
          match findMonoRecord curSt monoName with
          | some r => pure r
          | none => throw { span := sp, message := s!"internal error: missing mono record `{monoName}`" }
        let pA := "a_eq"
        let pB := "b_eq"
        let aAtom := Atom.var pA refTy
        let bAtom := Atom.var pB refTy
        let mut body : CoreExpr := .atom (.boolLit true)
        let mut idx := mrec.fields.length
        for (_, fty) in mrec.fields.reverse do
          idx := idx - 1
          let projTy := if tyNeedsDrop curSt.adts fty then Ty.borrow fty else fty
          let (va, s1) := freshName "_ra" curSt
          let (vb, s2) := freshName "_rb" s1
          let (vc, s3) := freshName "_rc" s2
          let (eqField, s4) <- synthesizeEqExpr fuel' pctx sp fty (.var va projTy) (.var vb projTy) s3
          body :=
            .letVal va projTy (.recordProj aAtom monoName idx projTy)
              (.letVal vb projTy (.recordProj bAtom monoName idx projTy)
                (.letVal vc .bool eqField
                  (.caseBool (.var vc .bool) body (.atom (.boolLit false)) .bool)))
          curSt := s4
        let fn : CoreFn :=
          { name := eqFnName, params := [(pA, refTy), (pB, refTy)]
          , retTy := .bool, body := body, isCompilerGenerated := true }
        curSt := { curSt with functions := curSt.functions ++ [fn] }
      let ((bL, wL), st1) := ensureBorrowed lhs curSt
      let ((bR, wR), st2) := ensureBorrowed rhs st1
      return (wL (wR (.callDirect eqFnName [bL, bR] .bool)), st2)
    | .adt monoName =>
      let eqFnName := s!"__eq_{monoName}"
      let refTy := Ty.borrow ty
      let mut curSt := st
      if !curSt.doneEqs.contains eqFnName then
        curSt := { curSt with doneEqs := eqFnName :: curSt.doneEqs }
        let madt <-
          match findMonoAdt curSt monoName with
          | some a => pure a
          | none => throw { span := sp, message := s!"internal error: missing mono ADT `{monoName}`" }
        let pA := "a_eq"
        let pB := "b_eq"
        let aAtom := Atom.var pA refTy
        let bAtom := Atom.var pB refTy
        let body <-
          match madt.repr with
          | .fieldlessEnum =>
            let (ta, s1) := freshName "_ta" curSt
            let (tb, s2) := freshName "_tb" s1
            curSt := s2
            pure <|
              .letVal ta .int (.ctorTag aAtom monoName)
                (.letVal tb .int (.ctorTag bAtom monoName)
                  (.binary .eqInt (.var ta .int) (.var tb .int) .bool))
          | .unboxedWrapper innerTy =>
            let projTy := if tyNeedsDrop curSt.adts innerTy then Ty.borrow innerTy else innerTy
            let (fa, s1) := freshName "_ua" curSt
            let (fb, s2) := freshName "_ub" s1
            let (eqInner, s3) <- synthesizeEqExpr fuel' pctx sp innerTy (.var fa projTy) (.var fb projTy) s2
            curSt := s3
            pure <|
              .letVal fa projTy (.ctorProj aAtom monoName 0 0 projTy)
                (.letVal fb projTy (.ctorProj bAtom monoName 0 0 projTy) eqInner)
          | .unboxedTagged =>
            let (ta, s1) := freshName "_ta" curSt
            let (tb, s2) := freshName "_tb" s1
            let (sameTag, s3) := freshName "_st" s2
            curSt := s3
            let mut tagBranches : List (Int × CoreExpr) := []
            for ctor in madt.ctors do
              let mut ctorBody : CoreExpr := .atom (.boolLit true)
              let mut idx := ctor.fields.length
              for fty in ctor.fields.reverse do
                idx := idx - 1
                let projTy := if tyNeedsDrop curSt.adts fty then Ty.borrow fty else fty
                let (fa, sA) := freshName "_fa" curSt
                let (fb, sB) := freshName "_fb" sA
                let (fc, sC) := freshName "_fc" sB
                let (eqF, sD) <- synthesizeEqExpr fuel' pctx sp fty (.var fa projTy) (.var fb projTy) sC
                ctorBody :=
                  .letVal fa projTy (.ctorProj aAtom monoName ctor.tag idx projTy)
                    (.letVal fb projTy (.ctorProj bAtom monoName ctor.tag idx projTy)
                      (.letVal fc .bool eqF
                        (.caseBool (.var fc .bool) ctorBody (.atom (.boolLit false)) .bool)))
                curSt := sD
              tagBranches := tagBranches ++ [(Int.ofNat ctor.tag, ctorBody)]
            let switchBody := CoreExpr.caseInt (.var ta .int) tagBranches (.atom (.boolLit false)) .bool
            pure <|
              .letVal ta .int (.ctorTag aAtom monoName)
                (.letVal tb .int (.ctorTag bAtom monoName)
                  (.letVal sameTag .bool (.binary .eqInt (.var ta .int) (.var tb .int) .bool)
                    (.caseBool (.var sameTag .bool) switchBody (.atom (.boolLit false)) .bool)))
        let fn : CoreFn :=
          { name := eqFnName, params := [(pA, refTy), (pB, refTy)]
          , retTy := .bool, body := body, isCompilerGenerated := true }
        curSt := { curSt with functions := curSt.functions ++ [fn] }
      let ((bL, wL), st1) := ensureBorrowed lhs curSt
      let ((bR, wR), st2) := ensureBorrowed rhs st1
      return (wL (wR (.callDirect eqFnName [bL, bR] .bool)), st2)

/-- Synthesize a Core IR `compare` expression returning `Ordering` (`LT=0, EQ=1, GT=2`). -/
def synthesizeCompareExpr (fuel : Nat) (pctx : ProgramCtx) (sp : Span)
    (ty : Ty) (lhs rhs : Atom) (st : MonoState) : Except LowerError (CoreExpr × MonoState) := do
  match fuel with
  | 0 => throw { span := sp, message := "Ord compare synthesis depth exceeded" }
  | fuel' + 1 =>
    let (ordTy, st0) <- ensureOrdering pctx sp st
    match ty with
    | .borrow inner => synthesizeCompareExpr fuel' pctx sp inner lhs rhs st0
    | .int => return (.binary .intCompare lhs rhs ordTy, st0)
    | .int32 => return (.binary (.fixedCompare .i32) lhs rhs ordTy, st0)
    | .uint32 => return (.binary (.fixedCompare .u32) lhs rhs ordTy, st0)
    | .uint64 => return (.binary (.fixedCompare .u64) lhs rhs ordTy, st0)
    | .byte => return (.binary .byteCompare lhs rhs ordTy, st0)
    | .float => return (.binary .floatCompare lhs rhs ordTy, st0)
    | .float32 => return (.binary .float32Compare lhs rhs ordTy, st0)
    | .vec2 | .vec3 | .vec4 =>
      throw { span := sp, message := s!"cannot compare `{ty.render}` values with `Ord`" }
    | .bool => return (.binary .boolCompare lhs rhs ordTy, st0)
    | .char => return (.binary .charCompare lhs rhs ordTy, st0)
    | .unit => return (.binary .unitCompare lhs rhs ordTy, st0)
    | .string =>
      let ((bL, wL), st1) := ensureBorrowed lhs st0
      let ((bR, wR), st2) := ensureBorrowed rhs st1
      return (wL (wR (.binary .stringCompare bL bR ordTy)), st2)
    | .strSlice =>
      return (.binary .strSliceCompare lhs rhs ordTy, st0)
    | .arenaId _ => return (.binary .arenaIdCompare lhs rhs ordTy, st0)
    | .slotId _ => return (.binary .slotIdCompare lhs rhs ordTy, st0)
    | .compactSlotId _ => return (.binary .compactSlotIdCompare lhs rhs ordTy, st0)
    | .gcId _ => return (.binary .gcIdCompare lhs rhs ordTy, st0)
    | .box elemTy =>
      let ((bL, wL), st1) := ensureBorrowed lhs st0
      let ((bR, wR), st2) := ensureBorrowed rhs st1
      let innerRefTy := Ty.borrow elemTy
      let (va, st3) := freshName "_bxa" st2
      let (vb, st4) := freshName "_bxb" st3
      let (cmpInner, st5) <- synthesizeCompareExpr fuel' pctx sp elemTy (.var va innerRefTy) (.var vb innerRefTy) st4
      return (wL (wR (.letVal va innerRefTy (.unary .boxGet bL innerRefTy)
        (.letVal vb innerRefTy (.unary .boxGet bR innerRefTy) cmpInner))), st5)
    | .array elemTy =>
      let cmpFnName := s!"__cmp_{mangleTy ty}"
      let loopFnName := s!"__cmp_loop_{mangleTy ty}"
      let refTy := Ty.borrow ty
      let mut curSt := st0
      if !curSt.doneCmps.contains cmpFnName then
        curSt := { curSt with doneCmps := cmpFnName :: curSt.doneCmps }
        let pA := "a_cmp"
        let pB := "b_cmp"
        let aAtom := Atom.var pA refTy
        let bAtom := Atom.var pB refTy
        let elemRefTy := Ty.borrow elemTy
        let pIdx := "idx_cmp"
        let pMin := "min_cmp"
        let pLa := "la_cmp"
        let pLb := "lb_cmp"
        let (doneV, s1) := freshName "_cdone" curSt
        let (ea, s2) := freshName "_cea" s1
        let (eb, s3) := freshName "_ceb" s2
        let (cr, s4) := freshName "_ccr" s3
        let (ct, s5) := freshName "_cct" s4
        let (nextI, s6) := freshName "_cni" s5
        let (cmpElem, s7) <- synthesizeCompareExpr fuel' pctx sp elemTy (.var ea elemRefTy) (.var eb elemRefTy) s6
        let loopBody : CoreExpr :=
          .letVal doneV .bool (.binary .ge (.var pIdx .int) (.var pMin .int) .bool)
            (.caseBool (.var doneV .bool)
              (.binary .intCompare (.var pLa .int) (.var pLb .int) ordTy)
              (.letVal ea elemRefTy (.binary .arrayGet aAtom (.var pIdx .int) elemRefTy)
                (.letVal eb elemRefTy (.binary .arrayGet bAtom (.var pIdx .int) elemRefTy)
                  (.letVal cr ordTy cmpElem
                    (.letVal ct .int (.ctorTag (.var cr ordTy) "Ordering")
                      (.caseInt (.var ct .int)
                        [(1, .letVal nextI .int (.binary .add (.var pIdx .int) (.intLit 1) .int)
                               (.callDirect loopFnName [aAtom, bAtom, .var nextI .int, .var pMin .int, .var pLa .int, .var pLb .int] ordTy))]
                        (.atom (.var cr ordTy)) ordTy)))))
              ordTy)
        let loopFn : CoreFn :=
          { name := loopFnName
          , params := [(pA, refTy), (pB, refTy), (pIdx, .int), (pMin, .int), (pLa, .int), (pLb, .int)]
          , retTy := ordTy, body := loopBody, isCompilerGenerated := true }
        let (la, s8) := freshName "_cla" s7
        let (lb, s9) := freshName "_clb" s8
        let (ltL, s10) := freshName "_clt" s9
        let (minL, s11) := freshName "_cmin" s10
        let mainBody : CoreExpr :=
          .letVal la .int (.unary .arrayLength aAtom .int)
            (.letVal lb .int (.unary .arrayLength bAtom .int)
              (.letVal ltL .bool (.binary .lt (.var la .int) (.var lb .int) .bool)
                (.letVal minL .int (.caseBool (.var ltL .bool) (.atom (.var la .int)) (.atom (.var lb .int)) .int)
                  (.callDirect loopFnName [aAtom, bAtom, .intLit 0, .var minL .int, .var la .int, .var lb .int] ordTy))))
        let cmpFn : CoreFn :=
          { name := cmpFnName, params := [(pA, refTy), (pB, refTy)]
          , retTy := ordTy, body := mainBody, isCompilerGenerated := true }
        curSt := { s11 with functions := s11.functions ++ [loopFn, cmpFn] }
      let ((bL, wL), st1) := ensureBorrowed lhs curSt
      let ((bR, wR), st2) := ensureBorrowed rhs st1
      return (wL (wR (.callDirect cmpFnName [bL, bR] ordTy)), st2)
    | .slice elemTy =>
      let cmpFnName := s!"__cmp_{mangleTy ty}"
      let loopFnName := s!"__cmp_loop_{mangleTy ty}"
      let mut curSt := st0
      if !curSt.doneCmps.contains cmpFnName then
        curSt := { curSt with doneCmps := cmpFnName :: curSt.doneCmps }
        let pA := "a_cmp"
        let pB := "b_cmp"
        let aAtom := Atom.var pA ty
        let bAtom := Atom.var pB ty
        let elemRefTy := Ty.borrow elemTy
        let pIdx := "idx_cmp"
        let pMin := "min_cmp"
        let pLa := "la_cmp"
        let pLb := "lb_cmp"
        let (doneV, s1) := freshName "_cdone" curSt
        let (ea, s2) := freshName "_cea" s1
        let (eb, s3) := freshName "_ceb" s2
        let (cr, s4) := freshName "_ccr" s3
        let (ct, s5) := freshName "_cct" s4
        let (nextI, s6) := freshName "_cni" s5
        let (cmpElem, s7) <- synthesizeCompareExpr fuel' pctx sp elemTy (.var ea elemRefTy) (.var eb elemRefTy) s6
        let loopBody : CoreExpr :=
          .letVal doneV .bool (.binary .ge (.var pIdx .int) (.var pMin .int) .bool)
            (.caseBool (.var doneV .bool)
              (.binary .intCompare (.var pLa .int) (.var pLb .int) ordTy)
              (.letVal ea elemRefTy (.binary .sliceGet aAtom (.var pIdx .int) elemRefTy)
                (.letVal eb elemRefTy (.binary .sliceGet bAtom (.var pIdx .int) elemRefTy)
                  (.letVal cr ordTy cmpElem
                    (.letVal ct .int (.ctorTag (.var cr ordTy) "Ordering")
                      (.caseInt (.var ct .int)
                        [(1, .letVal nextI .int (.binary .add (.var pIdx .int) (.intLit 1) .int)
                               (.callDirect loopFnName [aAtom, bAtom, .var nextI .int, .var pMin .int, .var pLa .int, .var pLb .int] ordTy))]
                        (.atom (.var cr ordTy)) ordTy)))))
              ordTy)
        let loopFn : CoreFn :=
          { name := loopFnName
          , params := [(pA, ty), (pB, ty), (pIdx, .int), (pMin, .int), (pLa, .int), (pLb, .int)]
          , retTy := ordTy, body := loopBody, isCompilerGenerated := true }
        let (la, s8) := freshName "_cla" s7
        let (lb, s9) := freshName "_clb" s8
        let (ltL, s10) := freshName "_clt" s9
        let (minL, s11) := freshName "_cmin" s10
        let mainBody : CoreExpr :=
          .letVal la .int (.unary .sliceLen aAtom .int)
            (.letVal lb .int (.unary .sliceLen bAtom .int)
              (.letVal ltL .bool (.binary .lt (.var la .int) (.var lb .int) .bool)
                (.letVal minL .int (.caseBool (.var ltL .bool) (.atom (.var la .int)) (.atom (.var lb .int)) .int)
                  (.callDirect loopFnName [aAtom, bAtom, .intLit 0, .var minL .int, .var la .int, .var lb .int] ordTy))))
        let cmpFn : CoreFn :=
          { name := cmpFnName, params := [(pA, ty), (pB, ty)]
          , retTy := ordTy, body := mainBody, isCompilerGenerated := true }
        curSt := { s11 with functions := s11.functions ++ [loopFn, cmpFn] }
      return (.callDirect cmpFnName [lhs, rhs] ordTy, curSt)
    | .console | .file | .scope
    | .arena _ | .slotMap _ | .compactSlotMap _ | .secondaryMap _ _ | .gcArena _
    | .sender _ | .receiver _ | .reply _ | .awaiter _ | .reqSender _ _ | .reqReceiver _ _
    | .fn _ _ =>
      throw { span := sp, message := s!"cannot compare `{ty.render}` values with `Ord`" }
    | .tuple es =>
      let cmpFnName := s!"__cmp_{mangleTy ty}"
      let refTy := Ty.borrow ty
      let mut curSt := st0
      if !curSt.doneCmps.contains cmpFnName then
        curSt := { curSt with doneCmps := cmpFnName :: curSt.doneCmps }
        let pA := "a_cmp"
        let pB := "b_cmp"
        let aAtom := Atom.var pA refTy
        let bAtom := Atom.var pB refTy
        let mut body : CoreExpr := .makeCtor "Ordering" 1 [] ordTy
        let mut idx := es.length
        for ety in es.reverse do
          idx := idx - 1
          let projTy := if tyNeedsDrop curSt.adts ety then Ty.borrow ety else ety
          let (va, s1) := freshName "_ca" curSt
          let (vb, s2) := freshName "_cb" s1
          let (vr, s3) := freshName "_cr" s2
          let (vt, s4) := freshName "_ct" s3
          let (cmpField, s5) <- synthesizeCompareExpr fuel' pctx sp ety (.var va projTy) (.var vb projTy) s4
          body :=
            .letVal va projTy (.tupleProj aAtom idx projTy)
              (.letVal vb projTy (.tupleProj bAtom idx projTy)
                (.letVal vr ordTy cmpField
                  (.letVal vt .int (.ctorTag (.var vr ordTy) "Ordering")
                    (.caseInt (.var vt .int) [(1, body)] (.atom (.var vr ordTy)) ordTy))))
          curSt := s5
        let fn : CoreFn :=
          { name := cmpFnName, params := [(pA, refTy), (pB, refTy)]
          , retTy := ordTy, body := body, isCompilerGenerated := true }
        curSt := { curSt with functions := curSt.functions ++ [fn] }
      let ((bL, wL), st1) := ensureBorrowed lhs curSt
      let ((bR, wR), st2) := ensureBorrowed rhs st1
      return (wL (wR (.callDirect cmpFnName [bL, bR] ordTy)), st2)
    | .record monoName =>
      let cmpFnName := s!"__cmp_{monoName}"
      let refTy := Ty.borrow ty
      let mut curSt := st0
      if !curSt.doneCmps.contains cmpFnName then
        curSt := { curSt with doneCmps := cmpFnName :: curSt.doneCmps }
        let mrec <-
          match findMonoRecord curSt monoName with
          | some r => pure r
          | none => throw { span := sp, message := s!"internal error: missing mono record `{monoName}`" }
        let pA := "a_cmp"
        let pB := "b_cmp"
        let aAtom := Atom.var pA refTy
        let bAtom := Atom.var pB refTy
        let mut body : CoreExpr := .makeCtor "Ordering" 1 [] ordTy
        let mut idx := mrec.fields.length
        for (_, fty) in mrec.fields.reverse do
          idx := idx - 1
          let projTy := if tyNeedsDrop curSt.adts fty then Ty.borrow fty else fty
          let (va, s1) := freshName "_ra" curSt
          let (vb, s2) := freshName "_rb" s1
          let (vr, s3) := freshName "_rr" s2
          let (vt, s4) := freshName "_rt" s3
          let (cmpField, s5) <- synthesizeCompareExpr fuel' pctx sp fty (.var va projTy) (.var vb projTy) s4
          body :=
            .letVal va projTy (.recordProj aAtom monoName idx projTy)
              (.letVal vb projTy (.recordProj bAtom monoName idx projTy)
                (.letVal vr ordTy cmpField
                  (.letVal vt .int (.ctorTag (.var vr ordTy) "Ordering")
                    (.caseInt (.var vt .int) [(1, body)] (.atom (.var vr ordTy)) ordTy))))
          curSt := s5
        let fn : CoreFn :=
          { name := cmpFnName, params := [(pA, refTy), (pB, refTy)]
          , retTy := ordTy, body := body, isCompilerGenerated := true }
        curSt := { curSt with functions := curSt.functions ++ [fn] }
      let ((bL, wL), st1) := ensureBorrowed lhs curSt
      let ((bR, wR), st2) := ensureBorrowed rhs st1
      return (wL (wR (.callDirect cmpFnName [bL, bR] ordTy)), st2)
    | .adt monoName =>
      let cmpFnName := s!"__cmp_{monoName}"
      let refTy := Ty.borrow ty
      let mut curSt := st0
      if !curSt.doneCmps.contains cmpFnName then
        curSt := { curSt with doneCmps := cmpFnName :: curSt.doneCmps }
        let madt <-
          match findMonoAdt curSt monoName with
          | some a => pure a
          | none => throw { span := sp, message := s!"internal error: missing mono ADT `{monoName}`" }
        let pA := "a_cmp"
        let pB := "b_cmp"
        let aAtom := Atom.var pA refTy
        let bAtom := Atom.var pB refTy
        let body <-
          match madt.repr with
          | .fieldlessEnum =>
            let (ta, s1) := freshName "_ta" curSt
            let (tb, s2) := freshName "_tb" s1
            curSt := s2
            pure <|
              .letVal ta .int (.ctorTag aAtom monoName)
                (.letVal tb .int (.ctorTag bAtom monoName)
                  (.binary .intCompare (.var ta .int) (.var tb .int) ordTy))
          | .unboxedWrapper innerTy =>
            let projTy := if tyNeedsDrop curSt.adts innerTy then Ty.borrow innerTy else innerTy
            let (fa, s1) := freshName "_ua" curSt
            let (fb, s2) := freshName "_ub" s1
            let (cmpInner, s3) <- synthesizeCompareExpr fuel' pctx sp innerTy (.var fa projTy) (.var fb projTy) s2
            curSt := s3
            pure <|
              .letVal fa projTy (.ctorProj aAtom monoName 0 0 projTy)
                (.letVal fb projTy (.ctorProj bAtom monoName 0 0 projTy) cmpInner)
          | .unboxedTagged =>
            let (ta, s1) := freshName "_ta" curSt
            let (tb, s2) := freshName "_tb" s1
            let (tagCmp, s3) := freshName "_tcmp" s2
            let (tagCmpTag, s4) := freshName "_tcmpt" s3
            curSt := s4
            let mut branches : List (Int × CoreExpr) := []
            for ctor in madt.ctors do
              let mut cbody : CoreExpr := .makeCtor "Ordering" 1 [] ordTy
              let mut idx := ctor.fields.length
              for fty in ctor.fields.reverse do
                idx := idx - 1
                let projTy := if tyNeedsDrop curSt.adts fty then Ty.borrow fty else fty
                let (fa, sA) := freshName "_fa" curSt
                let (fb, sB) := freshName "_fb" sA
                let (fr, sC) := freshName "_fr" sB
                let (ft, sD) := freshName "_ft" sC
                let (cmpF, sE) <- synthesizeCompareExpr fuel' pctx sp fty (.var fa projTy) (.var fb projTy) sD
                cbody :=
                  .letVal fa projTy (.ctorProj aAtom monoName ctor.tag idx projTy)
                    (.letVal fb projTy (.ctorProj bAtom monoName ctor.tag idx projTy)
                      (.letVal fr ordTy cmpF
                        (.letVal ft .int (.ctorTag (.var fr ordTy) "Ordering")
                          (.caseInt (.var ft .int) [(1, cbody)] (.atom (.var fr ordTy)) ordTy))))
                curSt := sE
              branches := branches ++ [(Int.ofNat ctor.tag, cbody)]
            let sameTagSwitch :=
              CoreExpr.caseInt (.var ta .int) branches (.makeCtor "Ordering" 1 [] ordTy) ordTy
            pure <|
              .letVal ta .int (.ctorTag aAtom monoName)
                (.letVal tb .int (.ctorTag bAtom monoName)
                  (.letVal tagCmp ordTy (.binary .intCompare (.var ta .int) (.var tb .int) ordTy)
                    (.letVal tagCmpTag .int (.ctorTag (.var tagCmp ordTy) "Ordering")
                      (.caseInt (.var tagCmpTag .int) [(1, sameTagSwitch)] (.atom (.var tagCmp ordTy)) ordTy))))
        let fn : CoreFn :=
          { name := cmpFnName, params := [(pA, refTy), (pB, refTy)]
          , retTy := ordTy, body := body, isCompilerGenerated := true }
        curSt := { curSt with functions := curSt.functions ++ [fn] }
      let ((bL, wL), st1) := ensureBorrowed lhs curSt
      let ((bR, wR), st2) := ensureBorrowed rhs st1
      return (wL (wR (.callDirect cmpFnName [bL, bR] ordTy)), st2)

/-- FNV-1a 64-bit offset basis (`0xcbf29ce484222325`) used across `synthesizeHashExpr`. -/
private def fnvOffsetU64 : Nat := 14695981039346656037

/-- Synthesize a deterministic Core IR `Hash.hash` expression returning `UInt64`. -/
def synthesizeHashExpr (fuel : Nat) (pctx : ProgramCtx) (sp : Span)
    (ty : Ty) (arg : Atom) (st : MonoState) : Except LowerError (CoreExpr × MonoState) := do
  match fuel with
  | 0 => throw { span := sp, message := "Hash synthesis depth exceeded" }
  | fuel' + 1 =>
    match ty with
    | .borrow inner => synthesizeHashExpr fuel' pctx sp inner arg st
    | .int | .int32 | .uint32 | .uint64 | .byte | .float | .float32
    | .vec2 | .vec3 | .vec4 | .bool | .char | .unit
    | .arenaId _ | .slotId _ | .compactSlotId _ | .gcId _ =>
      return (.unary .hashScalar arg .uint64, st)
    | .string =>
      let ((bA, wA), st1) := ensureBorrowed arg st
      return (wA (.unary .hashString bA .uint64), st1)
    | .strSlice =>
      return (.unary .hashStrSlice arg .uint64, st)
    | .box elemTy =>
      let ((bA, wA), st1) := ensureBorrowed arg st
      let innerRefTy := Ty.borrow elemTy
      let (va, st2) := freshName "_hbx" st1
      let (hInner, st3) <- synthesizeHashExpr fuel' pctx sp elemTy (.var va innerRefTy) st2
      return (wA (.letVal va innerRefTy (.unary .boxGet bA innerRefTy) hInner), st3)
    | .array elemTy =>
      let hFnName := s!"__hash_{mangleTy ty}"
      let loopFnName := s!"__hash_loop_{mangleTy ty}"
      let refTy := Ty.borrow ty
      let mut curSt := st
      if !curSt.doneHashes.contains hFnName then
        curSt := { curSt with doneHashes := hFnName :: curSt.doneHashes }
        let pA := "a_h"
        let aAtom := Atom.var pA refTy
        let elemRefTy := Ty.borrow elemTy
        let pIdx := "idx_h"
        let pLen := "len_h"
        let pAcc := "acc_h"
        let (doneV, s1) := freshName "_hd" curSt
        let (ea, s2) := freshName "_hea" s1
        let (eh, s3) := freshName "_heh" s2
        let (accN, s4) := freshName "_hac" s3
        let (nextI, s5) := freshName "_hni" s4
        let (hashElem, s6) <- synthesizeHashExpr fuel' pctx sp elemTy (.var ea elemRefTy) s5
        let loopBody : CoreExpr :=
          .letVal doneV .bool (.binary .ge (.var pIdx .int) (.var pLen .int) .bool)
            (.caseBool (.var doneV .bool)
              (.atom (.var pAcc .uint64))
              (.letVal ea elemRefTy (.binary .arrayGet aAtom (.var pIdx .int) elemRefTy)
                (.letVal eh .uint64 hashElem
                  (.letVal accN .uint64 (.binary .hashCombine (.var pAcc .uint64) (.var eh .uint64) .uint64)
                    (.letVal nextI .int (.binary .add (.var pIdx .int) (.intLit 1) .int)
                      (.callDirect loopFnName [aAtom, .var nextI .int, .var pLen .int, .var accN .uint64] .uint64)))))
              .uint64)
        let loopFn : CoreFn :=
          { name := loopFnName
          , params := [(pA, refTy), (pIdx, .int), (pLen, .int), (pAcc, .uint64)]
          , retTy := .uint64, body := loopBody, isCompilerGenerated := true }
        let (la, s7) := freshName "_hla" s6
        let (lu, s8) := freshName "_hlu" s7
        let (seed, s9) := freshName "_hsd" s8
        let mainBody : CoreExpr :=
          .letVal la .int (.unary .arrayLength aAtom .int)
            (.letVal lu .uint64 (.unary .uint64WrapFromInt (.var la .int) .uint64)
              (.letVal seed .uint64 (.binary .hashCombine (.uint64Lit fnvOffsetU64) (.var lu .uint64) .uint64)
                (.callDirect loopFnName [aAtom, .intLit 0, .var la .int, .var seed .uint64] .uint64)))
        let hFn : CoreFn :=
          { name := hFnName, params := [(pA, refTy)], retTy := .uint64, body := mainBody, isCompilerGenerated := true }
        curSt := { s9 with functions := s9.functions ++ [loopFn, hFn] }
      let ((bA, wA), st1) := ensureBorrowed arg curSt
      return (wA (.callDirect hFnName [bA] .uint64), st1)
    | .slice elemTy =>
      let hFnName := s!"__hash_{mangleTy ty}"
      let loopFnName := s!"__hash_loop_{mangleTy ty}"
      let mut curSt := st
      if !curSt.doneHashes.contains hFnName then
        curSt := { curSt with doneHashes := hFnName :: curSt.doneHashes }
        let pA := "a_h"
        let aAtom := Atom.var pA ty
        let elemRefTy := Ty.borrow elemTy
        let pIdx := "idx_h"
        let pLen := "len_h"
        let pAcc := "acc_h"
        let (doneV, s1) := freshName "_hd" curSt
        let (ea, s2) := freshName "_hea" s1
        let (eh, s3) := freshName "_heh" s2
        let (accN, s4) := freshName "_hac" s3
        let (nextI, s5) := freshName "_hni" s4
        let (hashElem, s6) <- synthesizeHashExpr fuel' pctx sp elemTy (.var ea elemRefTy) s5
        let loopBody : CoreExpr :=
          .letVal doneV .bool (.binary .ge (.var pIdx .int) (.var pLen .int) .bool)
            (.caseBool (.var doneV .bool)
              (.atom (.var pAcc .uint64))
              (.letVal ea elemRefTy (.binary .sliceGet aAtom (.var pIdx .int) elemRefTy)
                (.letVal eh .uint64 hashElem
                  (.letVal accN .uint64 (.binary .hashCombine (.var pAcc .uint64) (.var eh .uint64) .uint64)
                    (.letVal nextI .int (.binary .add (.var pIdx .int) (.intLit 1) .int)
                      (.callDirect loopFnName [aAtom, .var nextI .int, .var pLen .int, .var accN .uint64] .uint64)))))
              .uint64)
        let loopFn : CoreFn :=
          { name := loopFnName
          , params := [(pA, ty), (pIdx, .int), (pLen, .int), (pAcc, .uint64)]
          , retTy := .uint64, body := loopBody, isCompilerGenerated := true }
        let (la, s7) := freshName "_hla" s6
        let (lu, s8) := freshName "_hlu" s7
        let (seed, s9) := freshName "_hsd" s8
        let mainBody : CoreExpr :=
          .letVal la .int (.unary .sliceLen aAtom .int)
            (.letVal lu .uint64 (.unary .uint64WrapFromInt (.var la .int) .uint64)
              (.letVal seed .uint64 (.binary .hashCombine (.uint64Lit fnvOffsetU64) (.var lu .uint64) .uint64)
                (.callDirect loopFnName [aAtom, .intLit 0, .var la .int, .var seed .uint64] .uint64)))
        let hFn : CoreFn :=
          { name := hFnName, params := [(pA, ty)], retTy := .uint64, body := mainBody, isCompilerGenerated := true }
        curSt := { s9 with functions := s9.functions ++ [loopFn, hFn] }
      return (.callDirect hFnName [arg] .uint64, curSt)
    | .tuple es =>
      let hFnName := s!"__hash_{mangleTy ty}"
      let refTy := Ty.borrow ty
      let mut curSt := st
      if !curSt.doneHashes.contains hFnName then
        curSt := { curSt with doneHashes := hFnName :: curSt.doneHashes }
        let pA := "a_h"
        let aAtom := Atom.var pA refTy
        let (acc0, s0) := freshName "_hacc" curSt
        curSt := s0
        let mut wrap : CoreExpr -> CoreExpr := fun k => .letVal acc0 .uint64 (.atom (.uint64Lit fnvOffsetU64)) k
        let mut curAcc := acc0
        let mut idx : Nat := 0
        for ety in es do
          let projTy := if tyNeedsDrop curSt.adts ety then Ty.borrow ety else ety
          let (vf, s1) := freshName "_htf" curSt
          let (vh, s2) := freshName "_hth" s1
          let (vn, s3) := freshName "_htn" s2
          let (hField, s4) <- synthesizeHashExpr fuel' pctx sp ety (.var vf projTy) s3
          let prevW := wrap
          let prevAcc := curAcc
          wrap := fun k =>
            prevW (.letVal vf projTy (.tupleProj aAtom idx projTy)
              (.letVal vh .uint64 hField
                (.letVal vn .uint64 (.binary .hashCombine (.var prevAcc .uint64) (.var vh .uint64) .uint64) k)))
          curAcc := vn
          curSt := s4
          idx := idx + 1
        let fn : CoreFn :=
          { name := hFnName, params := [(pA, refTy)], retTy := .uint64
          , body := wrap (.atom (.var curAcc .uint64)), isCompilerGenerated := true }
        curSt := { curSt with functions := curSt.functions ++ [fn] }
      let ((bA, wA), st1) := ensureBorrowed arg curSt
      return (wA (.callDirect hFnName [bA] .uint64), st1)
    | .record monoName =>
      let hFnName := s!"__hash_{monoName}"
      let refTy := Ty.borrow ty
      let mut curSt := st
      if !curSt.doneHashes.contains hFnName then
        curSt := { curSt with doneHashes := hFnName :: curSt.doneHashes }
        let mrec <-
          match findMonoRecord curSt monoName with
          | some r => pure r
          | none => throw { span := sp, message := s!"internal error: missing mono record `{monoName}`" }
        let pA := "a_h"
        let aAtom := Atom.var pA refTy
        let (acc0, s0) := freshName "_hacc" curSt
        curSt := s0
        let mut wrap : CoreExpr -> CoreExpr := fun k => .letVal acc0 .uint64 (.atom (.uint64Lit fnvOffsetU64)) k
        let mut curAcc := acc0
        let mut idx : Nat := 0
        for (_, fty) in mrec.fields do
          let projTy := if tyNeedsDrop curSt.adts fty then Ty.borrow fty else fty
          let (vf, s1) := freshName "_hrf" curSt
          let (vh, s2) := freshName "_hrh" s1
          let (vn, s3) := freshName "_hrn" s2
          let (hField, s4) <- synthesizeHashExpr fuel' pctx sp fty (.var vf projTy) s3
          let prevW := wrap
          let prevAcc := curAcc
          wrap := fun k =>
            prevW (.letVal vf projTy (.recordProj aAtom monoName idx projTy)
              (.letVal vh .uint64 hField
                (.letVal vn .uint64 (.binary .hashCombine (.var prevAcc .uint64) (.var vh .uint64) .uint64) k)))
          curAcc := vn
          curSt := s4
          idx := idx + 1
        let fn : CoreFn :=
          { name := hFnName, params := [(pA, refTy)], retTy := .uint64
          , body := wrap (.atom (.var curAcc .uint64)), isCompilerGenerated := true }
        curSt := { curSt with functions := curSt.functions ++ [fn] }
      let ((bA, wA), st1) := ensureBorrowed arg curSt
      return (wA (.callDirect hFnName [bA] .uint64), st1)
    | .adt monoName =>
      let hFnName := s!"__hash_{monoName}"
      let refTy := Ty.borrow ty
      let mut curSt := st
      if !curSt.doneHashes.contains hFnName then
        curSt := { curSt with doneHashes := hFnName :: curSt.doneHashes }
        let madt <-
          match findMonoAdt curSt monoName with
          | some a => pure a
          | none => throw { span := sp, message := s!"internal error: missing mono ADT `{monoName}`" }
        let pA := "a_h"
        let aAtom := Atom.var pA refTy
        let body <-
          match madt.repr with
          | .fieldlessEnum =>
            let (ta, s1) := freshName "_hta" curSt
            let (tu, s2) := freshName "_htu" s1
            curSt := s2
            pure <|
              .letVal ta .int (.ctorTag aAtom monoName)
                (.letVal tu .uint64 (.unary .uint64WrapFromInt (.var ta .int) .uint64)
                  (.binary .hashCombine (.uint64Lit fnvOffsetU64) (.var tu .uint64) .uint64))
          | .unboxedWrapper innerTy =>
            let projTy := if tyNeedsDrop curSt.adts innerTy then Ty.borrow innerTy else innerTy
            let (fa, s1) := freshName "_hua" curSt
            let (hInner, s2) <- synthesizeHashExpr fuel' pctx sp innerTy (.var fa projTy) s1
            curSt := s2
            pure <| .letVal fa projTy (.ctorProj aAtom monoName 0 0 projTy) hInner
          | .unboxedTagged =>
            let (ta, s1) := freshName "_hta" curSt
            curSt := s1
            let mut branches : List (Int × CoreExpr) := []
            for ctor in madt.ctors do
              let (acc0, sA) := freshName "_hca" curSt
              curSt := sA
              let mut wrap : CoreExpr -> CoreExpr :=
                fun k => .letVal acc0 .uint64 (.binary .hashCombine (.uint64Lit fnvOffsetU64) (.uint64Lit ctor.tag) .uint64) k
              let mut curAcc := acc0
              let mut idx : Nat := 0
              for fty in ctor.fields do
                let projTy := if tyNeedsDrop curSt.adts fty then Ty.borrow fty else fty
                let (vf, sB) := freshName "_hcf" curSt
                let (vh, sC) := freshName "_hch" sB
                let (vn, sD) := freshName "_hcn" sC
                let (hField, sE) <- synthesizeHashExpr fuel' pctx sp fty (.var vf projTy) sD
                let prevW := wrap
                let prevAcc := curAcc
                wrap := fun k =>
                  prevW (.letVal vf projTy (.ctorProj aAtom monoName ctor.tag idx projTy)
                    (.letVal vh .uint64 hField
                      (.letVal vn .uint64 (.binary .hashCombine (.var prevAcc .uint64) (.var vh .uint64) .uint64) k)))
                curAcc := vn
                curSt := sE
                idx := idx + 1
              branches := branches ++ [(Int.ofNat ctor.tag, wrap (.atom (.var curAcc .uint64)))]
            pure <|
              .letVal ta .int (.ctorTag aAtom monoName)
                (.caseInt (.var ta .int) branches (.atom (.uint64Lit fnvOffsetU64)) .uint64)
        let fn : CoreFn :=
          { name := hFnName, params := [(pA, refTy)], retTy := .uint64, body := body, isCompilerGenerated := true }
        curSt := { curSt with functions := curSt.functions ++ [fn] }
      let ((bA, wA), st1) := ensureBorrowed arg curSt
      return (wA (.callDirect hFnName [bA] .uint64), st1)
    | .console | .file | .scope
    | .arena _ | .slotMap _ | .compactSlotMap _ | .secondaryMap _ _ | .gcArena _
    | .sender _ | .receiver _ | .reply _ | .awaiter _ | .reqSender _ _ | .reqReceiver _ _
    | .fn _ _ =>
      throw { span := sp, message := s!"type `{ty.render}` does not satisfy `Hash`" }

/-- Helper: concatenate a non-empty list of owned `String`-producing `CoreExpr`s left-to-right
    using `.stringAppend` with single-use temporaries (100% leak-free under `DropReuse`). -/
private def concatDebugExprs (exprs : List CoreExpr) (st : MonoState) : CoreExpr × MonoState :=
  match exprs with
  | [] => (.stringLit "", st)
  | [e] => (e, st)
  | first :: rest =>
    let (v0, st0) := freshName "_ds" st
    let initW : CoreExpr -> CoreExpr := fun k => CoreExpr.letVal v0 .string first k
    let (finalVar, wrap, stEnd) :=
      rest.foldl
        (fun (acc : String × (CoreExpr -> CoreExpr) × MonoState) (nextE : CoreExpr) =>
          let (accVar, w, s) := acc
          let (vn, s1) := freshName "_ds" s
          let (vc, s2) := freshName "_dc" s1
          let w' : CoreExpr -> CoreExpr := fun k =>
            w (CoreExpr.letVal vn .string nextE
                (CoreExpr.letVal vc .string (.binary .stringAppend (.var accVar .string) (.var vn .string) .string) k))
          (vc, w', s2))
        (v0, initW, st0)
    (wrap (.atom (.var finalVar .string)), stEnd)

/-- Synthesize a Core IR `Debug` string expression (`&T -> String`) for `deriving (Debug)`. -/
def synthesizeDebugExpr (fuel : Nat) (pctx : ProgramCtx) (sp : Span)
    (ty : Ty) (arg : Atom) (st : MonoState) : Except LowerError (CoreExpr × MonoState) := do
  match fuel with
  | 0 => throw { span := sp, message := "Debug synthesis depth exceeded" }
  | fuel' + 1 =>
    match ty with
    | .borrow inner => synthesizeDebugExpr fuel' pctx sp inner arg st
    | .int | .int32 | .uint32 | .uint64 | .byte | .float | .float32
    | .vec2 | .vec3 | .vec4 | .bool | .char | .strSlice | .unit
    | .arenaId _ | .slotId _ | .compactSlotId _ | .gcId _
    | .console | .file | .scope =>
      return (.unary .debugScalar arg .string, st)
    | .string | .arena _ | .slotMap _ | .compactSlotMap _ | .secondaryMap _ _ | .gcArena _
    | .sender _ | .receiver _ | .reply _ | .awaiter _ | .reqSender _ _ | .reqReceiver _ _
    | .fn _ _ =>
      let ((bA, wA), st1) := ensureBorrowed arg st
      return (wA (.unary .debugScalar bA .string), st1)
    | .box elemTy =>
      let ((bA, wA), st1) := ensureBorrowed arg st
      let innerRefTy := Ty.borrow elemTy
      let (va, st2) := freshName "_dbx" st1
      let (dInner, st3) <- synthesizeDebugExpr fuel' pctx sp elemTy (.var va innerRefTy) st2
      let (cat, st4) := concatDebugExprs [.stringLit "Box(", dInner, .stringLit ")"] st3
      return (wA (.letVal va innerRefTy (.unary .boxGet bA innerRefTy) cat), st4)
    | .array elemTy =>
      let dFnName := s!"__debug_{mangleTy ty}"
      let loopFnName := s!"__debug_loop_{mangleTy ty}"
      let refTy := Ty.borrow ty
      let mut curSt := st
      if !curSt.doneDebugs.contains dFnName then
        curSt := { curSt with doneDebugs := dFnName :: curSt.doneDebugs }
        let pA := "a_dbg"
        let aAtom := Atom.var pA refTy
        let elemRefTy := Ty.borrow elemTy
        let pIdx := "idx_dbg"
        let pLen := "len_dbg"
        let pAcc := "acc_dbg"
        let (doneV, s1) := freshName "_dd" curSt
        let (ea, s2) := freshName "_dea" s1
        let (es, s3) := freshName "_des" s2
        let (isFirst, s4) := freshName "_df0" s3
        let (sepS, s5) := freshName "_dsep" s4
        let (accSep, s6) := freshName "_das" s5
        let (accNext, s7) := freshName "_dan" s6
        let (nextI, s8) := freshName "_dni" s7
        let (dElem, s9) <- synthesizeDebugExpr fuel' pctx sp elemTy (.var ea elemRefTy) s8
        let (endBr, s10) := freshName "_deb" s9
        let loopBody : CoreExpr :=
          .letVal doneV .bool (.binary .ge (.var pIdx .int) (.var pLen .int) .bool)
            (.caseBool (.var doneV .bool)
              (.letVal endBr .string (.stringLit "]")
                (.binary .stringAppend (.var pAcc .string) (.var endBr .string) .string))
              (.letVal ea elemRefTy (.binary .arrayGet aAtom (.var pIdx .int) elemRefTy)
                (.letVal es .string dElem
                  (.letVal isFirst .bool (.binary .eqInt (.var pIdx .int) (.intLit 0) .bool)
                    (.letVal accNext .string
                      (.caseBool (.var isFirst .bool)
                        (.binary .stringAppend (.var pAcc .string) (.var es .string) .string)
                        (.letVal sepS .string (.stringLit ", ")
                          (.letVal accSep .string (.binary .stringAppend (.var pAcc .string) (.var sepS .string) .string)
                            (.binary .stringAppend (.var accSep .string) (.var es .string) .string)))
                        .string)
                      (.letVal nextI .int (.binary .add (.var pIdx .int) (.intLit 1) .int)
                        (.callDirect loopFnName [aAtom, .var nextI .int, .var pLen .int, .var accNext .string] .string))))))
              .string)
        let loopFn : CoreFn :=
          { name := loopFnName
          , params := [(pA, refTy), (pIdx, .int), (pLen, .int), (pAcc, .string)]
          , retTy := .string, body := loopBody, isCompilerGenerated := true }
        let (la, s11) := freshName "_dla" s10
        let (openB, s12) := freshName "_dob" s11
        let mainBody : CoreExpr :=
          .letVal la .int (.unary .arrayLength aAtom .int)
            (.letVal openB .string (.stringLit "[")
              (.callDirect loopFnName [aAtom, .intLit 0, .var la .int, .var openB .string] .string))
        let dFn : CoreFn :=
          { name := dFnName, params := [(pA, refTy)], retTy := .string, body := mainBody, isCompilerGenerated := true }
        curSt := { s12 with functions := s12.functions ++ [loopFn, dFn] }
      let ((bA, wA), st1) := ensureBorrowed arg curSt
      return (wA (.callDirect dFnName [bA] .string), st1)
    | .slice elemTy =>
      let dFnName := s!"__debug_{mangleTy ty}"
      let loopFnName := s!"__debug_loop_{mangleTy ty}"
      let mut curSt := st
      if !curSt.doneDebugs.contains dFnName then
        curSt := { curSt with doneDebugs := dFnName :: curSt.doneDebugs }
        let pA := "a_dbg"
        let aAtom := Atom.var pA ty
        let elemRefTy := Ty.borrow elemTy
        let pIdx := "idx_dbg"
        let pLen := "len_dbg"
        let pAcc := "acc_dbg"
        let (doneV, s1) := freshName "_dd" curSt
        let (ea, s2) := freshName "_dea" s1
        let (es, s3) := freshName "_des" s2
        let (isFirst, s4) := freshName "_df0" s3
        let (sepS, s5) := freshName "_dsep" s4
        let (accSep, s6) := freshName "_das" s5
        let (accNext, s7) := freshName "_dan" s6
        let (nextI, s8) := freshName "_dni" s7
        let (dElem, s9) <- synthesizeDebugExpr fuel' pctx sp elemTy (.var ea elemRefTy) s8
        let (endBr, s10) := freshName "_deb" s9
        let loopBody : CoreExpr :=
          .letVal doneV .bool (.binary .ge (.var pIdx .int) (.var pLen .int) .bool)
            (.caseBool (.var doneV .bool)
              (.letVal endBr .string (.stringLit "]")
                (.binary .stringAppend (.var pAcc .string) (.var endBr .string) .string))
              (.letVal ea elemRefTy (.binary .sliceGet aAtom (.var pIdx .int) elemRefTy)
                (.letVal es .string dElem
                  (.letVal isFirst .bool (.binary .eqInt (.var pIdx .int) (.intLit 0) .bool)
                    (.letVal accNext .string
                      (.caseBool (.var isFirst .bool)
                        (.binary .stringAppend (.var pAcc .string) (.var es .string) .string)
                        (.letVal sepS .string (.stringLit ", ")
                          (.letVal accSep .string (.binary .stringAppend (.var pAcc .string) (.var sepS .string) .string)
                            (.binary .stringAppend (.var accSep .string) (.var es .string) .string)))
                        .string)
                      (.letVal nextI .int (.binary .add (.var pIdx .int) (.intLit 1) .int)
                        (.callDirect loopFnName [aAtom, .var nextI .int, .var pLen .int, .var accNext .string] .string))))))
              .string)
        let loopFn : CoreFn :=
          { name := loopFnName
          , params := [(pA, ty), (pIdx, .int), (pLen, .int), (pAcc, .string)]
          , retTy := .string, body := loopBody, isCompilerGenerated := true }
        let (la, s11) := freshName "_dla" s10
        let (openB, s12) := freshName "_dob" s11
        let mainBody : CoreExpr :=
          .letVal la .int (.unary .sliceLen aAtom .int)
            (.letVal openB .string (.stringLit "[")
              (.callDirect loopFnName [aAtom, .intLit 0, .var la .int, .var openB .string] .string))
        let dFn : CoreFn :=
          { name := dFnName, params := [(pA, ty)], retTy := .string, body := mainBody, isCompilerGenerated := true }
        curSt := { s12 with functions := s12.functions ++ [loopFn, dFn] }
      return (.callDirect dFnName [arg] .string, curSt)
    | .tuple es =>
      let dFnName := s!"__debug_{mangleTy ty}"
      let refTy := Ty.borrow ty
      let mut curSt := st
      if !curSt.doneDebugs.contains dFnName then
        curSt := { curSt with doneDebugs := dFnName :: curSt.doneDebugs }
        let pA := "a_dbg"
        let aAtom := Atom.var pA refTy
        let mut parts : List CoreExpr := [.stringLit "("]
        let mut idx : Nat := 0
        for ety in es do
          if idx > 0 then parts := parts ++ [.stringLit ", "]
          let projTy := if tyNeedsDrop curSt.adts ety then Ty.borrow ety else ety
          let (vf, s1) := freshName "_dtf" curSt
          let (df, s2) <- synthesizeDebugExpr fuel' pctx sp ety (.var vf projTy) s1
          parts := parts ++ [.letVal vf projTy (.tupleProj aAtom idx projTy) df]
          curSt := s2
          idx := idx + 1
        parts := parts ++ [.stringLit ")"]
        let (body, sEnd) := concatDebugExprs parts curSt
        let fn : CoreFn :=
          { name := dFnName, params := [(pA, refTy)], retTy := .string, body := body, isCompilerGenerated := true }
        curSt := { sEnd with functions := sEnd.functions ++ [fn] }
      let ((bA, wA), st1) := ensureBorrowed arg curSt
      return (wA (.callDirect dFnName [bA] .string), st1)
    | .record monoName =>
      let dFnName := s!"__debug_{monoName}"
      let refTy := Ty.borrow ty
      let mut curSt := st
      if !curSt.doneDebugs.contains dFnName then
        curSt := { curSt with doneDebugs := dFnName :: curSt.doneDebugs }
        let mrec <-
          match findMonoRecord curSt monoName with
          | some r => pure r
          | none => throw { span := sp, message := s!"internal error: missing mono record `{monoName}`" }
        let dispName :=
          match findRecordInfo pctx mrec.baseName with
          | some ri => ri.displayName
          | none => monoName
        let pA := "a_dbg"
        let aAtom := Atom.var pA refTy
        let mut parts : List CoreExpr := [.stringLit s!"{dispName} \{ "]
        let mut idx : Nat := 0
        for (fname, fty) in mrec.fields do
          if idx > 0 then parts := parts ++ [.stringLit ", "]
          let projTy := if tyNeedsDrop curSt.adts fty then Ty.borrow fty else fty
          let (vf, s1) := freshName "_drf" curSt
          let (df, s2) <- synthesizeDebugExpr fuel' pctx sp fty (.var vf projTy) s1
          parts := parts ++ [.stringLit s!"{fname} = ", .letVal vf projTy (.recordProj aAtom monoName idx projTy) df]
          curSt := s2
          idx := idx + 1
        parts := parts ++ [.stringLit " }"]
        let (body, sEnd) := concatDebugExprs parts curSt
        let fn : CoreFn :=
          { name := dFnName, params := [(pA, refTy)], retTy := .string, body := body, isCompilerGenerated := true }
        curSt := { sEnd with functions := sEnd.functions ++ [fn] }
      let ((bA, wA), st1) := ensureBorrowed arg curSt
      return (wA (.callDirect dFnName [bA] .string), st1)
    | .adt monoName =>
      let dFnName := s!"__debug_{monoName}"
      let refTy := Ty.borrow ty
      let mut curSt := st
      if !curSt.doneDebugs.contains dFnName then
        curSt := { curSt with doneDebugs := dFnName :: curSt.doneDebugs }
        let madt <-
          match findMonoAdt curSt monoName with
          | some a => pure a
          | none => throw { span := sp, message := s!"internal error: missing mono ADT `{monoName}`" }
        let pA := "a_dbg"
        let aAtom := Atom.var pA refTy
        let body <-
          match madt.repr with
          | .unboxedWrapper innerTy =>
            let cname := match madt.ctors.head? with | some c => c.name | none => monoName
            let projTy := if tyNeedsDrop curSt.adts innerTy then Ty.borrow innerTy else innerTy
            let (fa, s1) := freshName "_dua" curSt
            let (di, s2) <- synthesizeDebugExpr fuel' pctx sp innerTy (.var fa projTy) s1
            let (cat, s3) := concatDebugExprs [.stringLit s!"{cname}(", .letVal fa projTy (.ctorProj aAtom monoName 0 0 projTy) di, .stringLit ")"] s2
            curSt := s3
            pure cat
          | .fieldlessEnum | .unboxedTagged =>
            let (ta, s1) := freshName "_dta" curSt
            curSt := s1
            let mut branches : List (Int × CoreExpr) := []
            for ctor in madt.ctors do
              let cBody <-
                if ctor.fields.isEmpty then
                  pure (.stringLit ctor.name)
                else do
                  let mut parts : List CoreExpr := [.stringLit s!"{ctor.name}("]
                  let mut idx : Nat := 0
                  for fty in ctor.fields do
                    if idx > 0 then parts := parts ++ [.stringLit ", "]
                    let projTy := if tyNeedsDrop curSt.adts fty then Ty.borrow fty else fty
                    let (vf, sA) := freshName "_dcf" curSt
                    let (df, sB) <- synthesizeDebugExpr fuel' pctx sp fty (.var vf projTy) sA
                    parts := parts ++ [.letVal vf projTy (.ctorProj aAtom monoName ctor.tag idx projTy) df]
                    curSt := sB
                    idx := idx + 1
                  parts := parts ++ [.stringLit ")"]
                  let (cat, sEnd) := concatDebugExprs parts curSt
                  curSt := sEnd
                  pure cat
              branches := branches ++ [(Int.ofNat ctor.tag, cBody)]
            pure <| .letVal ta .int (.ctorTag aAtom monoName) (.caseInt (.var ta .int) branches (.stringLit "<invalid>") .string)
        let fn : CoreFn :=
          { name := dFnName, params := [(pA, refTy)], retTy := .string, body := body, isCompilerGenerated := true }
        curSt := { curSt with functions := curSt.functions ++ [fn] }
      let ((bA, wA), st1) := ensureBorrowed arg curSt
      return (wA (.callDirect dFnName [bA] .string), st1)

/-- Exhaustively collect free local variables referenced inside a `CoreExpr` (for closure capture). -/
private def freeVarsAtom (bound : List String) (acc : List (String × Ty)) : Atom -> List (String × Ty)
  | .var name ty =>
    if bound.contains name || acc.any (fun (n, _) => n == name) then acc
    else acc ++ [(name, ty)]
  | .intLit _ | .int32Lit _ | .uint32Lit _ | .uint64Lit _ | .byteLit _
  | .floatLit _ | .float32Lit _ | .boolLit _ | .charLit _ | .unitLit => acc

private def freeVarsCore (fuel : Nat) (sp : Span) (bound : List String)
    (acc : List (String × Ty)) (e : CoreExpr) : Except LowerError (List (String × Ty)) :=
  match fuel with
  | 0 => .error { span := sp, message := "closure capture analysis recursion depth exceeded" }
  | fuel' + 1 =>
    match e with
    | .atom a => .ok (freeVarsAtom bound acc a)
    | .stringLit _ => .ok acc
    | .unary _ a _ => .ok (freeVarsAtom bound acc a)
    | .binary _ l r _ => .ok (freeVarsAtom bound (freeVarsAtom bound acc l) r)
    | .callDirect _ args _ | .callForeign _ args _ | .primCall _ args _ => .ok (args.foldl (freeVarsAtom bound) acc)
    | .makeClosure _ caps _ => .ok (caps.foldl (freeVarsAtom bound) acc)
    | .callClosure callee args _ =>
      .ok (args.foldl (freeVarsAtom bound) (freeVarsAtom bound acc callee))
    | .makeTuple elems _ => .ok (elems.foldl (freeVarsAtom bound) acc)
    | .tupleProj t _ _ => .ok (freeVarsAtom bound acc t)
    | .makeRecord _ fs _ => .ok (fs.foldl (freeVarsAtom bound) acc)
    | .recordProj t _ _ _ => .ok (freeVarsAtom bound acc t)
    | .recordSetInPlace t _ _ v _ => .ok (freeVarsAtom bound (freeVarsAtom bound acc t) v)
    | .makeCtor _ _ fs _ => .ok (fs.foldl (freeVarsAtom bound) acc)
    | .ctorTag t _ => .ok (freeVarsAtom bound acc t)
    | .ctorProj t _ _ _ _ => .ok (freeVarsAtom bound acc t)
    | .makeArray elems _ => .ok (elems.foldl (freeVarsAtom bound) acc)
    | .arraySet arr idx val _ => .ok (freeVarsAtom bound (freeVarsAtom bound (freeVarsAtom bound acc arr) idx) val)
    | .arraySwap arr i j _ => .ok (freeVarsAtom bound (freeVarsAtom bound (freeVarsAtom bound acc arr) i) j)
    | .borrowVal t _ | .takeOwned t _ | .cloneVal t _ | .dropVal t _ | .freeShallow t =>
      .ok (freeVarsAtom bound acc t)
    | .letVal name _ rhs body => do
      let acc1 <- freeVarsCore fuel' sp bound acc rhs
      freeVarsCore fuel' sp (name :: bound) acc1 body
    | .caseBool scrut onT onF _ => do
      let acc1 := freeVarsAtom bound acc scrut
      let acc2 <- freeVarsCore fuel' sp bound acc1 onT
      freeVarsCore fuel' sp bound acc2 onF
    | .caseInt scrut brs defB _ => do
      let acc1 := freeVarsAtom bound acc scrut
      let acc2 <- brs.foldlM (fun a (_, be) => freeVarsCore fuel' sp bound a be) acc1
      freeVarsCore fuel' sp bound acc2 defB
    | .trap _ _ => .ok acc

/-- Emit a Core IR expression for a direct call to a built-in qualified operation. -/
def lowerBuiltinCall (pctx : ProgramCtx) (op : BuiltinOp) (args : List Atom) (retTy : Ty)
    (sp : Span) (st : MonoState) : Except LowerError (CoreExpr × MonoState) := do
  let curSt := st
  match op with
  | .assertCond =>
    match args with | [b] => return (.unary .assertCond b .unit, curSt)
                    | _ => throw { span := sp, message := "arity mismatch for `assert`" }
  | .intConst w isMax =>
    match args with | [] => return (.unary (.intConst w isMax) .unitLit retTy, curSt)
                    | _ => throw { span := sp, message := "arity mismatch for integer constant" }
  | .intWrapAdd w =>
    match args with | [a, b] => return (.binary (.intWrapAdd w) a b retTy, curSt)
                    | _ => throw { span := sp, message := "arity mismatch for wrappingAdd" }
  | .intWrapSub w =>
    match args with | [a, b] => return (.binary (.intWrapSub w) a b retTy, curSt)
                    | _ => throw { span := sp, message := "arity mismatch for wrappingSub" }
  | .intWrapMul w =>
    match args with | [a, b] => return (.binary (.intWrapMul w) a b retTy, curSt)
                    | _ => throw { span := sp, message := "arity mismatch for wrappingMul" }
  | .intBitAnd w =>
    match args with | [a, b] => return (.binary (.intBitAnd w) a b retTy, curSt)
                    | _ => throw { span := sp, message := "arity mismatch for bitAnd" }
  | .intBitOr w =>
    match args with | [a, b] => return (.binary (.intBitOr w) a b retTy, curSt)
                    | _ => throw { span := sp, message := "arity mismatch for bitOr" }
  | .intBitXor w =>
    match args with | [a, b] => return (.binary (.intBitXor w) a b retTy, curSt)
                    | _ => throw { span := sp, message := "arity mismatch for bitXor" }
  | .intBitNot w =>
    match args with | [a] => return (.unary (.intBitNot w) a retTy, curSt)
                    | _ => throw { span := sp, message := "arity mismatch for bitNot" }
  | .intShl w =>
    match args with | [a, b] => return (.binary (.intShl w) a b retTy, curSt)
                    | _ => throw { span := sp, message := "arity mismatch for shl" }
  | .intLshr w =>
    match args with | [a, b] => return (.binary (.intLshr w) a b retTy, curSt)
                    | _ => throw { span := sp, message := "arity mismatch for lshr" }
  | .intAshr w =>
    match args with | [a, b] => return (.binary (.intAshr w) a b retTy, curSt)
                    | _ => throw { span := sp, message := "arity mismatch for ashr" }
  | .intRotl w =>
    match args with | [a, b] => return (.binary (.intRotl w) a b retTy, curSt)
                    | _ => throw { span := sp, message := "arity mismatch for rotl" }
  | .intRotr w =>
    match args with | [a, b] => return (.binary (.intRotr w) a b retTy, curSt)
                    | _ => throw { span := sp, message := "arity mismatch for rotr" }
  | .intCountOnes w =>
    match args with | [a] => return (.unary (.intCountOnes w) a .int, curSt)
                    | _ => throw { span := sp, message := "arity mismatch for countOnes" }
  | .intLeadingZeros w =>
    match args with | [a] => return (.unary (.intLeadingZeros w) a .int, curSt)
                    | _ => throw { span := sp, message := "arity mismatch for leadingZeros" }
  | .intTrailingZeros w =>
    match args with | [a] => return (.unary (.intTrailingZeros w) a .int, curSt)
                    | _ => throw { span := sp, message := "arity mismatch for trailingZeros" }
  | .int32FromInt =>
    match args with | [a] => return (.unary .int32FromInt a retTy, curSt)
                    | _ => throw { span := sp, message := "arity mismatch for Int32.fromInt" }
  | .int32ToInt =>
    match args with | [a] => return (.unary .int32ToInt a .int, curSt)
                    | _ => throw { span := sp, message := "arity mismatch for Int32.toInt" }
  | .int32WrapFromInt =>
    match args with | [a] => return (.unary .int32WrapFromInt a .int32, curSt)
                    | _ => throw { span := sp, message := "arity mismatch for Int32.wrappingFromInt" }
  | .int32FromUInt32 =>
    match args with | [a] => return (.unary .int32FromUInt32 a .int32, curSt)
                    | _ => throw { span := sp, message := "arity mismatch for Int32.fromUInt32" }
  | .int32Quot =>
    match args with | [a, b] => return (.binary .int32Quot a b .int32, curSt)
                    | _ => throw { span := sp, message := "arity mismatch for Int32.quot" }
  | .int32Rem =>
    match args with | [a, b] => return (.binary .int32Rem a b .int32, curSt)
                    | _ => throw { span := sp, message := "arity mismatch for Int32.rem" }
  | .int32Compare =>
    let (ordTy, s') <- ensureOrdering pctx sp curSt
    match args with | [a, b] => return (.binary (.fixedCompare .i32) a b ordTy, s')
                    | _ => throw { span := sp, message := "arity mismatch for Int32.compare" }
  | .uint32FromInt =>
    match args with | [a] => return (.unary .uint32FromInt a retTy, curSt)
                    | _ => throw { span := sp, message := "arity mismatch for UInt32.fromInt" }
  | .uint32ToInt =>
    match args with | [a] => return (.unary .uint32ToInt a .int, curSt)
                    | _ => throw { span := sp, message := "arity mismatch for UInt32.toInt" }
  | .uint32WrapFromInt =>
    match args with | [a] => return (.unary .uint32WrapFromInt a .uint32, curSt)
                    | _ => throw { span := sp, message := "arity mismatch for UInt32.wrappingFromInt" }
  | .uint32FromInt32 =>
    match args with | [a] => return (.unary .uint32FromInt32 a .uint32, curSt)
                    | _ => throw { span := sp, message := "arity mismatch for UInt32.fromInt32" }
  | .uint32Compare =>
    let (ordTy, s') <- ensureOrdering pctx sp curSt
    match args with | [a, b] => return (.binary (.fixedCompare .u32) a b ordTy, s')
                    | _ => throw { span := sp, message := "arity mismatch for UInt32.compare" }
  | .uint64FromInt =>
    match args with | [a] => return (.unary .uint64FromInt a retTy, curSt)
                    | _ => throw { span := sp, message := "arity mismatch for UInt64.fromInt" }
  | .uint64ToInt =>
    match args with | [a] => return (.unary .uint64ToInt a retTy, curSt)
                    | _ => throw { span := sp, message := "arity mismatch for UInt64.toInt" }
  | .uint64WrapFromInt =>
    match args with | [a] => return (.unary .uint64WrapFromInt a .uint64, curSt)
                    | _ => throw { span := sp, message := "arity mismatch for UInt64.wrappingFromInt" }
  | .uint64WrapToInt =>
    match args with | [a] => return (.unary .uint64WrapToInt a .int, curSt)
                    | _ => throw { span := sp, message := "arity mismatch for UInt64.wrappingToInt" }
  | .uint64Compare =>
    let (ordTy, s') <- ensureOrdering pctx sp curSt
    match args with | [a, b] => return (.binary (.fixedCompare .u64) a b ordTy, s')
                    | _ => throw { span := sp, message := "arity mismatch for UInt64.compare" }
  | .floatToFloat32 | .float32FromFloat =>
    match args with | [a] => return (.unary .floatToFloat32 a .float32, curSt)
                    | _ => throw { span := sp, message := "arity mismatch for Float/Float32 conversion" }
  | .floatToInt =>
    match args with | [a] => return (.unary .floatToInt a retTy, curSt)
                    | _ => throw { span := sp, message := "arity mismatch for Float.toInt" }
  | .floatToBits =>
    match args with | [a] => return (.unary .floatToBits a .uint64, curSt)
                    | _ => throw { span := sp, message := "arity mismatch for Float.toBits" }
  | .floatFromBits =>
    let (mbTy, s') <- resolveConcreteTy 64 pctx [] [] sp (.con "Maybe" [] [.float]) curSt false
    match args with | [a] => return (.unary .floatFromBits a mbTy, s')
                    | _ => throw { span := sp, message := "arity mismatch for Float.fromBits" }
  | .float32Add =>
    match args with | [a, b] => return (.binary .float32Add a b .float32, curSt)
                    | _ => throw { span := sp, message := "arity mismatch for Float32.add" }
  | .float32Sub =>
    match args with | [a, b] => return (.binary .float32Sub a b .float32, curSt)
                    | _ => throw { span := sp, message := "arity mismatch for Float32.sub" }
  | .float32Mul =>
    match args with | [a, b] => return (.binary .float32Mul a b .float32, curSt)
                    | _ => throw { span := sp, message := "arity mismatch for Float32.mul" }
  | .float32Div =>
    match args with | [a, b] => return (.binary .float32Div a b .float32, curSt)
                    | _ => throw { span := sp, message := "arity mismatch for Float32.div" }
  | .float32Neg =>
    match args with | [a] => return (.unary .float32Neg a .float32, curSt)
                    | _ => throw { span := sp, message := "arity mismatch for Float32.neg" }
  | .float32Abs =>
    match args with | [a] => return (.unary .float32Abs a .float32, curSt)
                    | _ => throw { span := sp, message := "arity mismatch for Float32.abs" }
  | .float32Sqrt =>
    match args with | [a] => return (.unary .float32Sqrt a .float32, curSt)
                    | _ => throw { span := sp, message := "arity mismatch for Float32.sqrt" }
  | .float32Lt =>
    match args with | [a, b] => return (.binary .float32Lt a b .bool, curSt)
                    | _ => throw { span := sp, message := "arity mismatch for Float32.lt" }
  | .float32Le =>
    match args with | [a, b] => return (.binary .float32Le a b .bool, curSt)
                    | _ => throw { span := sp, message := "arity mismatch for Float32.le" }
  | .float32Gt =>
    match args with | [a, b] => return (.binary .float32Gt a b .bool, curSt)
                    | _ => throw { span := sp, message := "arity mismatch for Float32.gt" }
  | .float32Ge =>
    match args with | [a, b] => return (.binary .float32Ge a b .bool, curSt)
                    | _ => throw { span := sp, message := "arity mismatch for Float32.ge" }
  | .float32Compare =>
    let (ordTy, s') <- ensureOrdering pctx sp curSt
    match args with | [a, b] => return (.binary .float32Compare a b ordTy, s')
                    | _ => throw { span := sp, message := "arity mismatch for Float32.compare" }
  | .float32FromInt =>
    match args with | [a] => return (.unary .float32FromInt a .float32, curSt)
                    | _ => throw { span := sp, message := "arity mismatch for Float32.fromInt" }
  | .float32ToFloat =>
    match args with | [a] => return (.unary .float32ToFloat a .float, curSt)
                    | _ => throw { span := sp, message := "arity mismatch for Float32.toFloat" }
  | .float32ToInt =>
    match args with | [a] => return (.unary .float32ToInt a retTy, curSt)
                    | _ => throw { span := sp, message := "arity mismatch for Float32.toInt" }
  | .float32ToBits =>
    match args with | [a] => return (.unary .float32ToBits a .uint32, curSt)
                    | _ => throw { span := sp, message := "arity mismatch for Float32.toBits" }
  | .float32FromBits =>
    let (mbTy, s') <- resolveConcreteTy 64 pctx [] [] sp (.con "Maybe" [] [.float32]) curSt false
    match args with | [a] => return (.unary .float32FromBits a mbTy, s')
                    | _ => throw { span := sp, message := "arity mismatch for Float32.fromBits" }
  | .floatMathUn isF32 mop =>
    match args with | [a] => return (.unary (.floatMathUn isF32 mop) a retTy, curSt)
                    | _ => throw { span := sp, message := "arity mismatch for float math unary op" }
  | .floatMathBin isF32 mop =>
    match args with | [a, b] => return (.binary (.floatMathBin isF32 mop) a b retTy, curSt)
                    | _ => throw { span := sp, message := "arity mismatch for float math binary op" }
  | .vecNew dim =>
    if args.length != dim then
      throw { span := sp, message := s!"arity mismatch for Vec{dim}.new" }
    else
      return (.primCall (.vecNew dim) args retTy, curSt)
  | .vecScale dim =>
    match args with | [v, s] => return (.binary (.vecScale dim) v s retTy, curSt)
                    | _ => throw { span := sp, message := s!"arity mismatch for Vec{dim}.scale" }
  | .vecDot dim =>
    match args with | [a, b] => return (.binary (.vecDot dim) a b .float32, curSt)
                    | _ => throw { span := sp, message := s!"arity mismatch for Vec{dim}.dot" }
  | .vecLength dim =>
    match args with | [v] => return (.unary (.vecLength dim) v .float32, curSt)
                    | _ => throw { span := sp, message := s!"arity mismatch for Vec{dim}.length" }
  | .vec3Cross =>
    match args with | [a, b] => return (.binary .vec3Cross a b .vec3, curSt)
                    | _ => throw { span := sp, message := "arity mismatch for Vec3.cross" }
  | .floatAdd =>
    match args with | [a, b] => return (.binary .floatAdd a b .float, curSt)
                    | _ => throw { span := sp, message := "arity mismatch for Float.add" }
  | .floatSub =>
    match args with | [a, b] => return (.binary .floatSub a b .float, curSt)
                    | _ => throw { span := sp, message := "arity mismatch for Float.sub" }
  | .floatMul =>
    match args with | [a, b] => return (.binary .floatMul a b .float, curSt)
                    | _ => throw { span := sp, message := "arity mismatch for Float.mul" }
  | .floatDiv =>
    match args with | [a, b] => return (.binary .floatDiv a b .float, curSt)
                    | _ => throw { span := sp, message := "arity mismatch for Float.div" }
  | .floatNeg =>
    match args with | [a] => return (.unary .floatNeg a .float, curSt)
                    | _ => throw { span := sp, message := "arity mismatch for Float.neg" }
  | .floatAbs =>
    match args with | [a] => return (.unary .floatAbs a .float, curSt)
                    | _ => throw { span := sp, message := "arity mismatch for Float.abs" }
  | .floatSqrt =>
    match args with | [a] => return (.unary .floatSqrt a .float, curSt)
                    | _ => throw { span := sp, message := "arity mismatch for Float.sqrt" }
  | .floatLt =>
    match args with | [a, b] => return (.binary .floatLt a b .bool, curSt)
                    | _ => throw { span := sp, message := "arity mismatch for Float.lt" }
  | .floatLe =>
    match args with | [a, b] => return (.binary .floatLe a b .bool, curSt)
                    | _ => throw { span := sp, message := "arity mismatch for Float.le" }
  | .floatGt =>
    match args with | [a, b] => return (.binary .floatGt a b .bool, curSt)
                    | _ => throw { span := sp, message := "arity mismatch for Float.gt" }
  | .floatGe =>
    match args with | [a, b] => return (.binary .floatGe a b .bool, curSt)
                    | _ => throw { span := sp, message := "arity mismatch for Float.ge" }
  | .floatCompare =>
    let (ordTy, s') <- ensureOrdering pctx sp curSt
    match args with | [a, b] => return (.binary .floatCompare a b ordTy, s')
                    | _ => throw { span := sp, message := "arity mismatch for Float.compare" }
  | .floatFromInt =>
    match args with | [a] => return (.unary .floatFromInt a .float, curSt)
                    | _ => throw { span := sp, message := "arity mismatch for Float.fromInt" }
  | .byteFromInt =>
    let (mbTy, s') <- resolveConcreteTy 64 pctx [] [] sp (.con "Maybe" [] [.byte]) curSt false
    match args with | [a] => return (.unary .byteFromInt a mbTy, s')
                    | _ => throw { span := sp, message := "arity mismatch for Byte.fromInt" }
  | .byteToInt =>
    match args with | [a] => return (.unary .byteToInt a .int, curSt)
                    | _ => throw { span := sp, message := "arity mismatch for Byte.toInt" }
  | .byteWrapFromInt =>
    match args with | [a] => return (.unary .byteWrapFromInt a .byte, curSt)
                    | _ => throw { span := sp, message := "arity mismatch for Byte.wrappingFromInt" }
  | .byteAdd =>
    match args with | [a, b] => return (.binary .byteAdd a b .byte, curSt)
                    | _ => throw { span := sp, message := "arity mismatch for Byte.add" }
  | .byteSub =>
    match args with | [a, b] => return (.binary .byteSub a b .byte, curSt)
                    | _ => throw { span := sp, message := "arity mismatch for Byte.sub" }
  | .byteCompare =>
    let (ordTy, s') <- ensureOrdering pctx sp curSt
    match args with | [a, b] => return (.binary .byteCompare a b ordTy, s')
                    | _ => throw { span := sp, message := "arity mismatch for Byte.compare" }
  | .charFromInt =>
    let (mcTy, s') <- resolveConcreteTy 64 pctx [] [] sp (.con "Maybe" [] [.char]) curSt false
    match args with | [a] => return (.unary .charFromInt a mcTy, s')
                    | _ => throw { span := sp, message := "arity mismatch for Char.fromInt" }
  | .charToInt =>
    match args with | [a] => return (.unary .charToInt a .int, curSt)
                    | _ => throw { span := sp, message := "arity mismatch for Char.toInt" }
  | .charCompare =>
    let (ordTy, s') <- ensureOrdering pctx sp curSt
    match args with | [a, b] => return (.binary .charCompare a b ordTy, s')
                    | _ => throw { span := sp, message := "arity mismatch for Char.compare" }
  | .intQuot =>
    match args with | [a, b] => return (.binary .intQuot a b .int, curSt)
                    | _ => throw { span := sp, message := "arity mismatch for Int.quot" }
  | .intRem =>
    match args with | [a, b] => return (.binary .intRem a b .int, curSt)
                    | _ => throw { span := sp, message := "arity mismatch for Int.rem" }
  | .intCompare =>
    let (ordTy, s') <- ensureOrdering pctx sp curSt
    match args with | [a, b] => return (.binary .intCompare a b ordTy, s')
                    | _ => throw { span := sp, message := "arity mismatch for Int.compare" }
  | .boolCompare =>
    let (ordTy, s') <- ensureOrdering pctx sp curSt
    match args with | [a, b] => return (.binary .boolCompare a b ordTy, s')
                    | _ => throw { span := sp, message := "arity mismatch for Bool.compare" }
  | .boolDebug | .stringFromBool =>
    match args with | [a] => return (.unary .debugScalar a .string, curSt)
                    | _ => throw { span := sp, message := "arity mismatch for Bool.debug / String.fromBool" }
  | .unitCompare =>
    let (ordTy, s') <- ensureOrdering pctx sp curSt
    match args with | [a, b] => return (.binary .unitCompare a b ordTy, s')
                    | _ => throw { span := sp, message := "arity mismatch for Unit.compare" }
  -- String
  | .stringLength =>
    match args with | [a] => return (.unary .stringLength a .int, curSt)
                    | _ => throw { span := sp, message := "arity mismatch for String.length" }
  | .stringAppend =>
    match args with | [a, b] => return (.binary .stringAppend a b .string, curSt)
                    | _ => throw { span := sp, message := "arity mismatch for String.append" }
  | .stringFromInt =>
    match args with | [a] => return (.unary .stringFromInt a .string, curSt)
                    | _ => throw { span := sp, message := "arity mismatch for String.fromInt" }
  | .stringFromFloat =>
    match args with | [a] => return (.unary .stringFromFloat a .string, curSt)
                    | _ => throw { span := sp, message := "arity mismatch for String.fromFloat" }
  | .floatParse =>
    let (mbTy, s') <- resolveConcreteTy 64 pctx [] [] sp (.con "Maybe" [] [.float]) curSt false
    match args with | [a] => return (.unary .floatParse a mbTy, s')
                    | _ => throw { span := sp, message := "arity mismatch for Float.parse" }
  | .stringCompare =>
    let (ordTy, s') <- ensureOrdering pctx sp curSt
    match args with | [a, b] => return (.binary .stringCompare a b ordTy, s')
                    | _ => throw { span := sp, message := "arity mismatch for String.compare" }
  | .stringByteAt =>
    match args with | [a, b] => return (.binary .stringByteAt a b .byte, curSt)
                    | _ => throw { span := sp, message := "arity mismatch for String.byteAt" }
  | .stringFromUtf8 =>
    let (resTy, s') <- resolveConcreteTy 64 pctx [] [] sp (.con "Result" [] [.int, .string]) curSt false
    match args with | [a] => return (.unary .stringFromUtf8 a resTy, s')
                    | _ => throw { span := sp, message := "arity mismatch for String.fromUtf8" }
  | .stringFromUtf8Lossy =>
    match args with | [a] => return (.unary .stringFromUtf8Lossy a .string, curSt)
                    | _ => throw { span := sp, message := "arity mismatch for String.fromUtf8Lossy" }
  | .stringAsSlice =>
    match args with | [s] => return (.unary .stringAsSlice s .strSlice, curSt)
                    | _ => throw { span := sp, message := "arity mismatch for String.asSlice" }
  | .stringSlice =>
    match args with | [s, a, b] => return (.primCall .stringSlice [s, a, b] .strSlice, curSt)
                    | _ => throw { span := sp, message := "arity mismatch for String.slice" }
  | .stringTrySlice =>
    match args with | [s, a, b] => return (.primCall .stringTrySlice [s, a, b] retTy, curSt)
                    | _ => throw { span := sp, message := "arity mismatch for String.trySlice" }
  | .stringAsBytes =>
    match args with | [s] => return (.unary .stringAsBytes s (.slice .byte), curSt)
                    | _ => throw { span := sp, message := "arity mismatch for String.asBytes" }
  | .stringToBytes =>
    match args with | [s] => return (.unary .stringToBytes s (.array .byte), curSt)
                    | _ => throw { span := sp, message := "arity mismatch for String.toBytes" }
  | .strSliceLen =>
    match args with | [s] => return (.unary .strSliceLen s .int, curSt)
                    | _ => throw { span := sp, message := "arity mismatch for StrSlice.len" }
  | .strSliceByteAt =>
    match args with | [s, i] => return (.binary .strSliceByteAt s i .byte, curSt)
                    | _ => throw { span := sp, message := "arity mismatch for StrSlice.byteAt" }
  | .strSliceSub =>
    match args with | [s, a, b] => return (.primCall .strSliceSub [s, a, b] .strSlice, curSt)
                    | _ => throw { span := sp, message := "arity mismatch for StrSlice.sub" }
  | .strSliceTrySub =>
    match args with | [s, a, b] => return (.primCall .strSliceTrySub [s, a, b] retTy, curSt)
                    | _ => throw { span := sp, message := "arity mismatch for StrSlice.trySub" }
  | .strSliceToString =>
    match args with | [s] => return (.unary .strSliceToString s .string, curSt)
                    | _ => throw { span := sp, message := "arity mismatch for StrSlice.toString" }
  | .strSliceTrim =>
    match args with | [s] => return (.unary .strSliceTrim s .strSlice, curSt)
                    | _ => throw { span := sp, message := "arity mismatch for StrSlice.trim" }
  | .strSliceSplit =>
    match args with | [s, d] => return (.binary .strSliceSplit s d (.array .strSlice), curSt)
                    | _ => throw { span := sp, message := "arity mismatch for StrSlice.split" }
  | .strSliceCompare =>
    let (ordTy, s') <- ensureOrdering pctx sp curSt
    match args with | [a, b] => return (.binary .strSliceCompare a b ordTy, s')
                    | _ => throw { span := sp, message := "arity mismatch for StrSlice.compare" }
  | .strSliceAsBytes =>
    match args with | [s] => return (.unary .strSliceAsBytes s (.slice .byte), curSt)
                    | _ => throw { span := sp, message := "arity mismatch for StrSlice.asBytes" }
  | .strSliceToBytes =>
    match args with | [s] => return (.unary .strSliceToBytes s (.array .byte), curSt)
                    | _ => throw { span := sp, message := "arity mismatch for StrSlice.toBytes" }
  -- Array
  | .arrayLength =>
    match args with | [a] => return (.unary .arrayLength a .int, curSt)
                    | _ => throw { span := sp, message := "arity mismatch for Array.length" }
  | .arrayGet =>
    match args with | [a, idx] => return (.binary .arrayGet a idx retTy, curSt)
                    | _ => throw { span := sp, message := "arity mismatch for Array.get" }
  | .arraySet =>
    let elemTy := match retTy with | .array e => e | _ => .int
    match args with | [arr, idx, val] => return (.arraySet arr idx val elemTy, curSt)
                    | _ => throw { span := sp, message := "arity mismatch for Array.set" }
  | .arrayPush =>
    match args with | [arr, val] => return (.binary .arrayPush arr val retTy, curSt)
                    | _ => throw { span := sp, message := "arity mismatch for Array.push" }
  | .arraySwap =>
    let elemTy := match retTy with | .array e => e | _ => .int
    match args with | [arr, i, j] => return (.arraySwap arr i j elemTy, curSt)
                    | _ => throw { span := sp, message := "arity mismatch for Array.swap" }
  | .arrayAppend =>
    match args with | [a, b] => return (.binary .arrayAppend a b retTy, curSt)
                    | _ => throw { span := sp, message := "arity mismatch for Array.append" }
  | .arrayExtend =>
    let elemTy := match retTy with | .array e => e | _ => .int
    match args with
    | [a, b] =>
      let slTmp := s!"_extsl_{curSt.nextTemp}"
      let s' := { curSt with nextTemp := curSt.nextTemp + 1 }
      return (.letVal slTmp (.slice elemTy) (.unary .arrayAsSlice b (.slice elemTy))
                (.binary .arrayAppendSlice a (.var slTmp (.slice elemTy)) retTy), s')
    | _ => throw { span := sp, message := "arity mismatch for Array.extend" }
  | .arrayAppendSlice =>
    match args with | [a, b] => return (.binary .arrayAppendSlice a b retTy, curSt)
                    | _ => throw { span := sp, message := "arity mismatch for Array.appendSlice" }
  | .arrayReplicate =>
    match args with | [n, v] => return (.binary .arrayReplicate n v retTy, curSt)
                    | _ => throw { span := sp, message := "arity mismatch for Array.replicate" }
  | .arrayAsSlice =>
    match args with | [a] => return (.unary .arrayAsSlice a retTy, curSt)
                    | _ => throw { span := sp, message := "arity mismatch for Array.asSlice" }
  | .arrayPop =>
    match args with | [a] => return (.primCall .arrayPop [a] retTy, curSt)
                    | _ => throw { span := sp, message := "arity mismatch for Array.pop" }
  | .arrayReplace =>
    match args with | [a, i, v] => return (.primCall .arrayReplace [a, i, v] retTy, curSt)
                    | _ => throw { span := sp, message := "arity mismatch for Array.replace" }
  | .arraySlice =>
    match args with | [a, s, e] => return (.primCall .arraySlice [a, s, e] retTy, curSt)
                    | _ => throw { span := sp, message := "arity mismatch for Array.slice" }
  | .arrayTrySlice =>
    match args with | [a, s, e] => return (.primCall .arrayTrySlice [a, s, e] retTy, curSt)
                    | _ => throw { span := sp, message := "arity mismatch for Array.trySlice" }
  -- Stage 6: Zero-copy `Slice 'a a`
  | .sliceLen =>
    match args with | [s] => return (.unary .sliceLen s .int, curSt)
                    | _ => throw { span := sp, message := "arity mismatch for Slice.len" }
  | .sliceGet =>
    match args with | [s, i] => return (.binary .sliceGet s i retTy, curSt)
                    | _ => throw { span := sp, message := "arity mismatch for Slice.get" }
  | .sliceTryGet =>
    match args with | [s, i] => return (.primCall .sliceTryGet [s, i] retTy, curSt)
                    | _ => throw { span := sp, message := "arity mismatch for Slice.tryGet" }
  | .sliceSub =>
    match args with | [s, a, b] => return (.primCall .sliceSub [s, a, b] retTy, curSt)
                    | _ => throw { span := sp, message := "arity mismatch for Slice.sub" }
  | .sliceTrySub =>
    match args with | [s, a, b] => return (.primCall .sliceTrySub [s, a, b] retTy, curSt)
                    | _ => throw { span := sp, message := "arity mismatch for Slice.trySub" }
  | .sliceToArray =>
    match args with | [s] => return (.unary .sliceToArray s retTy, curSt)
                    | _ => throw { span := sp, message := "arity mismatch for Slice.toArray" }
  -- Stage 5: Explicit heap indirection `Box a`
  | .boxNew =>
    match args with | [x] => return (.unary .boxNew x retTy, curSt)
                    | _ => throw { span := sp, message := "arity mismatch for Box.new" }
  | .boxUnbox =>
    match args with | [b] => return (.unary .boxUnbox b retTy, curSt)
                    | _ => throw { span := sp, message := "arity mismatch for Box.unbox" }
  | .boxGet =>
    match args with | [b] => return (.unary .boxGet b retTy, curSt)
                    | _ => throw { span := sp, message := "arity mismatch for Box.get" }
  -- Stage 2: Arena (runtime-tagged `ArenaId`), SlotMap (`SlotId`), & GcArena (`GcId`)
  | .arenaNew =>
    let siteUid := Int.ofNat (curSt.nextTemp + 1)
    let st' := { curSt with nextTemp := curSt.nextTemp + 1 }
    match args with | [_] => return (.unary .arenaNew (.intLit siteUid) retTy, st')
                    | _ => throw { span := sp, message := "arity mismatch for Arena.new" }
  | .arenaAlloc =>
    match args with | [a, v] => return (.binary .arenaAlloc a v retTy, curSt)
                    | _ => throw { span := sp, message := "arity mismatch for Arena.alloc" }
  | .arenaGet =>
    match args with | [a, id] => return (.binary .arenaGet a id retTy, curSt)
                    | _ => throw { span := sp, message := "arity mismatch for Arena.get" }
  | .arenaTryGet =>
    match args with | [a, id] => return (.primCall .arenaTryGet [a, id] retTy, curSt)
                    | _ => throw { span := sp, message := "arity mismatch for Arena.tryGet" }
  | .arenaLen =>
    match args with | [a] => return (.unary .arenaLen a .int, curSt)
                    | _ => throw { span := sp, message := "arity mismatch for Arena.len" }
  | .arenaIdIndex =>
    match args with | [id] => return (.unary .arenaIdIndex id .int, curSt)
                    | _ => throw { span := sp, message := "arity mismatch for ArenaId.index" }
  | .arenaIdCompare =>
    let (ordTy, s') <- ensureOrdering pctx sp curSt
    match args with | [a, b] => return (.binary .arenaIdCompare a b ordTy, s')
                    | _ => throw { span := sp, message := "arity mismatch for ArenaId.compare" }
  | .slotMapNew =>
    let siteUid := Int.ofNat (curSt.nextTemp + 1)
    let st' := { curSt with nextTemp := curSt.nextTemp + 1 }
    match args with | [_] => return (.unary .slotMapNew (.intLit siteUid) retTy, st')
                    | _ => throw { span := sp, message := "arity mismatch for SlotMap.new" }
  | .slotMapInsert =>
    match args with | [sm, v] => return (.binary .slotMapInsert sm v retTy, curSt)
                    | _ => throw { span := sp, message := "arity mismatch for SlotMap.insert" }
  | .slotMapGet =>
    match args with | [sm, id] => return (.primCall .slotMapGet [sm, id] retTy, curSt)
                    | _ => throw { span := sp, message := "arity mismatch for SlotMap.get" }
  | .slotMapSet =>
    match args with | [sm, id, v] => return (.primCall .slotMapSet [sm, id, v] retTy, curSt)
                    | _ => throw { span := sp, message := "arity mismatch for SlotMap.set" }
  | .slotMapUpdate =>
    match args with | [sm, id, fn] => return (.primCall .slotMapUpdate [sm, id, fn] retTy, curSt)
                    | _ => throw { span := sp, message := "arity mismatch for SlotMap.update" }
  | .slotMapRemove =>
    match args with | [sm, id] => return (.primCall .slotMapRemove [sm, id] retTy, curSt)
                    | _ => throw { span := sp, message := "arity mismatch for SlotMap.remove" }
  | .slotMapLen =>
    match args with | [sm] => return (.unary .slotMapLen sm .int, curSt)
                    | _ => throw { span := sp, message := "arity mismatch for SlotMap.len" }
  | .slotMapDrain =>
    match args with | [sm, init, fn] => return (.primCall .slotMapDrain [sm, init, fn] retTy, curSt)
                    | _ => throw { span := sp, message := "arity mismatch for SlotMap.drain" }
  | .slotIdCompare =>
    let (ordTy, s') <- ensureOrdering pctx sp curSt
    match args with | [a, b] => return (.binary .slotIdCompare a b ordTy, s')
                    | _ => throw { span := sp, message := "arity mismatch for SlotId.compare" }
  | .compactSlotMapNew =>
    let siteUid := Int.ofNat (curSt.nextTemp + 1)
    let st' := { curSt with nextTemp := curSt.nextTemp + 1 }
    match args with | [_] => return (.unary .compactSlotMapNew (.intLit siteUid) retTy, st')
                    | _ => throw { span := sp, message := "arity mismatch for CompactSlotMap.new" }
  | .compactSlotMapInsert =>
    match args with | [sm, v] => return (.binary .compactSlotMapInsert sm v retTy, curSt)
                    | _ => throw { span := sp, message := "arity mismatch for CompactSlotMap.insert" }
  | .compactSlotMapGet =>
    match args with | [sm, id] => return (.primCall .compactSlotMapGet [sm, id] retTy, curSt)
                    | _ => throw { span := sp, message := "arity mismatch for CompactSlotMap.get" }
  | .compactSlotMapSet =>
    match args with | [sm, id, v] => return (.primCall .compactSlotMapSet [sm, id, v] retTy, curSt)
                    | _ => throw { span := sp, message := "arity mismatch for CompactSlotMap.set" }
  | .compactSlotMapUpdate =>
    match args with | [sm, id, fn] => return (.primCall .compactSlotMapUpdate [sm, id, fn] retTy, curSt)
                    | _ => throw { span := sp, message := "arity mismatch for CompactSlotMap.update" }
  | .compactSlotMapRemove =>
    match args with | [sm, id] => return (.primCall .compactSlotMapRemove [sm, id] retTy, curSt)
                    | _ => throw { span := sp, message := "arity mismatch for CompactSlotMap.remove" }
  | .compactSlotMapLen =>
    match args with | [sm] => return (.unary .compactSlotMapLen sm .int, curSt)
                    | _ => throw { span := sp, message := "arity mismatch for CompactSlotMap.len" }
  | .compactSlotMapDrain =>
    match args with | [sm, init, fn] => return (.primCall .compactSlotMapDrain [sm, init, fn] retTy, curSt)
                    | _ => throw { span := sp, message := "arity mismatch for CompactSlotMap.drain" }
  | .compactSlotIdCompare =>
    let (ordTy, s') <- ensureOrdering pctx sp curSt
    match args with | [a, b] => return (.binary .compactSlotIdCompare a b ordTy, s')
                    | _ => throw { span := sp, message := "arity mismatch for CompactSlotId.compare" }
  | .secMapNew =>
    match args with | [sm] => return (.unary .secMapNew sm retTy, curSt)
                    | _ => throw { span := sp, message := "arity mismatch for SecondaryMap.new" }
  | .secMapSet =>
    match args with | [sec, id, v] => return (.primCall .secMapSet [sec, id, v] retTy, curSt)
                    | _ => throw { span := sp, message := "arity mismatch for SecondaryMap.set" }
  | .secMapGet =>
    match args with | [sec, id] => return (.primCall .secMapGet [sec, id] retTy, curSt)
                    | _ => throw { span := sp, message := "arity mismatch for SecondaryMap.get" }
  | .secMapRemove =>
    match args with | [sec, id] => return (.primCall .secMapRemove [sec, id] retTy, curSt)
                    | _ => throw { span := sp, message := "arity mismatch for SecondaryMap.remove" }
  | .secMapClear =>
    match args with | [sec] => return (.unary .secMapClear sec retTy, curSt)
                    | _ => throw { span := sp, message := "arity mismatch for SecondaryMap.clear" }
  | .secMapLen =>
    match args with | [sec] => return (.unary .secMapLen sec .int, curSt)
                    | _ => throw { span := sp, message := "arity mismatch for SecondaryMap.len" }
  | .compactSecMapNew =>
    match args with | [sm] => return (.unary .compactSecMapNew sm retTy, curSt)
                    | _ => throw { span := sp, message := "arity mismatch for CompactSecondaryMap.new" }
  | .compactSecMapSet =>
    match args with | [sec, id, v] => return (.primCall .compactSecMapSet [sec, id, v] retTy, curSt)
                    | _ => throw { span := sp, message := "arity mismatch for CompactSecondaryMap.set" }
  | .compactSecMapGet =>
    match args with | [sec, id] => return (.primCall .compactSecMapGet [sec, id] retTy, curSt)
                    | _ => throw { span := sp, message := "arity mismatch for CompactSecondaryMap.get" }
  | .compactSecMapRemove =>
    match args with | [sec, id] => return (.primCall .compactSecMapRemove [sec, id] retTy, curSt)
                    | _ => throw { span := sp, message := "arity mismatch for CompactSecondaryMap.remove" }
  | .compactSecMapClear =>
    match args with | [sec] => return (.unary .secMapClear sec retTy, curSt)
                    | _ => throw { span := sp, message := "arity mismatch for CompactSecondaryMap.clear" }
  | .compactSecMapLen =>
    match args with | [sec] => return (.unary .secMapLen sec .int, curSt)
                    | _ => throw { span := sp, message := "arity mismatch for CompactSecondaryMap.len" }
  | .gcArenaNew =>
    let siteUid := Int.ofNat (curSt.nextTemp + 1)
    let st' := { curSt with nextTemp := curSt.nextTemp + 1 }
    match args with | [_] => return (.unary .gcArenaNew (.intLit siteUid) retTy, st')
                    | _ => throw { span := sp, message := "arity mismatch for GcArena.new" }
  | .gcArenaAlloc =>
    match args with | [gc, v] => return (.binary .gcArenaAlloc gc v retTy, curSt)
                    | _ => throw { span := sp, message := "arity mismatch for GcArena.alloc" }
  | .gcArenaGet =>
    match args with | [gc, id] => return (.binary .gcArenaGet gc id retTy, curSt)
                    | _ => throw { span := sp, message := "arity mismatch for GcArena.get" }
  | .gcArenaTryGet =>
    match args with | [gc, id] => return (.primCall .gcArenaTryGet [gc, id] retTy, curSt)
                    | _ => throw { span := sp, message := "arity mismatch for GcArena.tryGet" }
  | .gcArenaSet =>
    match args with | [gc, id, v] => return (.primCall .gcArenaSet [gc, id, v] retTy, curSt)
                    | _ => throw { span := sp, message := "arity mismatch for GcArena.set" }
  | .gcArenaLen =>
    match args with | [gc] => return (.unary .gcArenaLen gc .int, curSt)
                    | _ => throw { span := sp, message := "arity mismatch for GcArena.len" }
  | .gcIdIndex =>
    match args with | [id] => return (.unary .gcIdIndex id .int, curSt)
                    | _ => throw { span := sp, message := "arity mismatch for GcId.index" }
  | .gcIdCompare =>
    let (ordTy, s') <- ensureOrdering pctx sp curSt
    match args with | [a, b] => return (.binary .gcIdCompare a b ordTy, s')
                    | _ => throw { span := sp, message := "arity mismatch for GcId.compare" }
  | .gcArenaCompact =>
    match args with | [gc, roots, chFn, rmFn] => return (.primCall .gcArenaCompact [gc, roots, chFn, rmFn] retTy, curSt)
                    | _ => throw { span := sp, message := "arity mismatch for GcArena.compact" }
  | .ordCompare =>
    match args with
    | [a, b] => synthesizeCompareExpr 64 pctx sp a.ty a b curSt
    | _ => throw { span := sp, message := "arity mismatch for Ord.compare" }
  | .hashHash =>
    match args with
    | [a] => synthesizeHashExpr 64 pctx sp a.ty a curSt
    | _ => throw { span := sp, message := "arity mismatch for Hash.hash" }
  -- Stage 3 (Layers 1 & 2): Scoped Fork-Join Parallelism
  | .parJoin =>
    match args with | [f, g] => return (.primCall .parJoin [f, g] retTy, curSt)
                    | _ => throw { span := sp, message := "arity mismatch for Par.join" }
  | .parMap =>
    match args with | [arr, f] => return (.primCall .parMap [arr, f] retTy, curSt)
                    | _ => throw { span := sp, message := "arity mismatch for Par.map" }
  -- Layer 3 Linear IO, OS/CLI, & Structured Concurrency
  | .consolePrint =>
    match args with | [c, s] => return (.binary .consolePrint c s .console, curSt)
                    | _ => throw { span := sp, message := "arity mismatch for Console.print" }
  | .consolePrintRaw =>
    match args with | [c, s] => return (.binary .consolePrintRaw c s .console, curSt)
                    | _ => throw { span := sp, message := "arity mismatch for Console.printRaw" }
  | .consoleEprint =>
    match args with | [c, s] => return (.binary .consoleEprint c s .console, curSt)
                    | _ => throw { span := sp, message := "arity mismatch for Console.eprint" }
  | .consoleEprintRaw =>
    match args with | [c, s] => return (.binary .consoleEprintRaw c s .console, curSt)
                    | _ => throw { span := sp, message := "arity mismatch for Console.eprintRaw" }
  | .consolePrintInt =>
    match args with | [c, n] => return (.binary .consolePrintInt c n .console, curSt)
                    | _ => throw { span := sp, message := "arity mismatch for Console.printInt" }
  | .consoleReadLine =>
    let (_, s') <- resolveConcreteTy 64 pctx [] [] sp (.con "Result" [] [.con "IoError" [] [], .string]) curSt false
    match args with | [c] => return (.unary .consoleReadLine c retTy, s')
                    | _ => throw { span := sp, message := "arity mismatch for Console.readLine" }
  | .consoleReadLineCancel =>
    let (_, s') <- resolveConcreteTy 64 pctx [] [] sp (.con "Result" [] [.con "IoError" [] [], .string]) curSt false
    match args with | [c, tok, ms] => return (.primCall .consoleReadLineCancel [c, tok, ms] retTy, s')
                    | _ => throw { span := sp, message := "arity mismatch for Console.readLineCancel" }
  | .fileOpenWrite =>
    let (resTy, s') <- resolveConcreteTy 64 pctx [] [] sp (.con "Result" [] [.con "IoError" [] [], .file]) curSt false
    match args with | [p] => return (.unary .fileOpenWrite p resTy, s')
                    | _ => throw { span := sp, message := "arity mismatch for File.openWrite" }
  | .fileOpenAppend =>
    let (resTy, s') <- resolveConcreteTy 64 pctx [] [] sp (.con "Result" [] [.con "IoError" [] [], .file]) curSt false
    match args with | [p] => return (.unary .fileOpenAppend p resTy, s')
                    | _ => throw { span := sp, message := "arity mismatch for File.openAppend" }
  | .fileOpenRead =>
    let (resTy, s') <- resolveConcreteTy 64 pctx [] [] sp (.con "Result" [] [.con "IoError" [] [], .file]) curSt false
    match args with | [p] => return (.unary .fileOpenRead p resTy, s')
                    | _ => throw { span := sp, message := "arity mismatch for File.openRead" }
  | .fileWrite =>
    let (_, s') <- resolveConcreteTy 64 pctx [] [] sp (.con "Result" [] [.con "IoError" [] [], .unit]) curSt false
    match args with | [f, s] => return (.binary .fileWrite f s retTy, s')
                    | _ => throw { span := sp, message := "arity mismatch for File.write" }
  | .fileWriteBytes =>
    let (_, s') <- resolveConcreteTy 64 pctx [] [] sp (.con "Result" [] [.con "IoError" [] [], .unit]) curSt false
    match args with | [f, bs] => return (.binary .fileWriteBytes f bs retTy, s')
                    | _ => throw { span := sp, message := "arity mismatch for File.writeBytes" }
  | .fileReadAll =>
    let (_, s') <- resolveConcreteTy 64 pctx [] [] sp (.con "Result" [] [.con "IoError" [] [], .string]) curSt false
    match args with | [f] => return (.unary .fileReadAll f retTy, s')
                    | _ => throw { span := sp, message := "arity mismatch for File.readAll" }
  | .fileReadBytes =>
    let (_, s') <- resolveConcreteTy 64 pctx [] [] sp (.con "Result" [] [.con "IoError" [] [], .array .byte]) curSt false
    match args with | [f] => return (.unary .fileReadBytes f retTy, s')
                    | _ => throw { span := sp, message := "arity mismatch for File.readBytes" }
  | .fileClose =>
    let (resTy, s') <- resolveConcreteTy 64 pctx [] [] sp (.con "Result" [] [.con "IoError" [] [], .unit]) curSt false
    match args with | [f] => return (.unary .fileClose f resTy, s')
                    | _ => throw { span := sp, message := "arity mismatch for File.close" }
  | .fileReadText =>
    let (resTy, s') <- resolveConcreteTy 64 pctx [] [] sp (.con "Result" [] [.con "IoError" [] [], .string]) curSt false
    match args with | [p] => return (.unary .fileReadText p resTy, s')
                    | _ => throw { span := sp, message := "arity mismatch for File.readText" }
  | .fileWriteText =>
    let (resTy, s') <- resolveConcreteTy 64 pctx [] [] sp (.con "Result" [] [.con "IoError" [] [], .unit]) curSt false
    match args with | [p, s] => return (.binary .fileWriteText p s resTy, s')
                    | _ => throw { span := sp, message := "arity mismatch for File.writeText" }
  | .fileReadFileBytes =>
    let (resTy, s') <- resolveConcreteTy 64 pctx [] [] sp (.con "Result" [] [.con "IoError" [] [], .array .byte]) curSt false
    match args with | [p] => return (.unary .fileReadFileBytes p resTy, s')
                    | _ => throw { span := sp, message := "arity mismatch for File.readFileBytes" }
  | .fileWriteFileBytes =>
    let (resTy, s') <- resolveConcreteTy 64 pctx [] [] sp (.con "Result" [] [.con "IoError" [] [], .unit]) curSt false
    match args with | [p, bs] => return (.binary .fileWriteFileBytes p bs resTy, s')
                    | _ => throw { span := sp, message := "arity mismatch for File.writeFileBytes" }
  | .fileExists =>
    match args with | [p] => return (.unary .fileExists p .bool, curSt)
                    | _ => throw { span := sp, message := "arity mismatch for File.exists" }
  | .fileRemove =>
    let (resTy, s') <- resolveConcreteTy 64 pctx [] [] sp (.con "Result" [] [.con "IoError" [] [], .unit]) curSt false
    match args with | [p] => return (.unary .fileRemove p resTy, s')
                    | _ => throw { span := sp, message := "arity mismatch for File.remove" }
  | .fileRename =>
    let (resTy, s') <- resolveConcreteTy 64 pctx [] [] sp (.con "Result" [] [.con "IoError" [] [], .unit]) curSt false
    match args with | [oldP, newP] => return (.binary .fileRename oldP newP resTy, s')
                    | _ => throw { span := sp, message := "arity mismatch for File.rename" }
  | .fileSync =>
    let (_, s') <- resolveConcreteTy 64 pctx [] [] sp (.con "Result" [] [.con "IoError" [] [], .unit]) curSt false
    match args with | [f] => return (.unary .fileSync f retTy, s')
                    | _ => throw { span := sp, message := "arity mismatch for File.sync" }
  | .fileSize =>
    let (resTy, s') <- resolveConcreteTy 64 pctx [] [] sp (.con "Result" [] [.con "IoError" [] [], .int]) curSt false
    match args with | [p] => return (.unary .fileSize p resTy, s')
                    | _ => throw { span := sp, message := "arity mismatch for File.size" }
  | .fileReadChunk =>
    let (_, s') <- resolveConcreteTy 64 pctx [] [] sp (.con "Result" [] [.con "IoError" [] [], .array .byte]) curSt false
    match args with | [f, n] => return (.binary .fileReadChunk f n retTy, s')
                    | _ => throw { span := sp, message := "arity mismatch for File.readChunk" }
  | .fileChmod =>
    let (resTy, s') <- resolveConcreteTy 64 pctx [] [] sp (.con "Result" [] [.con "IoError" [] [], .unit]) curSt false
    match args with | [p, mode] => return (.binary .fileChmod p mode resTy, s')
                    | _ => throw { span := sp, message := "arity mismatch for File.chmod" }
  | .fileLock =>
    let (_, s') <- resolveConcreteTy 64 pctx [] [] sp (.con "Result" [] [.con "IoError" [] [], .unit]) curSt false
    match args with | [f] => return (.unary .fileLock f retTy, s')
                    | _ => throw { span := sp, message := "arity mismatch for File.lock" }
  | .fileUnlock =>
    let (_, s') <- resolveConcreteTy 64 pctx [] [] sp (.con "Result" [] [.con "IoError" [] [], .unit]) curSt false
    match args with | [f] => return (.unary .fileUnlock f retTy, s')
                    | _ => throw { span := sp, message := "arity mismatch for File.unlock" }
  | .dirList =>
    let (resTy, s') <- resolveConcreteTy 64 pctx [] [] sp (.con "Result" [] [.con "IoError" [] [], .array .string]) curSt false
    match args with | [p] => return (.unary .dirList p resTy, s')
                    | _ => throw { span := sp, message := "arity mismatch for Dir.list" }
  | .dirCreateAll =>
    let (resTy, s') <- resolveConcreteTy 64 pctx [] [] sp (.con "Result" [] [.con "IoError" [] [], .unit]) curSt false
    match args with | [p] => return (.unary .dirCreateAll p resTy, s')
                    | _ => throw { span := sp, message := "arity mismatch for Dir.createAll" }
  | .dirRemoveAll =>
    let (resTy, s') <- resolveConcreteTy 64 pctx [] [] sp (.con "Result" [] [.con "IoError" [] [], .unit]) curSt false
    match args with | [p] => return (.unary .dirRemoveAll p resTy, s')
                    | _ => throw { span := sp, message := "arity mismatch for Dir.removeAll" }
  | .dirCwd =>
    let (resTy, s') <- resolveConcreteTy 64 pctx [] [] sp (.con "Result" [] [.con "IoError" [] [], .string]) curSt false
    match args with | [u] => return (.primCall .dirCwd [u] resTy, s')
                    | _ => throw { span := sp, message := "arity mismatch for Dir.cwd" }
  | .fileIsDir =>
    match args with | [p] => return (.primCall .fileIsDir [p] .bool, curSt)
                    | _ => throw { span := sp, message := "arity mismatch for File.isDir" }
  | .fileStat =>
    let (_, s1) <- resolveConcreteTy 64 pctx [] [] sp (.con "FileStat" [] []) curSt false
    let (resTy, s') <- resolveConcreteTy 64 pctx [] [] sp (.con "Result" [] [.con "IoError" [] [], .con "FileStat" [] []]) s1 false
    match args with | [p] => return (.primCall .fileStat [p] resTy, s')
                    | _ => throw { span := sp, message := "arity mismatch for File.stat" }
  | .fileSeek =>
    let (resTy, s') <- resolveConcreteTy 64 pctx [] [] sp (.con "Result" [] [.con "IoError" [] [], .int]) curSt false
    match args with | [f, off] => return (.primCall .fileSeek [f, off] (.tuple [.file, resTy]), s')
                    | _ => throw { span := sp, message := "arity mismatch for File.seek" }
  | .fileTryLock =>
    let (resTy, s') <- resolveConcreteTy 64 pctx [] [] sp (.con "Result" [] [.con "IoError" [] [], .bool]) curSt false
    match args with | [f] => return (.primCall .fileTryLock [f] (.tuple [.file, resTy]), s')
                    | _ => throw { span := sp, message := "arity mismatch for File.tryLock" }
  | .processArgs =>
    let (resTy, s') <- resolveConcreteTy 64 pctx [] [] sp (.con "Result" [] [.con "IoError" [] [], .array .string]) curSt false
    match args with | [u] => return (.unary .processArgs u resTy, s')
                    | _ => throw { span := sp, message := "arity mismatch for Process.args" }
  | .processRun =>
    let (resTy, s') <- resolveConcreteTy 64 pctx [] [] sp (.con "Result" [] [.con "IoError" [] [], .tuple [.int, .string, .string]]) curSt false
    match args with | [progArg, argvArg] => return (.binary .processRun progArg argvArg resTy, s')
                    | _ => throw { span := sp, message := "arity mismatch for Process.run" }
  | .processRunCancel =>
    let (resTy, s') <- resolveConcreteTy 64 pctx [] [] sp (.con "Result" [] [.con "IoError" [] [], .tuple [.int, .string, .string]]) curSt false
    match args with | [progArg, argvArg, tok, ms] => return (.primCall .processRunCancel [progArg, argvArg, tok, ms] resTy, s')
                    | _ => throw { span := sp, message := "arity mismatch for Process.runCancel" }
  | .processRunBytes =>
    let (resTy, s') <- resolveConcreteTy 64 pctx [] [] sp (.con "Result" [] [.con "IoError" [] [], .tuple [.int, .array .byte, .array .byte]]) curSt false
    match args with | [progArg, argvArg, cwdArg, envArg, inArg, tok, ms] => return (.primCall .processRunBytes [progArg, argvArg, cwdArg, envArg, inArg, tok, ms] resTy, s')
                    | _ => throw { span := sp, message := "arity mismatch for Process.runBytes" }
  | .processSpawn =>
    let (resTy, s') <- resolveConcreteTy 64 pctx [] [] sp (.con "Result" [] [.con "IoError" [] [], .con "Child" [] []]) curSt false
    match args with | [progArg, argvArg, cwdArg, envArg] => return (.primCall .processSpawn [progArg, argvArg, cwdArg, envArg] resTy, s')
                    | _ => throw { span := sp, message := "arity mismatch for Process.spawn" }
  | .processWriteStdin =>
    let (resTy, s') <- resolveConcreteTy 64 pctx [] [] sp (.con "Result" [] [.con "IoError" [] [], .int]) curSt false
    match args with | [ch, bs] => return (.primCall .processWriteStdin [ch, bs] resTy, s')
                    | _ => throw { span := sp, message := "arity mismatch for Process.writeStdin" }
  | .processCloseStdin =>
    match args with | [ch] => return (.primCall .processCloseStdin [ch] .unit, curSt)
                    | _ => throw { span := sp, message := "arity mismatch for Process.closeStdin" }
  | .processReadStdout =>
    let (resTy, s') <- resolveConcreteTy 64 pctx [] [] sp (.con "Result" [] [.con "IoError" [] [], .array .byte]) curSt false
    match args with | [ch, n, tok, ms] => return (.primCall .processReadStdout [ch, n, tok, ms] resTy, s')
                    | _ => throw { span := sp, message := "arity mismatch for Process.readStdout" }
  | .processReadStderr =>
    let (resTy, s') <- resolveConcreteTy 64 pctx [] [] sp (.con "Result" [] [.con "IoError" [] [], .array .byte]) curSt false
    match args with | [ch, n, tok, ms] => return (.primCall .processReadStderr [ch, n, tok, ms] resTy, s')
                    | _ => throw { span := sp, message := "arity mismatch for Process.readStderr" }
  | .processKill =>
    let (resTy, s') <- resolveConcreteTy 64 pctx [] [] sp (.con "Result" [] [.con "IoError" [] [], .unit]) curSt false
    match args with | [ch] => return (.primCall .processKill [ch] resTy, s')
                    | _ => throw { span := sp, message := "arity mismatch for Process.kill" }
  | .processWaitCancel =>
    let (resTy, s') <- resolveConcreteTy 64 pctx [] [] sp (.con "Result" [] [.con "IoError" [] [], .int]) curSt false
    match args with | [ch, tok, ms] => return (.primCall .processWaitCancel [ch, tok, ms] resTy, s')
                    | _ => throw { span := sp, message := "arity mismatch for Process.waitCancel" }
  | .processClose =>
    match args with | [ch] => return (.primCall .processClose [ch] .int, curSt)
                    | _ => throw { span := sp, message := "arity mismatch for Process.close" }
  | .envGet =>
    let (_, s1) <- resolveConcreteTy 64 pctx [] [] sp (.con "Maybe" [] [.string]) curSt false
    let (resTy, s') <- resolveConcreteTy 64 pctx [] [] sp (.con "Result" [] [.con "IoError" [] [], .con "Maybe" [] [.string]]) s1 false
    match args with | [k] => return (.unary .envGet k resTy, s')
                    | _ => throw { span := sp, message := "arity mismatch for Env.get" }
  | .envAll =>
    let (resTy, s') <- resolveConcreteTy 64 pctx [] [] sp (.con "Result" [] [.con "IoError" [] [], .array (.tuple [.string, .string])]) curSt false
    match args with | [u] => return (.primCall .envAll [u] resTy, s')
                    | _ => throw { span := sp, message := "arity mismatch for Env.all" }
  | .timeNowMs =>
    match args with | [u] => return (.unary .timeNowMs u .int, curSt)
                    | _ => throw { span := sp, message := "arity mismatch for Time.nowMs" }
  | .timeMonotonicMs =>
    match args with | [u] => return (.unary .timeMonotonicMs u .int, curSt)
                    | _ => throw { span := sp, message := "arity mismatch for Time.monotonicMs" }
  | .timeMonotonicNs =>
    match args with | [u] => return (.unary .timeMonotonicNs u .int, curSt)
                    | _ => throw { span := sp, message := "arity mismatch for Time.monotonicNs" }
  | .timeSleepMs =>
    match args with | [ms] => return (.unary .timeSleepMs ms .unit, curSt)
                    | _ => throw { span := sp, message := "arity mismatch for Time.sleepMs" }
  | .taskScope =>
    match args with | [bodyFn] => return (.primCall .taskScope [bodyFn] retTy, curSt)
                    | _ => throw { span := sp, message := "arity mismatch for Task.scope" }
  | .taskScopeWith =>
    match args with | [envArg, bodyFn] => return (.primCall .taskScopeWith [envArg, bodyFn] retTy, curSt)
                    | _ => throw { span := sp, message := "arity mismatch for Task.scopeWith" }
  | .taskSpawn =>
    match args with | [sc, payload, fn] => return (.primCall .taskSpawn [sc, payload, fn] retTy, curSt)
                    | _ => throw { span := sp, message := "arity mismatch for Task.spawn" }
  | .chanNew =>
    match args with | [u] => return (.unary .chanNew u retTy, curSt)
                    | _ => throw { span := sp, message := "arity mismatch for Channel.new" }
  | .chanCloneSender =>
    match args with | [s] => return (.unary .chanCloneSender s retTy, curSt)
                    | _ => throw { span := sp, message := "arity mismatch for Channel.cloneSender" }
  | .chanSend =>
    match args with | [s, v] => return (.binary .chanSend s v retTy, curSt)
                    | _ => throw { span := sp, message := "arity mismatch for Channel.send" }
  | .chanCloseSender =>
    match args with | [s] => return (.unary .chanCloseSender s .unit, curSt)
                    | _ => throw { span := sp, message := "arity mismatch for Channel.closeSender" }
  | .chanRecv =>
    match args with | [r] => return (.unary .chanRecv r retTy, curSt)
                    | _ => throw { span := sp, message := "arity mismatch for Channel.recv" }
  | .chanTryRecv =>
    match args with | [r] => return (.unary .chanTryRecv r retTy, curSt)
                    | _ => throw { span := sp, message := "arity mismatch for Channel.tryRecv" }
  | .chanRecvTimeout =>
    match args with | [r, ms] => return (.binary .chanRecvTimeout r ms retTy, curSt)
                    | _ => throw { span := sp, message := "arity mismatch for Channel.recvTimeout" }
  | .chanSelect2 =>
    match args with | [r1, r2] => return (.primCall .chanSelect2 [r1, r2] retTy, curSt)
                    | _ => throw { span := sp, message := "arity mismatch for Channel.select2" }
  | .chanSelect2Timeout =>
    match args with | [r1, r2, ms] => return (.primCall .chanSelect2Timeout [r1, r2, ms] retTy, curSt)
                    | _ => throw { span := sp, message := "arity mismatch for Channel.select2Timeout" }
  | .chanCloseReceiver =>
    match args with | [r] => return (.unary .chanCloseReceiver r .unit, curSt)
                    | _ => throw { span := sp, message := "arity mismatch for Channel.closeReceiver" }
  | .oneshotNew =>
    match args with | [u] => return (.unary .oneshotNew u retTy, curSt)
                    | _ => throw { span := sp, message := "arity mismatch for Oneshot.new" }
  | .oneshotSend =>
    match args with | [rep, v] => return (.binary .oneshotSend rep v .unit, curSt)
                    | _ => throw { span := sp, message := "arity mismatch for Oneshot.send" }
  | .oneshotRecv =>
    match args with | [aw] => return (.unary .oneshotRecv aw retTy, curSt)
                    | _ => throw { span := sp, message := "arity mismatch for Oneshot.recv" }
  | .reqChanNew =>
    match args with | [u] => return (.unary .reqChanNew u retTy, curSt)
                    | _ => throw { span := sp, message := "arity mismatch for ReqChannel.new" }
  | .reqChanCloneSender =>
    match args with | [s] => return (.unary .reqChanCloneSender s retTy, curSt)
                    | _ => throw { span := sp, message := "arity mismatch for ReqChannel.cloneSender" }
  | .reqChanCall =>
    match args with | [s, req] => return (.binary .reqChanCall s req retTy, curSt)
                    | _ => throw { span := sp, message := "arity mismatch for ReqChannel.call" }
  | .reqChanCloseSender =>
    match args with | [s] => return (.unary .reqChanCloseSender s .unit, curSt)
                    | _ => throw { span := sp, message := "arity mismatch for ReqChannel.closeSender" }
  | .reqChanAccept =>
    match args with | [r] => return (.unary .reqChanAccept r retTy, curSt)
                    | _ => throw { span := sp, message := "arity mismatch for ReqChannel.accept" }
  | .reqChanAcceptTimeout =>
    match args with | [r, ms] => return (.binary .reqChanAcceptTimeout r ms retTy, curSt)
                    | _ => throw { span := sp, message := "arity mismatch for ReqChannel.acceptTimeout" }
  | .reqChanCloseReceiver =>
    match args with | [r] => return (.unary .reqChanCloseReceiver r .unit, curSt)
                    | _ => throw { span := sp, message := "arity mismatch for ReqChannel.closeReceiver" }
  | .cancelNew =>
    match args with | [u] => return (.unary .cancelNew u retTy, curSt)
                    | _ => throw { span := sp, message := "arity mismatch for Cancel.new" }
  | .cancelCloneToken =>
    match args with | [tok] => return (.unary .cancelCloneToken tok retTy, curSt)
                    | _ => throw { span := sp, message := "arity mismatch for Cancel.cloneToken" }
  | .cancelTrigger =>
    match args with | [trig] => return (.unary .cancelTrigger trig .unit, curSt)
                    | _ => throw { span := sp, message := "arity mismatch for Cancel.trigger" }
  | .cancelCloseTrigger =>
    match args with | [trig] => return (.unary .cancelCloseTrigger trig .unit, curSt)
                    | _ => throw { span := sp, message := "arity mismatch for Cancel.closeTrigger" }
  | .cancelIsCancelled =>
    match args with | [tok] => return (.unary .cancelIsCancelled tok .bool, curSt)
                    | _ => throw { span := sp, message := "arity mismatch for Cancel.isCancelled" }
  | .cancelCloseToken =>
    match args with | [tok] => return (.unary .cancelCloseToken tok .unit, curSt)
                    | _ => throw { span := sp, message := "arity mismatch for Cancel.closeToken" }
  | .trapCatchPure =>
    let (_, s') <- resolveConcreteTy 64 pctx [] [] sp (.con "TrapError" [] []) curSt false
    match args with | [envArg, fnArg] => return (.primCall .trapCatchPure [envArg, fnArg] retTy, s')
                    | _ => throw { span := sp, message := "arity mismatch for Trap.catchPure" }
  | .crashSnapOpen =>
    let (resTy, s') <- resolveConcreteTy 64 pctx [] [] sp (.con "Result" [] [.con "IoError" [] [], .con "CrashSnapshot" [] []]) curSt false
    match args with | [p] => return (.unary .crashSnapOpen p resTy, s')
                    | _ => throw { span := sp, message := "arity mismatch for CrashSnapshot.open" }
  | .crashSnapCommit =>
    match args with | [snap, bs] => return (.binary .crashSnapCommit snap bs .unit, curSt)
                    | _ => throw { span := sp, message := "arity mismatch for CrashSnapshot.commit" }
  | .crashSnapClose =>
    match args with | [snap] => return (.unary .crashSnapClose snap .unit, curSt)
                    | _ => throw { span := sp, message := "arity mismatch for CrashSnapshot.close" }
  | .signalInstallInterrupt =>
    match args with | [u] => return (.unary .signalInstallInterrupt u .unit, curSt)
                    | _ => throw { span := sp, message := "arity mismatch for Signal.installInterrupt" }
  | .signalWasInterrupted =>
    match args with | [u] => return (.unary .signalWasInterrupted u .bool, curSt)
                    | _ => throw { span := sp, message := "arity mismatch for Signal.wasInterrupted" }
  | .signalClearInterrupt =>
    match args with | [u] => return (.unary .signalClearInterrupt u .unit, curSt)
                    | _ => throw { span := sp, message := "arity mismatch for Signal.clearInterrupt" }
  | .osRandomBytes =>
    let (resTy, s') <- resolveConcreteTy 64 pctx [] [] sp (.con "Result" [] [.con "IoError" [] [], .array .byte]) curSt false
    match args with | [n] => return (.unary .osRandomBytes n resTy, s')
                    | _ => throw { span := sp, message := "arity mismatch for Os.randomBytes" }

/-- Pending ownership actions committed atomically once a pattern fully matches. -/
structure PatCommit where
  vars : List (String × String × Ty × Atom × Bool) -- `(orig, uniq, varTy, srcAtom, varIsOwned)`
  drops : List (Atom × Ty) -- ignored `.wild` / omitted `..` leaves to deep-drop (left-to-right; emitted reverse!)
  frees : List Atom -- destructured owned heap containers (`isBorrow = false`!) to shallow-free (outer-first; emitted inner-first!)

def emitCommitFrees (frees : List Atom) (cur : CoreExpr) (st : MonoState) :
    CoreExpr × MonoState :=
  match frees with
  | [] => (cur, st)
  | c :: rest =>
    let (fn, s1) := freshName "_fs" st
    emitCommitFrees rest (.letVal fn .unit (.freeShallow c) cur) s1

def emitCommitDrops (adts : List MonoAdt) (drops : List (Atom × Ty)) (cur : CoreExpr)
    (st : MonoState) : CoreExpr × MonoState :=
  match drops with
  | [] => (cur, st)
  | (da, dt) :: rest =>
    if tyNeedsDrop adts dt then
      let (dn, s1) := freshName "_dp" st
      emitCommitDrops adts rest (.letVal dn .unit (.dropVal da dt) cur) s1
    else
      emitCommitDrops adts rest cur st

def emitCommitVars (viaBorrow : Bool) (adts : List MonoAdt)
    (vars : List (String × String × Ty × Atom × Bool)) (cur : CoreExpr) : CoreExpr :=
  match vars with
  | [] => cur
  | (_, uniq, vty, src, varOwned) :: rest =>
    let rhs : CoreExpr :=
      if !viaBorrow && varOwned && src.ty.isBorrow && tyNeedsDrop adts vty then .takeOwned src vty
      else .atom src
    emitCommitVars viaBorrow adts rest (.letVal uniq vty rhs cur)

def applyPatCommit (viaBorrow : Bool) (adts : List MonoAdt) (commit : PatCommit)
    (body : CoreExpr) (st : MonoState) : CoreExpr × MonoState :=
  let (cur1, st1) :=
    if !viaBorrow then
      -- `commit.frees` is outer-first; `emitCommitFrees` wraps head closest to `body` (runs LAST)
      -- and tail outermost (runs FIRST -> innermost containers freed before outer!).
      let (cF, sF) := emitCommitFrees commit.frees body st
      -- `commit.drops` is left-to-right; `emitCommitDrops` wraps head closest to `cF` (runs LAST)
      -- and tail outermost (runs FIRST -> true reverse lexical drop order!).
      emitCommitDrops adts commit.drops cF sF
    else
      (body, st)
  (emitCommitVars viaBorrow adts commit.vars.reverse cur1, st1)

/-- Hoist nested leading `letVal` chains from an ANF `CoreExpr`, returning `(wrapper, leaf)`. -/
def peelLets (pf : Nat) (ce : CoreExpr) : (CoreExpr -> CoreExpr) × CoreExpr :=
  match pf with
  | 0 => (id, ce)
  | pf' + 1 =>
    match ce with
    | .letVal n t r b =>
      let (wB, leaf) := peelLets pf' b
      (fun k => .letVal n t r (wB k), leaf)
    | other => (id, other)

/-- True iff `p` destructures a container (tuple, record, or constructor) rather than binding/ignoring a leaf. -/
private def patIsContainer : TPat -> Bool
  | .wild _ _ | .var _ _ _ | .unitLit _ | .boolLit _ _ | .intLit _ _ | .fixedIntLit _ _ _ | .charLit _ _ => false
  | .tuple _ _ _ | .ctor _ _ _ _ _ _ | .record _ _ _ _ _ _ => true

/-- True iff `p` contains at least one refutable literal or constructor test (used to skip
    unnecessary speculative projections during Phase 1 `testPatList`). Fails closed (`true`) on fuel 0. -/
private def patNeedsTest (fuel : Nat) (pctx : ProgramCtx) : TPat -> Bool
  | p =>
    match fuel with
    | 0 => true
    | fuel' + 1 =>
      match p with
      | .wild _ _ | .var _ _ _ | .unitLit _ => false
      | .boolLit _ _ | .intLit _ _ | .fixedIntLit _ _ _ | .charLit _ _ => true
      | .tuple elems _ _ => elems.any (patNeedsTest fuel' pctx)
      | .record _ _ fields _ _ _ => fields.any (fun (_, _, fp) => patNeedsTest fuel' pctx fp)
      | .ctor _ tname _ args _ _ =>
        let isMultiCtor :=
          match findAdtInfo pctx tname with
          | some a => a.ctors.length > 1
          | none => true
        isMultiCtor || args.any (patNeedsTest fuel' pctx)

/-- Bind a matched `TPat` against a scrutinee `Atom` (used by BOTH irrefutable `let`/fn/lambda
    bindings AND Phase 2 of matched `case` arms!).
    Tracks per-subpattern `isOwned : Bool` (`!viaBorrow && !declaredFieldTy.isBorrow`) so:
    - Declared `&'a T` borrowed fields and nested borrowed containers (including inside `.unboxedWrapper`)
      are NEVER `.takeOwned`'d, `.dropVal`'d, or `.freeShallow`'d (`C2-S1-1`, `C2-S1-2` Face A!).
    - Nested owned containers are transferred via `.takeOwned` into a fresh non-borrow owned handle
      before descending, so EVERY `.freeShallow` operates exclusively on an owned non-borrow handle
      (`t.isBorrow = false`, `C2-S1-2` Face B!). -/
private def bindIrrefutablePat (fuel : Nat) (pctx : ProgramCtx) (fnSubst : Subst)
    (tyMap : List (Nat × Ty)) (viaBorrow : Bool) (pat : TPat) (scrut : Atom)
    (env : RenameEnv) (st : MonoState) :
    Except LowerError ((CoreExpr -> CoreExpr) × RenameEnv × MonoState) := do
  let rec walk (f : Nat) (work : List (TPat × Atom × Bool)) (commit : PatCommit) (curEnv : RenameEnv)
      (curSt : MonoState) :
      Except LowerError ((CoreExpr -> CoreExpr) × PatCommit × RenameEnv × MonoState) := do
    match f with
    | 0 => throw { span := Span.point { offset := 0, line := 1, col := 1 }, message := "pattern binding lowering depth exceeded" }
    | f' + 1 =>
      match work with
      | [] => return (id, commit, curEnv, curSt)
      | (p, sc, isOwned) :: rest =>
        let scUnwrapped := sc.ty.unborrow
        match p with
        | .wild _ _ =>
          let nextCommit :=
            if isOwned && tyNeedsDrop curSt.adts scUnwrapped then
              { commit with drops := commit.drops ++ [(sc, scUnwrapped)] }
            else commit
          walk f' rest nextCommit curEnv curSt
        | .unitLit _ | .boolLit _ _ | .intLit _ _ | .fixedIntLit _ _ _ | .charLit _ _ =>
          walk f' rest commit curEnv curSt
        | .var orig pty sp =>
          let (cty, s1) <- resolveConcreteTy 64 pctx fnSubst tyMap sp pty curSt
          let (uniq, s2) := freshUserName orig s1
          let nextCommit := { commit with vars := commit.vars ++ [(orig, uniq, cty, sc, isOwned)] }
          walk f' rest nextCommit ((orig, uniq, cty) :: curEnv) s2
        | .tuple elems _ _ =>
          let elemTys := match scUnwrapped with | .tuple ts => ts | _ => []
          let mut s := curSt
          let mut projWrap : CoreExpr -> CoreExpr := id
          let mut subWork : List (TPat × Atom × Bool) := []
          let mut idx : Nat := 0
          for (ep, ety) in elems.zip elemTys do
            let childOwned := isOwned && !ety.isBorrow
            if childOwned && tyNeedsDrop s.adts ety && patIsContainer ep then
              let (tmp, s1) := freshName "_tup" s
              let (ownTmp, s2) := freshName "_own" s1
              let prevW := projWrap
              let pty := Ty.borrow ety
              let i := idx
              projWrap := fun k =>
                prevW (.letVal tmp pty (.tupleProj sc i pty)
                  (.letVal ownTmp ety (.takeOwned (.var tmp pty) ety) k))
              subWork := subWork ++ [(ep, .var ownTmp ety, true)]
              s := s2
            else
              let pty := if !ety.isBorrow && tyNeedsDrop s.adts ety then Ty.borrow ety else ety
              let (tmp, s1) := freshName "_tup" s
              let prevW := projWrap
              let i := idx
              projWrap := fun k => prevW (.letVal tmp pty (.tupleProj sc i pty) k)
              subWork := subWork ++ [(ep, .var tmp pty, childOwned)]
              s := s1
            idx := idx + 1
          let nextCommit :=
            if isOwned then { commit with frees := commit.frees ++ [sc] } else commit
          let (wRest, finCommit, finEnv, sEnd) <- walk f' (subWork ++ rest) nextCommit curEnv s
          return (fun k => projWrap (wRest k), finCommit, finEnv, sEnd)
        | .ctor cname _ _ args pty sp =>
          let (cty, s0) <- resolveConcreteTy 64 pctx fnSubst tyMap sp pty curSt
          let monoName := match cty.unborrow with | .adt n => n | _ => ""
          let madt <-
            match findMonoAdt s0 monoName with
            | some a => pure a
            | none => throw { span := sp, message := s!"internal error: missing mono ADT `{monoName}`" }
          let ctorInfo <-
            match madt.ctors.find? (fun c => c.name == cname) with
            | some c => pure c
            | none => throw { span := sp, message := s!"internal error: missing ctor `{cname}` in `{monoName}`" }
          match madt.repr with
          | .unboxedWrapper inner =>
            -- Unboxed 1-field wrapper: inner value IS `sc` directly (no container shell to free!).
            -- Re-type `sc` to `inner` (preserving borrow-ness) and drop ownership if `inner` is `.borrow`!
            let childOwned := isOwned && !inner.isBorrow
            let innerSc :=
              match sc with
              | .var n _ =>
                let newTy := if sc.ty.isBorrow && !inner.isBorrow then Ty.borrow inner else inner
                .var n newTy
              | other => other
            match args with
            | [ap] => walk f' ((ap, innerSc, childOwned) :: rest) commit curEnv s0
            | _ => walk f' rest commit curEnv s0
          | .fieldlessEnum =>
            walk f' rest commit curEnv s0
          | .unboxedTagged =>
            let mut s := s0
            let mut projWrap : CoreExpr -> CoreExpr := id
            let mut subWork : List (TPat × Atom × Bool) := []
            let mut idx : Nat := 0
            for (ap, fty) in args.zip ctorInfo.fields do
              let childOwned := isOwned && !fty.isBorrow
              if childOwned && tyNeedsDrop s.adts fty && patIsContainer ap then
                let (tmp, s1) := freshName "_fld" s
                let (ownTmp, s2) := freshName "_own" s1
                let prevW := projWrap
                let fpty := Ty.borrow fty
                let i := idx
                projWrap := fun k =>
                  prevW (.letVal tmp fpty (.ctorProj sc monoName ctorInfo.tag i fpty)
                    (.letVal ownTmp fty (.takeOwned (.var tmp fpty) fty) k))
                subWork := subWork ++ [(ap, .var ownTmp fty, true)]
                s := s2
              else
                let fpty := if !fty.isBorrow && tyNeedsDrop s.adts fty then Ty.borrow fty else fty
                let (tmp, s1) := freshName "_fld" s
                let prevW := projWrap
                let i := idx
                projWrap := fun k => prevW (.letVal tmp fpty (.ctorProj sc monoName ctorInfo.tag i fpty) k)
                subWork := subWork ++ [(ap, .var tmp fpty, childOwned)]
                s := s1
              idx := idx + 1
            let nextCommit :=
              if isOwned then { commit with frees := commit.frees ++ [sc] } else commit
            let (wRest, finCommit, finEnv, sEnd) <- walk f' (subWork ++ rest) nextCommit curEnv s
            return (fun k => projWrap (wRest k), finCommit, finEnv, sEnd)
        | .record _ _ fields omittedIndices pty sp =>
          let (cty, s0) <- resolveConcreteTy 64 pctx fnSubst tyMap sp pty curSt
          let monoName := match cty.unborrow with | .record n => n | _ => ""
          let mrec <-
            match findMonoRecord s0 monoName with
            | some r => pure r
            | none => throw { span := sp, message := s!"internal error: missing mono record `{monoName}`" }
          let mut s := s0
          let mut projWrap : CoreExpr -> CoreExpr := id
          let mut subWork : List (TPat × Atom × Bool) := []
          for (_, idx, fpat) in fields do
            let fty := match mrec.fields[idx]? with | some (_, t) => t | none => .unit
            let childOwned := isOwned && !fty.isBorrow
            if childOwned && tyNeedsDrop s.adts fty && patIsContainer fpat then
              let (tmp, s1) := freshName "_rf" s
              let (ownTmp, s2) := freshName "_own" s1
              let prevW := projWrap
              let fpty := Ty.borrow fty
              projWrap := fun k =>
                prevW (.letVal tmp fpty (.recordProj sc monoName idx fpty)
                  (.letVal ownTmp fty (.takeOwned (.var tmp fpty) fty) k))
              subWork := subWork ++ [(fpat, .var ownTmp fty, true)]
              s := s2
            else
              let fpty := if !fty.isBorrow && tyNeedsDrop s.adts fty then Ty.borrow fty else fty
              let (tmp, s1) := freshName "_rf" s
              let prevW := projWrap
              projWrap := fun k => prevW (.letVal tmp fpty (.recordProj sc monoName idx fpty) k)
              subWork := subWork ++ [(fpat, .var tmp fpty, childOwned)]
              s := s1
          let mut extraDrops : List (Atom × Ty) := []
          if isOwned then
            for oidx in omittedIndices do
              if let some (_, ofty) := mrec.fields[oidx]? then
                if tyNeedsDrop s.adts ofty then
                  let (tmp, s1) := freshName "_om" s
                  let prevW := projWrap
                  let opTy := Ty.borrow ofty
                  projWrap := fun k => prevW (.letVal tmp opTy (.recordProj sc monoName oidx opTy) k)
                  extraDrops := extraDrops ++ [(.var tmp opTy, ofty)]
                  s := s1
          let subCommit :=
            if isOwned then { commit with frees := commit.frees ++ [sc] }
            else commit
          let (wSub, midCommit, midEnv, sMid) <- walk f' subWork subCommit curEnv s
          let afterSubCommit :=
            if isOwned then { midCommit with drops := midCommit.drops ++ extraDrops }
            else midCommit
          let (wRest, finCommit, finEnv, sEnd) <- walk f' rest afterSubCommit midEnv sMid
          return (fun k => projWrap (wSub (wRest k)), finCommit, finEnv, sEnd)
  let rootOwned := !viaBorrow && !scrut.ty.isBorrow
  let (projWrap, finCommit, finEnv, st1) <-
    walk fuel [(pat, scrut, rootOwned)] { vars := [], drops := [], frees := [] } env st
  let adtsSnap := st1.adts
  let fullWrap (body : CoreExpr) : CoreExpr :=
    let (committed, _) := applyPatCommit viaBorrow adtsSnap finCommit body st1
    projWrap committed
  -- Bump `nextTemp` safely past commit temps used inside `fullWrap`
  let bumps := finCommit.frees.length + finCommit.drops.length + 2
  return (fullWrap, finEnv, { st1 with nextTemp := st1.nextTemp + bumps })

/-- Phase 1 of `case` pattern compilation: emit purely read-only speculative tag/literal tests
    left-to-right (ZERO ownership transfer, ZERO drops, ZERO shallow frees!). Only once all tests
    in `work` succeed (`work == []`) does `onMatch` run Phase 2 (`bindIrrefutablePat`) atomically. -/
private def testPatList (fuel : Nat) (pctx : ProgramCtx) (fnSubst : Subst)
    (tyMap : List (Nat × Ty)) (work : List (TPat × Atom)) (resTy : Ty)
    (onMatch : MonoState -> Except LowerError (CoreExpr × MonoState))
    (onFail : CoreExpr) (st : MonoState) : Except LowerError (CoreExpr × MonoState) := do
  match fuel with
  | 0 => throw { span := Span.point { offset := 0, line := 1, col := 1 }, message := "pattern compilation depth exceeded" }
  | fuel' + 1 =>
    match work with
    | [] => onMatch st
    | (pat, scrut) :: rest =>
      let scUnwrapped := scrut.ty.unborrow
      match pat with
      | .wild _ _ | .var _ _ _ | .unitLit _ =>
        testPatList fuel' pctx fnSubst tyMap rest resTy onMatch onFail st
      | .boolLit b _ =>
        let (matched, st1) <- testPatList fuel' pctx fnSubst tyMap rest resTy onMatch onFail st
        if b then return (.caseBool scrut matched onFail resTy, st1)
        else return (.caseBool scrut onFail matched resTy, st1)
      | .intLit n _ =>
        let (matched, st1) <- testPatList fuel' pctx fnSubst tyMap rest resTy onMatch onFail st
        return (.caseInt scrut [(n, matched)] onFail resTy, st1)
      | .fixedIntLit w n _ =>
        let (matched, st1) <- testPatList fuel' pctx fnSubst tyMap rest resTy onMatch onFail st
        let (cmpV, st2) := freshName "_fi" st1
        let litAtom : Atom :=
          match w with
          | .i64 => .intLit n
          | .i32 => .int32Lit n
          | .u32 => .uint32Lit n.toNat
          | .u64 => .uint64Lit n.toNat
          | .u8 => .byteLit n.toNat
        return (.letVal cmpV .bool (.binary (.fixedEq w) scrut litAtom .bool)
          (.caseBool (.var cmpV .bool) matched onFail resTy), st2)
      | .charLit c _ =>
        let (matched, st1) <- testPatList fuel' pctx fnSubst tyMap rest resTy onMatch onFail st
        let (cmpV, st2) := freshName "_ch" st1
        return (.letVal cmpV .bool (.binary .eqChar scrut (.charLit c) .bool)
          (.caseBool (.var cmpV .bool) matched onFail resTy), st2)
      | .tuple elems _ _ =>
        let elemTys := match scUnwrapped with | .tuple ts => ts | _ => []
        let mut curSt := st
        let mut projs : List (String × Ty × Nat) := []
        let mut subWork : List (TPat × Atom) := []
        let mut idx : Nat := 0
        for (ep, ety) in elems.zip elemTys do
          if patNeedsTest 64 pctx ep then
            let pty := if !ety.isBorrow && tyNeedsDrop curSt.adts ety then Ty.borrow ety else ety
            let (tmp, s1) := freshName "_te" curSt
            curSt := s1
            projs := projs ++ [(tmp, pty, idx)]
            subWork := subWork ++ [(ep, .var tmp pty)]
          idx := idx + 1
        let (inner, stEnd) <-
          testPatList fuel' pctx fnSubst tyMap (subWork ++ rest) resTy onMatch onFail curSt
        let wrapped := projs.reverse.foldl
          (fun acc (tmp, pty, i) => .letVal tmp pty (.tupleProj scrut i pty) acc) inner
        return (wrapped, stEnd)
      | .record _ _ fields _ pty sp =>
        let (cty, st0) <- resolveConcreteTy 64 pctx fnSubst tyMap sp pty st
        let monoName := match cty.unborrow with | .record n => n | _ => ""
        let mrec <-
          match findMonoRecord st0 monoName with
          | some r => pure r
          | none => throw { span := sp, message := s!"internal error: missing mono record `{monoName}`" }
        let mut curSt := st0
        let mut projs : List (String × Ty × Nat) := []
        let mut subWork : List (TPat × Atom) := []
        for (_, idx, fpat) in fields do
          if patNeedsTest 64 pctx fpat then
            let fty := match mrec.fields[idx]? with | some (_, t) => t | none => .unit
            let fpty := if !fty.isBorrow && tyNeedsDrop curSt.adts fty then Ty.borrow fty else fty
            let (tmp, s1) := freshName "_rt" curSt
            curSt := s1
            projs := projs ++ [(tmp, fpty, idx)]
            subWork := subWork ++ [(fpat, .var tmp fpty)]
        let (inner, stEnd) <-
          testPatList fuel' pctx fnSubst tyMap (subWork ++ rest) resTy onMatch onFail curSt
        let wrapped := projs.reverse.foldl
          (fun acc (tmp, fpty, i) => .letVal tmp fpty (.recordProj scrut monoName i fpty) acc) inner
        return (wrapped, stEnd)
      | .ctor cname _ _ args pty sp =>
        let (cty, st0) <- resolveConcreteTy 64 pctx fnSubst tyMap sp pty st
        let monoName := match cty.unborrow with | .adt n => n | _ => ""
        let madt <-
          match findMonoAdt st0 monoName with
          | some a => pure a
          | none => throw { span := sp, message := s!"internal error: missing mono ADT `{monoName}`" }
        let ctorInfo <-
          match madt.ctors.find? (fun c => c.name == cname) with
          | some c => pure c
          | none => throw { span := sp, message := s!"internal error: missing ctor `{cname}` in `{monoName}`" }
        match madt.repr with
        | .unboxedWrapper inner =>
          let innerSc :=
            match scrut with
            | .var n _ =>
              let newTy := if scrut.ty.isBorrow && !inner.isBorrow then Ty.borrow inner else inner
              .var n newTy
            | other => other
          match args with
          | [ap] => testPatList fuel' pctx fnSubst tyMap ((ap, innerSc) :: rest) resTy onMatch onFail st0
          | _ => testPatList fuel' pctx fnSubst tyMap rest resTy onMatch onFail st0
        | .fieldlessEnum =>
          let (inner, st1) <- testPatList fuel' pctx fnSubst tyMap rest resTy onMatch onFail st0
          if madt.ctors.length == 1 then
            return (inner, st1)
          else
            let (tagV, st2) := freshName "_tag" st1
            return (.letVal tagV .int (.ctorTag scrut monoName)
              (.caseInt (.var tagV .int) [(Int.ofNat ctorInfo.tag, inner)] onFail resTy), st2)
        | .unboxedTagged =>
          let mut curSt := st0
          let mut projs : List (String × Ty × Nat) := []
          let mut subWork : List (TPat × Atom) := []
          let mut idx : Nat := 0
          for (ap, fty) in args.zip ctorInfo.fields do
            if patNeedsTest 64 pctx ap then
              let fpty := if !fty.isBorrow && tyNeedsDrop curSt.adts fty then Ty.borrow fty else fty
              let (tmp, s1) := freshName "_ct" curSt
              curSt := s1
              projs := projs ++ [(tmp, fpty, idx)]
              subWork := subWork ++ [(ap, .var tmp fpty)]
            idx := idx + 1
          let (inner, st1) <-
            testPatList fuel' pctx fnSubst tyMap (subWork ++ rest) resTy onMatch onFail curSt
          let argsMatched := projs.reverse.foldl
            (fun acc (tmp, fpty, i) => .letVal tmp fpty (.ctorProj scrut monoName ctorInfo.tag i fpty) acc) inner
          if madt.ctors.length == 1 then
            return (argsMatched, st1)
          else
            let (tagV, st2) := freshName "_tag" st1
            return (.letVal tagV .int (.ctorTag scrut monoName)
              (.caseInt (.var tagV .int) [(Int.ofNat ctorInfo.tag, argsMatched)] onFail resTy), st2)

mutual
  /-- Monomorphize a top-level function `fnName` at concrete `concreteArgs`, rejecting polymorphic recursion. -/
  def specializeFn (fuel : Nat) (pctx : ProgramCtx) (fnName : String)
      (concreteArgs : List Ty) (sp : Span) (st : MonoState) :
      Except LowerError (String × MonoState) := do
    match fuel with
    | 0 => throw { span := sp, message := s!"monomorphization depth limit exceeded specializing `{fnName}`" }
    | fuel' + 1 =>
      let monoName := mangleInst fnName concreteArgs
      if st.doneFns.contains monoName then
        return (monoName, st)
      if let some (_, prevArgs) := st.activeFns.find? (fun (n, _) => n == fnName) then
        if prevArgs != concreteArgs then
          let dispName := match findTFn pctx fnName with | some (f, _) => f.displayName | none => fnName
          let prevStr := String.intercalate ", " (prevArgs.map Ty.render)
          let curStr := String.intercalate ", " (concreteArgs.map Ty.render)
          throw { span := sp, message := s!"polymorphic recursion detected on `{dispName}` (cannot monomorphize `{dispName} [{curStr}]` inside `{dispName} [{prevStr}]`)" }
        else
          return (monoName, st)
      let (tf, fnSubst) <-
        match findTFn pctx fnName with
        | some pair => pure pair
        | none => throw { span := sp, message := s!"internal error: unknown function `{fnName}`" }
      let fnFile := (pctx.fnFiles.find? (fun (n, _) => n == fnName)).map Prod.snd |>.getD "<lowering>"
      withLowerFile fnFile do
        if tf.quantVars.length != concreteArgs.length then
          throw { span := sp, message := s!"internal error: type-argument count mismatch specializing `{fnName}`" }
        let tyMap := tf.quantVars.zip concreteArgs
        for ev in tf.eqVars do
          if let some (_, ct) := tyMap.find? (fun (k, _) => k == ev) then
            checkConcreteEq pctx sp ct st

        let mut curSt : MonoState :=
          { st with
            doneFns := monoName :: st.doneFns
            activeFns := (fnName, concreteArgs) :: st.activeFns
          }
        let mut coreParams : List (String × Ty) := []
        let mut env : RenameEnv := []
        let mut paramWrap : CoreExpr -> CoreExpr := id
        for (ppat, pty) in tf.params do
          let (cpty, s1) <- resolveConcreteTy 64 pctx fnSubst tyMap tf.span pty curSt
          let (pname, s2) :=
            match ppat with
            | .var orig _ _ => freshUserName orig s1
            | _ => freshName "_arg" s1
          coreParams := coreParams ++ [(pname, cpty)]
          match ppat with
          | .var orig _ _ =>
            env := (orig, pname, cpty) :: env
            curSt := s2
          | _ =>
            let (w, nextEnv, s3) <-
              bindIrrefutablePat 64 pctx fnSubst tyMap cpty.isBorrow ppat (.var pname cpty) env s2
            let prevW := paramWrap
            paramWrap := fun k => prevW (w k)
            env := nextEnv
            curSt := s3
        let (cRetTy, sRet) <- resolveConcreteTy 64 pctx fnSubst tyMap tf.span tf.retTy curSt
        curSt := sRet
        let (rawBody, sBody) <- lowerExpr fuel' pctx fnSubst tyMap env tf.body curSt
        let coreFn : CoreFn :=
          { name := monoName, params := coreParams, retTy := cRetTy, body := paramWrap rawBody }
        let finalSt :=
          { sBody with
            functions := sBody.functions ++ [coreFn]
            activeFns := sBody.activeFns.filter (fun (n, a) => !(n == fnName && a == concreteArgs))
          }
        return (monoName, finalSt)

  /-- Apply a single nested record-update path `(steps, newValAtom)` to uniquely owned `baseAtom`
      using zero-check in-place mutation (`recordSetInPlace`), dropping any replaced heap-owning leaf value! -/
  def lowerSingleRecordUpdate (fuel : Nat) (pctx : ProgramCtx) (fnSubst : Subst)
      (tyMap : List (Nat × Ty)) (baseAtom : Atom) (steps : List ResolvedFieldStep)
      (valAtom : Atom) (sp : Span) (st : MonoState) : Except LowerError (CoreExpr × MonoState) := do
    match fuel with
    | 0 => throw { span := sp, message := "record update nesting too deep" }
    | fuel' + 1 =>
      match steps with
      | [] => return (.atom valAtom, st)
      | step :: rest =>
        let (recTy, st0) <- resolveConcreteTy 64 pctx fnSubst tyMap sp (.con step.recName [] step.recArgs) st
        let monoName := match recTy with | .record n => n | _ => ""
        let mrec <-
          match findMonoRecord st0 monoName with
          | some r => pure r
          | none => throw { span := sp, message := s!"internal error: missing mono record `{monoName}`" }
        let fieldTy := match mrec.fields[step.fieldIdx]? with | some (_, t) => t | none => .unit
        match rest with
        | [] =>
          -- Leaf field update: drop old heap-owning value before overwriting slot in place!
          if tyNeedsDrop st0.adts fieldTy then
            let (oldV, s1) := freshName "_oldf" st0
            let (drpV, s2) := freshName "_drpf" s1
            let oldRefTy := Ty.borrow fieldTy
            return (
              .letVal oldV oldRefTy (.recordProj baseAtom monoName step.fieldIdx oldRefTy)
                (.letVal drpV .unit (.dropVal (.var oldV oldRefTy) fieldTy)
                  (.recordSetInPlace baseAtom monoName step.fieldIdx valAtom recTy)),
              s2)
          else
            return (.recordSetInPlace baseAtom monoName step.fieldIdx valAtom recTy, st0)
        | _ =>
          -- Intermediate nested record step: take ownership of sub-record (recording parent slot consumed!),
          -- mutate sub-record in place, then write updated pointer back into parent slot (`C2-S1-6`).
          let subRefTy := Ty.borrow fieldTy
          let (oldSubRef, s1) := freshName "_subr" st0
          let (oldSubOwn, s2) := freshName "_sub" s1
          let (newSub, s3) := freshName "_upd" s2
          let (updExpr, s4) <-
            lowerSingleRecordUpdate fuel' pctx fnSubst tyMap (.var oldSubOwn fieldTy) rest valAtom sp s3
          return (
            .letVal oldSubRef subRefTy (.recordProj baseAtom monoName step.fieldIdx subRefTy)
              (.letVal oldSubOwn fieldTy (.takeOwned (.var oldSubRef subRefTy) fieldTy)
                (.letVal newSub fieldTy updExpr
                  (.recordSetInPlace baseAtom monoName step.fieldIdx (.var newSub fieldTy) recTy))),
            s4)

  def lowerExpr (fuel : Nat) (pctx : ProgramCtx) (fnSubst : Subst)
      (tyMap : List (Nat × Ty)) (env : RenameEnv) (e : TExpr) (st : MonoState) :
      Except LowerError (CoreExpr × MonoState) := do
    match fuel with
    | 0 => throw { span := Span.point { offset := 0, line := 1, col := 1 }, message := "internal lowering depth limit exceeded" }
    | fuel' + 1 =>
      let toAtom (sub : TExpr) (curSt : MonoState) :
          Except LowerError ((Atom × (CoreExpr -> CoreExpr)) × MonoState) := do
        let (coreSub, st1) <- lowerExpr fuel' pctx fnSubst tyMap env sub curSt
        let (letWrap, leaf) := peelLets 1024 coreSub
        match leaf with
        | .atom a => return ((a, letWrap), st1)
        | .letVal _ _ _ _ =>
          throw { span := Span.point { offset := 0, line := 1, col := 1 }, message := "ANF let-hoisting depth limit exceeded" }
        | other =>
          let (tmp, st2) := freshName "_t" st1
          let t := other.ty
          return ((.var tmp t, fun k => letWrap (.letVal tmp t other k)), st2)

      let rec lowerPlaceBorrowed (pf : Nat) (pe : TExpr) (curSt : MonoState) :
          Except LowerError ((Atom × (CoreExpr -> CoreExpr)) × MonoState) := do
        match pf with
        | 0 => throw { span := Span.point { offset := 0, line := 1, col := 1 }, message := "borrow place nesting depth limit exceeded" }
        | pf' + 1 =>
          match pe with
          | .localVar name _ sp =>
            match lookupRename name env with
            | some (uniq, ty) =>
              return ensureBorrowed (.var uniq ty) curSt
            | none => throw { span := sp, message := s!"internal lowering error: unbound local `{name}`" }
          | .borrow inner _ _ =>
            lowerPlaceBorrowed pf' inner curSt
          | .fieldAccess inner _ recName recArgs _ fieldIdx ty sp =>
            if recName == "$Vec2" || recName == "$Vec3" || recName == "$Vec4" then
              let dim := if recName == "$Vec2" then 2 else if recName == "$Vec3" then 3 else 4
              let ((atInner, wInner), s1) <- lowerPlaceBorrowed pf' inner curSt
              let (tmp, s2) := freshName "_vf" s1
              return ((.var tmp .float32, fun k => wInner (.letVal tmp .float32 (.unary (.vecProj dim fieldIdx) atInner .float32) k)), s2)
            else
              let (recTy, s0) <- resolveConcreteTy 64 pctx fnSubst tyMap sp (.con recName [] recArgs) curSt
              let (fTy, s1) <- resolveConcreteTy 64 pctx fnSubst tyMap sp ty s0
              let monoName := match recTy.unborrow with | .record n => n | _ => ""
              let ((atInner, wInner), s2) <- lowerPlaceBorrowed pf' inner s1
              let projTy :=
                if fTy.isBorrow then fTy
                else if tyNeedsDrop s2.adts fTy then Ty.borrow fTy
                else fTy
              let (tmp, s3) := freshName "_bf" s2
              return ((.var tmp projTy, fun k => wInner (.letVal tmp projTy (.recordProj atInner monoName fieldIdx projTy) k)), s3)
          | other =>
            let ((atO, wO), s1) <- toAtom other curSt
            let ((bO, wB), s2) := ensureBorrowed atO s1
            return ((bO, fun k => wO (wB k)), s2)

      let lowerGuards (gEnv : RenameEnv) (resTy : Ty) (gs : List TGuardBranch)
          (gSt : MonoState) : Except LowerError (CoreExpr × MonoState) := do
        match gs.reverse with
        | [] => throw { span := Span.point { offset := 0, line := 1, col := 1 }, message := "internal error: empty guard block" }
        | last :: earlier =>
          let (lastBody, st0) <- lowerExpr fuel' pctx fnSubst tyMap gEnv last.body gSt
          let mut acc := lastBody
          let mut curSt := st0
          for g in earlier do
            match g.cond with
            | none =>
              let (b, st1) <- lowerExpr fuel' pctx fnSubst tyMap gEnv g.body curSt
              acc := b
              curSt := st1
            | some condExpr =>
              let (coreCond, st1) <- lowerExpr fuel' pctx fnSubst tyMap gEnv condExpr curSt
              let (coreThen, st2) <- lowerExpr fuel' pctx fnSubst tyMap gEnv g.body st1
              match coreCond with
              | .atom a =>
                acc := .caseBool a coreThen acc resTy
                curSt := st2
              | other =>
                let (tmp, st3) := freshName "_g" st2
                acc := .letVal tmp .bool other (.caseBool (.var tmp .bool) coreThen acc resTy)
                curSt := st3
          return (acc, curSt)

      match e with
      | .intLit n _ => return (.atom (.intLit n), st)
      | .int32Lit n _ => return (.atom (.int32Lit n), st)
      | .uint32Lit n _ => return (.atom (.uint32Lit n), st)
      | .uint64Lit n _ => return (.atom (.uint64Lit n), st)
      | .byteLit n _ => return (.atom (.byteLit n), st)
      | .floatLit f _ => return (.atom (.floatLit f), st)
      | .float32Lit f _ => return (.atom (.float32Lit f), st)
      | .boolLit b _ => return (.atom (.boolLit b), st)
      | .charLit c _ => return (.atom (.charLit c), st)
      | .stringLit s _ => return (.stringLit s, st)
      | .unitLit _ => return (.atom .unitLit, st)
      | .localVar name _ sp =>
        match lookupRename name env with
        | some (uniq, ty) => return (.atom (.var uniq ty), st)
        | none => throw { span := sp, message := s!"internal lowering error: unbound local `{name}`" }
      | .topRef fnName instArgs ty sp =>
        let (fnTy, st0) <- resolveConcreteTy 64 pctx fnSubst tyMap sp ty st
        let mut curSt := st0
        let mut cArgs : List Ty := []
        for a in instArgs do
          let (ca, s') <- resolveConcreteTy 64 pctx fnSubst tyMap sp a curSt
          cArgs := cArgs ++ [ca]
          curSt := s'
        let (monoFn, st1) <- specializeFn fuel' pctx fnName cArgs sp curSt
        match fnTy with
        | .fn paramTys retTy =>
          let (cloName, st2) := freshClosureName st1
          let mut pNames : List (String × Ty) := []
          let mut sCur := st2
          for pt in paramTys do
            let (pn, s') := freshName "_cp" sCur
            pNames := pNames ++ [(pn, pt)]
            sCur := s'
          let argAtoms := pNames.map (fun (n, t) => Atom.var n t)
          let cloFn : CoreClosureFn :=
            { name := cloName, captures := [], params := pNames, retTy := retTy
            , body := .callDirect monoFn argAtoms retTy }
          let st3 := { sCur with closures := sCur.closures ++ [cloFn] }
          return (.makeClosure cloName [] fnTy, st3)
        | _ =>
          return (.callDirect monoFn [] fnTy, st1)
      | .foreignRef _ cSymbol ty sp =>
        let (fnTy, st0) <- resolveConcreteTy 64 pctx fnSubst tyMap sp ty st
        match fnTy with
        | .fn paramTys retTy =>
          let (cloName, st1) := freshClosureName st0
          let mut pNames : List (String × Ty) := []
          let mut sCur := st1
          for pt in paramTys do
            let (pn, s') := freshName "_fp" sCur
            pNames := pNames ++ [(pn, pt)]
            sCur := s'
          let argAtoms := pNames.map (fun (n, t) => Atom.var n t)
          let cloFn : CoreClosureFn :=
            { name := cloName, captures := [], params := pNames, retTy := retTy
            , body := .callForeign cSymbol argAtoms retTy }
          let st2 := { sCur with closures := sCur.closures ++ [cloFn] }
          return (.makeClosure cloName [] fnTy, st2)
        | _ =>
          return (.callForeign cSymbol [] fnTy, st0)
      | .builtinRef op _instArgs ty sp =>
        let (fnTy, st0) <- resolveConcreteTy 64 pctx fnSubst tyMap sp ty st
        match fnTy with
        | .fn paramTys retTy =>
          let (cloName, st1) := freshClosureName st0
          let mut pNames : List (String × Ty) := []
          let mut sCur := st1
          for pt in paramTys do
            let (pn, s') := freshName "_bp" sCur
            pNames := pNames ++ [(pn, pt)]
            sCur := s'
          let argAtoms := pNames.map (fun (n, t) => Atom.var n t)
          let (body, st2) <- lowerBuiltinCall pctx op argAtoms retTy sp sCur
          let cloFn : CoreClosureFn :=
            { name := cloName, captures := [], params := pNames, retTy := retTy, body := body }
          let st3 := { st2 with closures := st2.closures ++ [cloFn] }
          return (.makeClosure cloName [] fnTy, st3)
        | _ => lowerBuiltinCall pctx op [] fnTy sp st0
      | .derivedCompareRef typeName _instArgs ty sp =>
        let (fnTy, st0) <- resolveConcreteTy 64 pctx fnSubst tyMap sp ty st
        match fnTy with
        | .fn [tA, tB] retTy =>
          let (cloName, st1) := freshClosureName st0
          let (pa, st2) := freshName "_ca" st1
          let (pb, st3) := freshName "_cb" st2
          let (body, st4) <- synthesizeCompareExpr 64 pctx sp tA (.var pa tA) (.var pb tB) st3
          let cloFn : CoreClosureFn :=
            { name := cloName, captures := [], params := [(pa, tA), (pb, tB)], retTy := retTy, body := body }
          let st5 := { st4 with closures := st4.closures ++ [cloFn] }
          return (.makeClosure cloName [] fnTy, st5)
        | _ => throw { span := sp, message := s!"internal error: malformed derived compare ref for `{typeName}`" }
      | .derivedDebugRef typeName _instArgs ty sp =>
        let (fnTy, st0) <- resolveConcreteTy 64 pctx fnSubst tyMap sp ty st
        match fnTy with
        | .fn [tA] retTy =>
          let (cloName, st1) := freshClosureName st0
          let (pa, st2) := freshName "_da" st1
          let (body, st3) <- synthesizeDebugExpr 64 pctx sp tA (.var pa tA) st2
          let cloFn : CoreClosureFn :=
            { name := cloName, captures := [], params := [(pa, tA)], retTy := retTy, body := body }
          let st4 := { st3 with closures := st3.closures ++ [cloFn] }
          return (.makeClosure cloName [] fnTy, st4)
        | _ => throw { span := sp, message := s!"internal error: malformed derived debug ref for `{typeName}`" }
      | .ctorVal cname _ _ args ty sp =>
        let (cty, st0) <- resolveConcreteTy 64 pctx fnSubst tyMap sp ty st
        let monoName := match cty with | .adt n => n | _ => ""
        let madt <-
          match findMonoAdt st0 monoName with
          | some a => pure a
          | none => throw { span := sp, message := s!"internal error: missing mono ADT `{monoName}`" }
        let ctorInfo <-
          match madt.ctors.find? (fun c => c.name == cname) with
          | some c => pure c
          | none => throw { span := sp, message := s!"internal error: missing ctor `{cname}` in `{monoName}`" }
        let mut curSt := st0
        let mut argAtoms : List Atom := []
        let mut wrap : CoreExpr -> CoreExpr := id
        for a in args do
          let ((atA, wA), s1) <- toAtom a curSt
          argAtoms := argAtoms ++ [atA]
          let prevW := wrap
          wrap := fun k => prevW (wA k)
          curSt := s1
        return (wrap (.makeCtor monoName ctorInfo.tag argAtoms cty), curSt)
      | .tupleLit elems ty sp =>
        let (cty, st0) <- resolveConcreteTy 64 pctx fnSubst tyMap sp ty st
        let mut curSt := st0
        let mut elemAtoms : List Atom := []
        let mut wrap : CoreExpr -> CoreExpr := id
        for el in elems do
          let ((atE, wE), s1) <- toAtom el curSt
          elemAtoms := elemAtoms ++ [atE]
          let prevW := wrap
          wrap := fun k => prevW (wE k)
          curSt := s1
        return (wrap (.makeTuple elemAtoms cty), curSt)
      | .arrayLit elems elemTy _ sp =>
        let (cElemTy, st0) <- resolveConcreteTy 64 pctx fnSubst tyMap sp elemTy st
        let mut curSt := st0
        let mut elemAtoms : List Atom := []
        let mut wrap : CoreExpr -> CoreExpr := id
        for el in elems do
          let ((atE, wE), s1) <- toAtom el curSt
          elemAtoms := elemAtoms ++ [atE]
          let prevW := wrap
          wrap := fun k => prevW (wE k)
          curSt := s1
        return (wrap (.makeArray elemAtoms cElemTy), curSt)
      | .recordLit _ _ fields ty sp =>
        let (cty, st0) <- resolveConcreteTy 64 pctx fnSubst tyMap sp ty st
        let monoName := match cty with | .record n => n | _ => ""
        let mut curSt := st0
        let mut fieldAtoms : List Atom := []
        let mut wrap : CoreExpr -> CoreExpr := id
        for (_, fe) in fields do
          let ((atF, wF), s1) <- toAtom fe curSt
          fieldAtoms := fieldAtoms ++ [atF]
          let prevW := wrap
          wrap := fun k => prevW (wF k)
          curSt := s1
        return (wrap (.makeRecord monoName fieldAtoms cty), curSt)
      | .fieldAccess target viaBorrow recName recArgs _ fieldIdx ty sp =>
        if recName == "$Vec2" || recName == "$Vec3" || recName == "$Vec4" then
          let dim := if recName == "$Vec2" then 2 else if recName == "$Vec3" then 3 else 4
          let ((atTarget, wrap), st1) <- lowerPlaceBorrowed 64 target st
          return (wrap (.unary (.vecProj dim fieldIdx) atTarget .float32), st1)
        else
        let (recTy, st0) <- resolveConcreteTy 64 pctx fnSubst tyMap sp (.con recName [] recArgs) st
        let (fTy, st1) <- resolveConcreteTy 64 pctx fnSubst tyMap sp ty st0
        let monoName := match recTy.unborrow with | .record n => n | _ => ""
        if !viaBorrow && tyNeedsDrop st1.adts fTy then
          -- Moving a non-Copy field out of an owned record: extract field, drop sibling heap fields, shallow-free record!
          let ((atTarget, wrap), st2) <- toAtom target st1
          let mrec <-
            match findMonoRecord st2 monoName with
            | some r => pure r
            | none => throw { span := sp, message := s!"internal error: missing mono record `{monoName}`" }
          let (fpName, s3) := freshName "_fp" st2
          let (resName, s4) := freshName "_fres" s3
          let (fsName, s5) := freshName "_ffs" s4
          let mut curSt := s5
          let mut dropWrap : CoreExpr -> CoreExpr := id
          let mut idx : Nat := 0
          for (_, sibTy) in mrec.fields do
            if idx != fieldIdx && tyNeedsDrop curSt.adts sibTy then
              let (sf, sA) := freshName "_sf" curSt
              let (sd, sB) := freshName "_sd" sA
              let prevW := dropWrap
              dropWrap := fun k =>
                prevW (.letVal sf (Ty.borrow sibTy) (.recordProj atTarget monoName idx (Ty.borrow sibTy))
                  (.letVal sd .unit (.dropVal (.var sf (Ty.borrow sibTy)) sibTy) k))
              curSt := sB
            idx := idx + 1
          let body : CoreExpr :=
            .letVal fpName (Ty.borrow fTy) (.recordProj atTarget monoName fieldIdx (Ty.borrow fTy))
              (.letVal resName fTy (.takeOwned (.var fpName (Ty.borrow fTy)) fTy)
                (dropWrap (.letVal fsName .unit (.freeShallow atTarget) (.atom (.var resName fTy)))))
          return (wrap body, curSt)
        else
          -- Reading a Copy/borrowed field (e.g. `st0.player.pos.x` or `(&u).name`):
          -- borrow the entire target place chain without moving or freeing intermediate records!
          let ((atTarget, wrap), st2) <- lowerPlaceBorrowed 64 target st1
          return (wrap (.recordProj atTarget monoName fieldIdx fTy), st2)
      | .recordUpdate base _ _ updates ty sp =>
        let (recTy, st0) <- resolveConcreteTy 64 pctx fnSubst tyMap sp ty st
        -- Evaluate ALL update RHS values BEFORE moving/mutating `base` (matches `Ownership.lean`!).
        let mut curSt := st0
        let mut valAtoms : List (List ResolvedFieldStep × Atom) := []
        let mut wrapVals : CoreExpr -> CoreExpr := id
        for (steps, valExpr) in updates do
          let ((atVal, wVal), s1) <- toAtom valExpr curSt
          valAtoms := valAtoms ++ [(steps, atVal)]
          let prevW := wrapVals
          wrapVals := fun k => prevW (wVal k)
          curSt := s1
        let ((atBase, wrapBase), st1) <- toAtom base curSt
        let mut curAtom := atBase
        let mut wrap : CoreExpr -> CoreExpr := fun k => wrapVals (wrapBase k)
        curSt := st1
        for (steps, atVal) in valAtoms do
          let (updExpr, s2) <- lowerSingleRecordUpdate 64 pctx fnSubst tyMap curAtom steps atVal sp curSt
          let (nextVar, s3) := freshName "_ru" s2
          let prevW := wrap
          wrap := fun k => prevW (.letVal nextVar recTy updExpr k)
          curAtom := .var nextVar recTy
          curSt := s3
        return (wrap (.atom curAtom), curSt)
      | .borrow target ty sp =>
        let (bTy, st0) <- resolveConcreteTy 64 pctx fnSubst tyMap sp ty st
        let ((atTarget, wrap), st1) <- lowerPlaceBorrowed 64 target st0
        if atTarget.ty.isBorrow then
          return (wrap (.atom atTarget), st1)
        else
          return (wrap (.borrowVal atTarget bTy), st1)
      | .copyExpr target srcIsBorrow ty sp =>
        let (ownedTy, st0) <- resolveConcreteTy 64 pctx fnSubst tyMap sp ty st
        let ((atTarget, wrap), st1) <- lowerPlaceBorrowed 64 target st0
        let _ := srcIsBorrow
        if !tyNeedsDrop st1.adts ownedTy then
          -- Copying a scalar/Copy value (or `&Copy`) is a zero-cost identity!
          return (wrap (.atom atTarget), st1)
        else
          return (wrap (.cloneVal atTarget ownedTy), st1)
      | .lambda params body ty sp =>
        let (fnTy, st0) <- resolveConcreteTy 64 pctx fnSubst tyMap sp ty st
        let (cloName, st1) := freshClosureName st0
        let mut curSt := st1
        let mut cloParams : List (String × Ty) := []
        let mut bodyEnv := env
        let mut paramWrap : CoreExpr -> CoreExpr := id
        for (ppat, pty) in params do
          let (cpty, s1) <- resolveConcreteTy 64 pctx fnSubst tyMap sp pty curSt
          let (pname, s2) :=
            match ppat with
            | .var orig _ _ => freshUserName orig s1
            | _ => freshName "_lp" s1
          cloParams := cloParams ++ [(pname, cpty)]
          match ppat with
          | .var orig _ _ =>
            bodyEnv := (orig, pname, cpty) :: bodyEnv
            curSt := s2
          | _ =>
            let (w, nextEnv, s3) <-
              bindIrrefutablePat 64 pctx fnSubst tyMap cpty.isBorrow ppat (.var pname cpty) bodyEnv s2
            let prevW := paramWrap
            paramWrap := fun k => prevW (w k)
            bodyEnv := nextEnv
            curSt := s3
        let (rawBody, st2) <- lowerExpr fuel' pctx fnSubst tyMap bodyEnv body curSt
        let fullBody := paramWrap rawBody
        let boundNames := cloParams.map Prod.fst
        let captures <- freeVarsCore 4096 sp boundNames [] fullBody
        let retTy := match fnTy with | .fn _ r => r | other => other
        let cloFn : CoreClosureFn :=
          { name := cloName, captures := captures, params := cloParams, retTy := retTy, body := fullBody }
        let capAtoms := captures.map (fun (n, t) => Atom.var n t)
        let st3 := { st2 with closures := st2.closures ++ [cloFn] }
        return (.makeClosure cloName capAtoms fnTy, st3)
      | .call callee args retTy sp =>
        let (cRet, st0) <- resolveConcreteTy 64 pctx fnSubst tyMap sp retTy st
        let mut curSt := st0
        let mut argAtoms : List Atom := []
        let mut wrap : CoreExpr -> CoreExpr := id
        for a in args do
          let ((atA, wA), s1) <- toAtom a curSt
          argAtoms := argAtoms ++ [atA]
          let prevW := wrap
          wrap := fun k => prevW (wA k)
          curSt := s1
        match callee with
        | .topRef fnName instArgs _ fnSp =>
          let mut cArgs : List Ty := []
          for a in instArgs do
            let (ca, s') <- resolveConcreteTy 64 pctx fnSubst tyMap fnSp a curSt
            cArgs := cArgs ++ [ca]
            curSt := s'
          let (monoFn, st1) <- specializeFn fuel' pctx fnName cArgs sp curSt
          return (wrap (.callDirect monoFn argAtoms cRet), st1)
        | .foreignRef _ cSymbol _ _ =>
          return (wrap (.callForeign cSymbol argAtoms cRet), curSt)
        | .builtinRef op _ _ _ =>
          let (bExpr, st1) <- lowerBuiltinCall pctx op argAtoms cRet sp curSt
          return (wrap bExpr, st1)
        | .derivedCompareRef _ _ _ _ =>
          match argAtoms with
          | [a1, a2] =>
            let (cmpExpr, st1) <- synthesizeCompareExpr 64 pctx sp a1.ty a1 a2 curSt
            return (wrap cmpExpr, st1)
          | _ => throw { span := sp, message := "arity mismatch calling derived compare" }
        | .derivedDebugRef _ _ _ _ =>
          match argAtoms with
          | [a1] =>
            let (dbgExpr, st1) <- synthesizeDebugExpr 64 pctx sp a1.ty a1 curSt
            return (wrap dbgExpr, st1)
          | _ => throw { span := sp, message := "arity mismatch calling derived debug" }
        | otherCallee =>
          let ((atCallee, wCallee), st1) <- lowerPlaceBorrowed 64 otherCallee curSt
          return (wCallee (wrap (.callClosure atCallee argAtoms cRet)), st1)
      | .unary op arg ty sp =>
        let (cTy, st0) <- resolveConcreteTy 64 pctx fnSubst tyMap sp ty st
        let ((aArg, wrap), st1) <- toAtom arg st0
        let cop <-
          match op with
          | .not => pure CoreUnOp.not
          | .neg =>
            match cTy.unborrow with
            | .int => pure CoreUnOp.neg
            | .int32 => pure CoreUnOp.int32Neg
            | .float => pure CoreUnOp.floatNeg
            | .float32 => pure CoreUnOp.float32Neg
            | .vec2 => pure (CoreUnOp.vecNeg 2)
            | .vec3 => pure (CoreUnOp.vecNeg 3)
            | .vec4 => pure (CoreUnOp.vecNeg 4)
            | other => throw { span := sp, message := s!"internal error: unary `-` on unsupported type `{other.render}`" }
        return (wrap (.unary cop aArg cTy), st1)
      | .binary .and lhs rhs _ _ _ =>
        let ((aLhs, wrapL), st1) <- toAtom lhs st
        let (coreRhs, st2) <- lowerExpr fuel' pctx fnSubst tyMap env rhs st1
        return (wrapL (.caseBool aLhs coreRhs (.atom (.boolLit false)) .bool), st2)
      | .binary .or lhs rhs _ _ _ =>
        let ((aLhs, wrapL), st1) <- toAtom lhs st
        let (coreRhs, st2) <- lowerExpr fuel' pctx fnSubst tyMap env rhs st1
        return (wrapL (.caseBool aLhs (.atom (.boolLit true)) coreRhs .bool), st2)
      | .binary .eq lhs rhs operandTy _ sp =>
        let (cOpTy, st0) <- resolveConcreteTy 64 pctx fnSubst tyMap sp operandTy st
        checkConcreteEq pctx sp cOpTy st0
        let ((aLhs, wrapL), st1) <- lowerPlaceBorrowed 64 lhs st0
        let ((aRhs, wrapR), st2) <- lowerPlaceBorrowed 64 rhs st1
        let (eqExpr, st3) <- synthesizeEqExpr 64 pctx sp cOpTy aLhs aRhs st2
        return (wrapL (wrapR eqExpr), st3)
      | .binary .neq lhs rhs operandTy _ sp =>
        let (cOpTy, st0) <- resolveConcreteTy 64 pctx fnSubst tyMap sp operandTy st
        checkConcreteEq pctx sp cOpTy st0
        let ((aLhs, wrapL), st1) <- lowerPlaceBorrowed 64 lhs st0
        let ((aRhs, wrapR), st2) <- lowerPlaceBorrowed 64 rhs st1
        let (eqExpr, st3) <- synthesizeEqExpr 64 pctx sp cOpTy aLhs aRhs st2
        let (tmp, st4) := freshName "_eq" st3
        return (wrapL (wrapR (.letVal tmp .bool eqExpr (.unary .not (.var tmp .bool) .bool))), st4)
      | .binary op lhs rhs operandTy resTy sp =>
        let (cOpTy, st0a) <- resolveConcreteTy 64 pctx fnSubst tyMap sp operandTy st
        let (cResTy, st0) <- resolveConcreteTy 64 pctx fnSubst tyMap sp resTy st0a
        let cop <-
          match cOpTy.unborrow, op with
          | .int, .add => pure CoreBinOp.add
          | .int, .sub => pure CoreBinOp.sub
          | .int, .mul => pure CoreBinOp.mul
          | .int, .div => pure CoreBinOp.div
          | .int, .mod => pure CoreBinOp.mod
          | .int, .lt => pure CoreBinOp.lt
          | .int, .le => pure CoreBinOp.le
          | .int, .gt => pure CoreBinOp.gt
          | .int, .ge => pure CoreBinOp.ge
          | .int32, .add => pure (.fixedAdd .i32)
          | .int32, .sub => pure (.fixedSub .i32)
          | .int32, .mul => pure (.fixedMul .i32)
          | .int32, .div => pure (.fixedDiv .i32)
          | .int32, .mod => pure (.fixedMod .i32)
          | .int32, .lt => pure (.fixedLt .i32)
          | .int32, .le => pure (.fixedLe .i32)
          | .int32, .gt => pure (.fixedGt .i32)
          | .int32, .ge => pure (.fixedGe .i32)
          | .uint32, .add => pure (.fixedAdd .u32)
          | .uint32, .sub => pure (.fixedSub .u32)
          | .uint32, .mul => pure (.fixedMul .u32)
          | .uint32, .div => pure (.fixedDiv .u32)
          | .uint32, .mod => pure (.fixedMod .u32)
          | .uint32, .lt => pure (.fixedLt .u32)
          | .uint32, .le => pure (.fixedLe .u32)
          | .uint32, .gt => pure (.fixedGt .u32)
          | .uint32, .ge => pure (.fixedGe .u32)
          | .uint64, .add => pure (.fixedAdd .u64)
          | .uint64, .sub => pure (.fixedSub .u64)
          | .uint64, .mul => pure (.fixedMul .u64)
          | .uint64, .div => pure (.fixedDiv .u64)
          | .uint64, .mod => pure (.fixedMod .u64)
          | .uint64, .lt => pure (.fixedLt .u64)
          | .uint64, .le => pure (.fixedLe .u64)
          | .uint64, .gt => pure (.fixedGt .u64)
          | .uint64, .ge => pure (.fixedGe .u64)
          | .byte, .add => pure .byteAdd
          | .byte, .sub => pure .byteSub
          | .byte, .mul => pure (.fixedMul .u8)
          | .byte, .div => pure (.fixedDiv .u8)
          | .byte, .mod => pure (.fixedMod .u8)
          | .byte, .lt => pure (.fixedLt .u8)
          | .byte, .le => pure (.fixedLe .u8)
          | .byte, .gt => pure (.fixedGt .u8)
          | .byte, .ge => pure (.fixedGe .u8)
          | .float, .add => pure .floatAdd
          | .float, .sub => pure .floatSub
          | .float, .mul => pure .floatMul
          | .float, .div => pure .floatDiv
          | .float, .lt => pure .floatLt
          | .float, .le => pure .floatLe
          | .float, .gt => pure .floatGt
          | .float, .ge => pure .floatGe
          | .float32, .add => pure .float32Add
          | .float32, .sub => pure .float32Sub
          | .float32, .mul => pure .float32Mul
          | .float32, .div => pure .float32Div
          | .float32, .lt => pure .float32Lt
          | .float32, .le => pure .float32Le
          | .float32, .gt => pure .float32Gt
          | .float32, .ge => pure .float32Ge
          | .vec2, .add => pure (.vecAdd 2)
          | .vec2, .sub => pure (.vecSub 2)
          | .vec2, .mul => pure (.vecMul 2)
          | .vec2, .div => pure (.vecDiv 2)
          | .vec3, .add => pure (.vecAdd 3)
          | .vec3, .sub => pure (.vecSub 3)
          | .vec3, .mul => pure (.vecMul 3)
          | .vec3, .div => pure (.vecDiv 3)
          | .vec4, .add => pure (.vecAdd 4)
          | .vec4, .sub => pure (.vecSub 4)
          | .vec4, .mul => pure (.vecMul 4)
          | .vec4, .div => pure (.vecDiv 4)
          | other, _ =>
            throw { span := sp, message := s!"internal error: unexpected binary operator on `{other.render}` in lowering" }
        let ((aLhs, wrapL), st1) <- toAtom lhs st0
        let ((aRhs, wrapR), st2) <- toAtom rhs st1
        return (wrapL (wrapR (.binary cop aLhs aRhs cResTy)), st2)
      | .letIn binds body _ letSp =>
        let mut curEnv := env
        let mut curSt := st
        let mut wrap : CoreExpr -> CoreExpr := id
        for b in binds do
          let (coreRhs, st1) <- lowerExpr fuel' pctx fnSubst tyMap curEnv b.rhs curSt
          let (rhsTy, st2) <- resolveConcreteTy 64 pctx fnSubst tyMap letSp b.patTy st1
          let (rhsPrefix, rhsLeaf) :=
            if rhsTy.isBorrow then peelLets 1024 coreRhs else (id, coreRhs)
          if rhsTy.isBorrow then
            match rhsLeaf with
            | .letVal _ _ _ _ => throw { span := letSp, message := "ANF let-hoisting depth limit exceeded" }
            | _ => pure ()
          match b.pat with
          | .var orig _ _ =>
            let (uniq, s3) := freshUserName orig st2
            let prevW := wrap
            wrap := fun k => prevW (rhsPrefix (.letVal uniq rhsTy rhsLeaf k))
            curEnv := (orig, uniq, rhsTy) :: curEnv
            curSt := s3
          | .wild _ _ | .unitLit _ =>
            let (uniq, s3) := freshName "_ign" st2
            let prevW := wrap
            if tyNeedsDrop s3.adts rhsTy then
              let (drp, s4) := freshName "_igndrp" s3
              wrap := fun k => prevW (rhsPrefix (.letVal uniq rhsTy rhsLeaf (.letVal drp .unit (.dropVal (.var uniq rhsTy) rhsTy) k)))
              curSt := s4
            else
              wrap := fun k => prevW (rhsPrefix (.letVal uniq rhsTy rhsLeaf k))
              curSt := s3
          | pat =>
            let (tmp, s3) := freshName "_let" st2
            let (patWrap, nextEnv, s4) <-
              bindIrrefutablePat 64 pctx fnSubst tyMap rhsTy.isBorrow pat (.var tmp rhsTy) curEnv s3
            let prevW := wrap
            wrap := fun k => prevW (rhsPrefix (.letVal tmp rhsTy rhsLeaf (patWrap k)))
            curEnv := nextEnv
            curSt := s4
        let (coreBody, stEnd) <- lowerExpr fuel' pctx fnSubst tyMap curEnv body curSt
        return (wrap coreBody, stEnd)
      | .caseGuards guards resTy sp =>
        let (cResTy, st0) <- resolveConcreteTy 64 pctx fnSubst tyMap sp resTy st
        lowerGuards env cResTy guards st0
      | .caseOf scrut _ viaBorrow arms resTy sp =>
        let (cResTy, st0) <- resolveConcreteTy 64 pctx fnSubst tyMap sp resTy st
        let ((aScrut, wrapScrut), st1) <- toAtom scrut st0
        let effBorrow := viaBorrow || aScrut.ty.isBorrow
        let lowerArmBody (arm : TCaseArm) (armEnv : RenameEnv) (s0 : MonoState) :
            Except LowerError (CoreExpr × MonoState) :=
          match arm.body with
          | some b => lowerExpr fuel' pctx fnSubst tyMap armEnv b s0
          | none => lowerGuards armEnv cResTy arm.guards s0
        let mut curFail : CoreExpr := .trap .unreachable cResTy
        let mut curSt := st1
        for arm in arms.reverse do
          let (armExpr, sNext) <- testPatList 128 pctx fnSubst tyMap [(arm.pat, aScrut)] cResTy
            (fun sA => do
              let (patWrap, armEnv, sB) <-
                bindIrrefutablePat 128 pctx fnSubst tyMap effBorrow arm.pat aScrut env sA
              let (armBody, sC) <- lowerArmBody arm armEnv sB
              return (patWrap armBody, sC))
            curFail curSt
          curFail := armExpr
          curSt := sNext
        return (wrapScrut curFail, curSt)
end

/-- Whole-program lowering over a topologically sorted list of `TModule`s (entry module last). -/
def lowerModules (tmods : List TModule) : Except LowerError CoreProgram := do
  let entry <-
    match tmods.getLast? with
    | some m => pure m
    | none => throw { span := Span.point { offset := 0, line := 1, col := 1 }, message := "no modules provided to compiler" }

  let mut allAdts : List AdtInfo := []
  let mut allRecords : List RecordInfo := []
  let mut allFns : List (TFn × Subst) := []
  let mut allFnFiles : List (String × String) := []
  for tm in tmods do
    for a in tm.adts do
      if !allAdts.any (fun x => x.name == a.name) then
        allAdts := allAdts ++ [a]
    for r in tm.records do
      if !allRecords.any (fun x => x.name == r.name) then
        allRecords := allRecords ++ [r]
    for f in tm.functions do
      allFns := allFns ++ [(f, tm.subst)]
      allFnFiles := allFnFiles ++ [(f.name, tm.file)]

  let initSt : MonoState :=
    { nextTemp := 0, nextClosure := 0, adts := [], records := []
    , functions := [], closures := [], doneFns := [], activeFns := []
    , doneTypes := [], activeTypes := [], doneEqs := [], doneCmps := [] }

  let baseCtx : ProgramCtx :=
    { entryLayer := entry.layer
    , entryModuleName := entry.name
    , entryExports := entry.exports.map ExportItem.name
    , adts := allAdts
    , records := allRecords
    , functions := allFns
    , fnFiles := allFnFiles
    , foreigns := []
    }

  -- Resolve all Layer 4 `foreign` declarations
  let mut st := initSt
  let mut coreForeigns : List CoreForeignFn := []
  for tm in tmods do
    for fd in tm.foreigns do
      let mut pts : List Ty := []
      for pt in fd.paramTys do
        let (ct, s1) <- withLowerFile tm.file (resolveConcreteTy 64 baseCtx tm.subst [] fd.span pt st)
        pts := pts ++ [ct]
        st := s1
      let (rt, s2) <- withLowerFile tm.file (resolveConcreteTy 64 baseCtx tm.subst [] fd.span fd.retTy st)
      st := s2
      match coreForeigns.find? (fun cf => cf.cSymbol == fd.cSymbol) with
      | none =>
        coreForeigns := coreForeigns ++ [{ cSymbol := fd.cSymbol, paramTys := pts, retTy := rt }]
      | some existing =>
        if existing.paramTys != pts || existing.retTy != rt then
          throw { file := tm.file, span := fd.span, message := s!"conflicting `foreign` signatures for C symbol `{fd.cSymbol}`" }

  let pctx : ProgramCtx := { baseCtx with foreigns := coreForeigns }

  -- Specialize `main` (and all transitively reachable polymorphic instantiations) first.
  match findTFn pctx "main" with
  | some (mf, _) =>
    if !mf.quantVars.isEmpty then
      throw { file := entry.file, span := mf.span, message := "`main` cannot be polymorphic" }
    let (_, st1) <- specializeFn 512 pctx "main" [] mf.span st
    st := st1
  | none =>
    -- Library module(s) without `main`: specialize all monomorphic top-level functions in entry module.
    for f in entry.functions do
      if f.quantVars.isEmpty then
        let (_, st1) <- specializeFn 512 pctx f.name [] f.span st
        st := st1

  return {
    layer := pctx.entryLayer
    moduleName := pctx.entryModuleName
    exports := pctx.entryExports
    adts := st.adts
    records := st.records
    foreigns := coreForeigns
    functions := st.functions
    closures := st.closures
  }

def lowerModule (tm : TModule) : Except LowerError CoreProgram :=
  lowerModules [tm]

end Xylem.Core
