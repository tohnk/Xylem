import Xylem.Core.Ast
import Xylem.Core.BuiltinModules

namespace Xylem.Core

/-!
Multi-module dependency graph validator and compiler-enforced 4-layer checker (SPEC.md Section 5.1).
- Enforces the strict import matrix via `Layer.canImport`:
    core  -> core
    pure  -> core, pure
    shell -> core, pure, shell, ffi
    ffi   -> (none — strict leaf)
- Rejects duplicate module names, missing imports, and import cycles.
- Enforces per-layer construct permissions (`partial` only in `shell`, `foreign` only in `ffi`,
  `ffi` contains only `foreign` declarations with primitive C-safe types).
- Returns modules topologically sorted (dependencies before dependents).
-/

structure ModuleError where
  file : String
  span : Span
  message : String
  deriving Repr, BEq

def unwrapTyParens : TyExpr -> TyExpr
  | .paren inner _ => unwrapTyParens inner
  | other => other

def isUnitTyExpr (t : TyExpr) : Bool :=
  match unwrapTyParens t with
  | .unit _ | .con "Unit" [] [] _ => true
  | _ => false

def isFfiScalarRetTy : TyExpr -> Bool
  | .con "Int" [] [] _ => true
  | .con "Int32" [] [] _ => true
  | .con "UInt32" [] [] _ => true
  | .con "UInt64" [] [] _ => true
  | .con "Byte" [] [] _ => true
  | .con "Float" [] [] _ => true
  | .con "Float32" [] [] _ => true
  | .con "Bool" [] [] _ => true
  | .con "Char" [] [] _ => true
  | .con "Unit" [] [] _ => true
  | .unit _ => true
  | .paren inner _ => isFfiScalarRetTy inner
  | _ => false

def isFfiElemTy (flatRecs : List String) : TyExpr -> Bool
  | .con "Int" [] [] _ => true
  | .con "Int32" [] [] _ => true
  | .con "UInt32" [] [] _ => true
  | .con "UInt64" [] [] _ => true
  | .con "Byte" [] [] _ => true
  | .con "Float" [] [] _ => true
  | .con "Float32" [] [] _ => true
  | .con "Vec2" [] [] _ => true
  | .con "Vec3" [] [] _ => true
  | .con "Vec4" [] [] _ => true
  | .con "Bool" [] [] _ => true
  | .con "Char" [] [] _ => true
  | .con name [] [] _ => flatRecs.contains name
  | .paren inner _ => isFfiElemTy flatRecs inner
  | _ => false

def isFfiSafeTy (t : TyExpr) : Bool :=
  match unwrapTyParens t with
  | .borrow _ inner _ =>
    match unwrapTyParens inner with
    | .con "String" [] [] _ => true
    | _ => false
  | other => isFfiScalarRetTy other

def isFfiViewParamTy (flatRecs : List String) (t : TyExpr) : Bool :=
  match unwrapTyParens t with
  | .borrow _ inner _ =>
    match unwrapTyParens inner with
    | .con "String" [] [] _ => true
    | .con "Array" [] [elem] _ => isFfiElemTy flatRecs elem
    | _ => false
  | .con "Slice" lts [elem] _ => lts.length <= 1 && isFfiElemTy flatRecs elem
  | .con "StrSlice" lts [] _ => lts.length <= 1
  | _ => false

def ownedFfiArrayElem? (flatRecs : List String) (t : TyExpr) : Option TyExpr :=
  match unwrapTyParens t with
  | .con "Array" [] [elem] _ =>
    if isFfiElemTy flatRecs elem then some (unwrapTyParens elem) else none
  | _ => none

def ffiElemName (t : TyExpr) : Option String :=
  match unwrapTyParens t with
  | .con name [] [] _ => some name
  | _ => none

def collectFfiFlatRecordNames (m : Module) : List String :=
  m.decls.filterMap fun
    | .recordDecl rd => some rd.name
    | _ => none

def checkFfiFlatRecord (file : String) (m : Module) (flatRecs : List String) (rd : RecordDecl) :
    Except ModuleError Unit := do
  if rd.isLinear then
    throw { file := file, span := rd.span, message := s!"`ffi` record `{rd.name}` in `{m.name}` cannot be `linear` (must be a flat C-layout all-primitive record)" }
  if !rd.lifetimeParams.isEmpty || !rd.typeParams.isEmpty then
    throw { file := file, span := rd.span, message := s!"`ffi` record `{rd.name}` in `{m.name}` cannot have type or lifetime parameters (must be a flat C-layout all-primitive record)" }
  if rd.fields.isEmpty then
    throw { file := file, span := rd.span, message := s!"`ffi` record `{rd.name}` in `{m.name}` must have at least one field" }
  for f in rd.fields do
    if !isFfiElemTy flatRecs f.ty then
      throw { file := file, span := f.ty.span, message := s!"`ffi` record `{rd.name}` field `{f.name}` must be a flat C-layout primitive, SIMD vector, or local flat record type" }

def isReservedCSymbol (sym : String) : Bool :=
  let forbidden :=
    ["main", "exit", "_exit", "abort", "system", "free", "malloc", "calloc", "realloc",
     "printf", "fprintf", "puts", "fopen", "fclose", "fread", "fwrite"]
  let forbiddenPrefixes :=
    ["xylem_", "xy_fn_", "xy_clo_", "xy_vtab_", "xy_eq_", "xy_cmp_", "xy_drop_", "xy_clone_"]
  let isC11Reserved :=
    sym.startsWith "__" ||
    match sym.toList with
    | '_' :: c1 :: _ => 'A' <= c1 && c1 <= 'Z'
    | _ => false
  forbidden.contains sym || forbiddenPrefixes.any (fun p => sym.startsWith p) || isC11Reserved

def isValidCSymbol (sym : String) : Bool :=
  match sym.toList with
  | [] => false
  | c0 :: rest =>
    let isStart := ('a' <= c0 && c0 <= 'z') || ('A' <= c0 && c0 <= 'Z') || c0 == '_'
    let isRest := rest.all fun c =>
      ('a' <= c && c <= 'z') || ('A' <= c && c <= 'Z') || ('0' <= c && c <= '9') || c == '_'
    isStart && isRest && !isReservedCSymbol sym

def checkFfiSignature (file : String) (flatRecs : List String) (fd : ForeignDecl) : Except ModuleError Unit :=
  if !isValidCSymbol fd.cSymbol then
    .error { file := file, span := fd.span, message := s!"`foreign` function `{fd.name}` has invalid or reserved C symbol name `{fd.cSymbol}` (must match `[A-Za-z_][A-Za-z0-9_]*` and not clash with reserved runtime/C symbols)" }
  else
    let unwrapTop :=
      match unwrapTyParens fd.ty with
      | .forallLt _ body _ => unwrapTyParens body
      | other => other
    -- Collect unparenthesized top-level arrow chain (exact match with `TypeCheck.parseTyExprToInfer.collectChain`, `C1-S1-2`!).
    let rec collectChain (fuel : Nat) (t : TyExpr) (acc : List TyExpr) : List TyExpr × TyExpr :=
      match fuel with
      | 0 => (acc.reverse, t)
      | fuel' + 1 =>
        match t with
        | .arrow a b _ => collectChain fuel' b (a :: acc)
        | other => (acc.reverse, other)
    let (paramTys, retTy) := collectChain 64 unwrapTop []
    if paramTys.isEmpty then
      .error { file := file, span := retTy.span, message := s!"`foreign` declaration `{fd.name}` must have a function type `... -> ...` (use `Unit -> T` for 0-arg C functions)" }
    else do
      let mut ownedArrs : List (TyExpr × Span) := []
      for p in paramTys do
        match ownedFfiArrayElem? flatRecs p with
        | some elemTy =>
          ownedArrs := ownedArrs ++ [(elemTy, p.span)]
        | none =>
          if !(isFfiScalarRetTy p || isFfiViewParamTy flatRecs p) then
            throw { file := file, span := p.span, message := s!"`foreign` function `{fd.name}` parameter must be a primitive C-safe type (`Int`, `Int32`, `UInt32`, `UInt64`, `Byte`, `Float`, `Float32`, `Bool`, `Char`, `Unit`, `&String`) or a decoupled C buffer view (`&Array T`, `Slice T`, `StrSlice`, or uniquely owned `Array T`)" }
          if isUnitTyExpr p && paramTys.length != 1 then
            throw { file := file, span := p.span, message := s!"`foreign` function `{fd.name}` may only use `Unit` as the sole parameter of a 0-arg C function (`Unit -> T`)" }
      match ownedArrs with
      | [] =>
        -- Return type cannot be `&String` (even parenthesized — no borrowed C pointer escaping without validation)
        match unwrapTyParens retTy with
        | .borrow _ _ sp =>
          throw { file := file, span := sp, message := s!"`foreign` function `{fd.name}` cannot return a borrowed `&String` directly" }
        | _ =>
          if !isFfiScalarRetTy retTy then
            throw { file := file, span := retTy.span, message := s!"`foreign` function `{fd.name}` return type must be a primitive C-safe type (`Int`, `Int32`, `UInt32`, `UInt64`, `Byte`, `Float`, `Float32`, `Bool`, `Char`, `Unit`)" }
      | [(inElem, _)] =>
        match unwrapTyParens retTy with
        | .con "Array" [] [outElem] sp =>
          if ffiElemName inElem != ffiElemName outElem then
            throw { file := file, span := sp, message := s!"`foreign` function `{fd.name}` returning owned `Array` must match its input owned `Array` element type" }
        | .tuple [arrOut, primOut] sp =>
          match unwrapTyParens arrOut with
          | .con "Array" [] [outElem] _ =>
            if ffiElemName inElem != ffiElemName outElem then
              throw { file := file, span := sp, message := s!"`foreign` function `{fd.name}` returning `(Array T, R)` must match its input owned `Array` element type" }
            if !isFfiScalarRetTy primOut || isUnitTyExpr primOut then
              throw { file := file, span := primOut.span, message := s!"`foreign` function `{fd.name}` tuple return second component must be a non-Unit primitive C-safe type" }
          | _ =>
            throw { file := file, span := sp, message := s!"`foreign` function `{fd.name}` with an owned `Array T` fill parameter must return `Array T` or `(Array T, PrimRet)`" }
        | other =>
          throw { file := file, span := other.span, message := s!"`foreign` function `{fd.name}` with an owned `Array T` fill parameter must return `Array T` or `(Array T, PrimRet)`" }
      | _ :: (_, sp2) :: _ =>
        throw { file := file, span := sp2, message := s!"`foreign` function `{fd.name}` accepts at most one uniquely owned `Array T` fill buffer parameter" }

def checkDeclForLayer (file : String) (m : Module) (d : Decl) : Except ModuleError Unit :=
  match d with
  | .foreignDecl fd =>
    if !m.layer.allowsForeign then
      .error { file := file, span := fd.span, message := s!"`foreign` declaration `{fd.name}` is only allowed in an `ffi` module (found in `{m.layer.name}` module `{m.name}`)" }
    else
      checkFfiSignature file (collectFfiFlatRecordNames m) fd
  | .fn f =>
    if m.layer == .ffi then
      .error { file := file, span := f.span, message := s!"`ffi` module `{m.name}` may only contain `foreign` declarations and flat C-layout `record` types (move `{f.name}` to `shell`/`format`/`core`)" }
    else if f.isPartial && !m.layer.allowsLinearIoAndPartial then
      .error { file := file, span := f.span, message := s!"`partial` function `{f.name}` is only allowed in a `shell` module (found in `{m.layer.name}` module `{m.name}`)" }
    else if f.isPartial && f.decreases.isSome then
      .error { file := file, span := f.span, message := s!"`partial` function `{f.name}` cannot also carry a `decreases` termination measure" }
    else .ok ()
  | .sig s =>
    if m.layer == .ffi then
      .error { file := file, span := s.span, message := s!"`ffi` module `{m.name}` may only contain `foreign` declarations and flat C-layout `record` types" }
    else .ok ()
  | .dataDecl dd =>
    if m.layer == .ffi then
      .error { file := file, span := dd.span, message := s!"`ffi` module `{m.name}` may only contain `foreign` declarations and flat C-layout `record` types" }
    else .ok ()
  | .recordDecl rd =>
    if m.layer == .ffi then
      checkFfiFlatRecord file m (collectFfiFlatRecordNames m) rd
    else .ok ()

def checkDeclsForLayer (file : String) (m : Module) : List Decl -> Except ModuleError Unit
  | [] => .ok ()
  | d :: rest => do
    checkDeclForLayer file m d
    checkDeclsForLayer file m rest

def checkLayerConstructs (file : String) (m : Module) : Except ModuleError Unit :=
  if m.layer == .ffi && !m.imports.isEmpty then
    match m.imports with
    | imp :: _ =>
      .error { file := file, span := imp.span, message := s!"`ffi` module `{m.name}` is a strict leaf layer and may not import `{imp.moduleName}`" }
    | [] => checkDeclsForLayer file m m.decls
  else
    checkDeclsForLayer file m m.decls

def checkNoDupAndConstructs (seen : List String) : List (String × Module) -> Except ModuleError Unit
  | [] => .ok ()
  | (file, m) :: rest =>
    if seen.contains m.name then
      .error { file := file, span := m.span, message := s!"duplicate module `{m.name}`" }
    else
      match checkLayerConstructs file m with
      | .error e => .error e
      | .ok () => checkNoDupAndConstructs (m.name :: seen) rest

/-- Layers of everything `name` refers to: a compiler-implemented module, a source file, or both. -/
def importLayers (allModules : List (String × Module)) (name : String) : List Layer :=
  ((findBuiltinModule? name).map (·.layer)).toList ++
    (allModules.filter (fun (_, tm) => tm.name == name)).map (fun (_, tm) => tm.layer)

def checkModuleImports (allModules : List (String × Module)) (file : String) (m : Module)
    (seenAliases : List String) : List ImportDecl -> Except ModuleError Unit
  | [] => .ok ()
  | imp :: rest =>
    if seenAliases.contains imp.aliasName then
      .error { file := file, span := imp.span, message := s!"duplicate import alias `{imp.aliasName}` in module `{m.name}`" }
    else
      let layerViolation (target : Layer) : ModuleError :=
        { file := file, span := imp.span, message := s!"layer violation: `{m.layer.name}` module `{m.name}` cannot import `{target.name}` module `{imp.moduleName}`" }
      match importLayers allModules imp.moduleName with
      | [] =>
        .error { file := file, span := imp.span, message := s!"unknown imported module `{imp.moduleName}`" }
      | layers =>
        match layers.find? (fun l => !Layer.canImport m.layer l) with
        | some l => .error (layerViolation l)
        | none => checkModuleImports allModules file m (imp.aliasName :: seenAliases) rest

def checkAllImports (allModules : List (String × Module)) : List (String × Module) -> Except ModuleError Unit
  | [] => .ok ()
  | (file, m) :: rest => do
    checkModuleImports allModules file m [] m.imports
    checkAllImports allModules rest

/-- `m` can be compiled once the module behind each import is sorted. A compiler-implemented module
    needs no sorting unless it has a library file here, and that file may use the compiler's half. -/
def importReady (allNames doneNames : List String) (m : Module) (imp : ImportDecl) : Bool :=
  doneNames.contains imp.moduleName ||
    ((findBuiltinModule? imp.moduleName).isSome &&
      (imp.moduleName == m.name || !allNames.contains imp.moduleName))

def kahnSortLoop (allNames : List String) (fuel : Nat) (remaining sorted : List (String × Module)) (doneNames : List String) :
    Except ModuleError (List (String × Module)) :=
  match fuel with
  | 0 =>
    match remaining with
    | [] => .ok sorted
    | (file, m) :: _ =>
      .error { file := file, span := m.span, message := s!"cyclic module import detected involving `{m.name}`" }
  | fuel' + 1 =>
    match remaining with
    | [] => .ok sorted
    | _ :: _ =>
      let (ready, waiting) :=
        remaining.partition fun (_, m) =>
          m.imports.all (importReady allNames doneNames m)
      match ready with
      | [] =>
        match waiting with
        | (file, m) :: _ =>
          .error { file := file, span := m.span, message := s!"cyclic module import detected involving `{m.name}`" }
        | [] => .ok sorted
      | _ :: _ =>
        kahnSortLoop allNames fuel' waiting (sorted ++ ready) (doneNames ++ ready.map (fun (_, m) => m.name))

/-- Source files cannot take the name of a compiler-implemented module, except as its library file. -/
def checkReservedNames : List (String × Module) -> Except ModuleError Unit
  | [] => .ok ()
  | (file, m) :: rest =>
    if (findBuiltinModule? m.name).any (fun b => !b.hasLibrary) then
      .error { file := file, span := m.span, message := s!"module name `{m.name}` is reserved for a compiler-implemented module" }
    else checkReservedNames rest

/-- Validate 4-layer boundaries, construct permissions, and acyclicity across a module set,
    returning `(filePath, Module)` pairs sorted in topological dependency order. -/
def validateAndSortModules (modules : List (String × Module)) :
    Except ModuleError (List (String × Module)) := do
  checkReservedNames modules
  checkNoDupAndConstructs [] modules
  checkAllImports modules modules
  kahnSortLoop (modules.map (fun (_, m) => m.name)) (modules.length + 1) modules [] []

end Xylem.Core
