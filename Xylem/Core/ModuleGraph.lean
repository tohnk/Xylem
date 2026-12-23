import Xylem.Core.Ast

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

private def isFfiSafeTy : TyExpr -> Bool
  | .con "Int" [] [] _ => true
  | .con "Byte" [] [] _ => true
  | .con "Float" [] [] _ => true
  | .con "Bool" [] [] _ => true
  | .con "Char" [] [] _ => true
  | .con "Unit" [] [] _ => true
  | .unit _ => true
  | .borrow _ (.con "String" [] [] _) _ => true
  | .paren inner _ => isFfiSafeTy inner
  | _ => false

private def checkFfiSignature (file : String) (fd : ForeignDecl) : Except ModuleError Unit := do
  let rec walk (t : TyExpr) : Except ModuleError Unit :=
    match t with
    | .arrow a b _ => do
      if !isFfiSafeTy a then
        throw { file := file, span := a.span, message := s!"`foreign` function `{fd.name}` parameter must be a primitive C-safe type (`Int`, `Byte`, `Float`, `Bool`, `Char`, `Unit`, or `&String`)" }
      walk b
    | .paren inner _ => walk inner
    | ret =>
      if !isFfiSafeTy ret then
        throw { file := file, span := ret.span, message := s!"`foreign` function `{fd.name}` return type must be a primitive C-safe type (`Int`, `Byte`, `Float`, `Bool`, `Char`, `Unit`)" }
      else
        -- Return type cannot be `&String` (no borrowed C pointer escaping without validation)
        match ret with
        | .borrow _ _ sp =>
          throw { file := file, span := sp, message := s!"`foreign` function `{fd.name}` cannot return a borrowed `&String` directly" }
        | _ => .ok ()
  walk fd.ty

private def checkLayerConstructs (file : String) (m : Module) : Except ModuleError Unit := do
  if m.layer == .ffi && !m.imports.isEmpty then
    match m.imports with
    | imp :: _ =>
      throw { file := file, span := imp.span, message := s!"`ffi` module `{m.name}` is a strict leaf layer and may not import `{imp.moduleName}`" }
    | [] => pure ()
  for d in m.decls do
    match d with
    | .foreignDecl fd =>
      if !m.layer.allowsForeign then
        throw { file := file, span := fd.span, message := s!"`foreign` declaration `{fd.name}` is only allowed in an `ffi` module (found in `{m.layer.name}` module `{m.name}`)" }
      checkFfiSignature file fd
    | .fn f =>
      if m.layer == .ffi then
        throw { file := file, span := f.span, message := s!"`ffi` module `{m.name}` may only contain `foreign` declarations (move `{f.name}` to `shell`/`pure`/`core`)" }
      if f.isPartial && !m.layer.allowsLinearIoAndPartial then
        throw { file := file, span := f.span, message := s!"`partial` function `{f.name}` is only allowed in a `shell` module (found in `{m.layer.name}` module `{m.name}`)" }
      if f.isPartial && f.decreases.isSome then
        throw { file := file, span := f.span, message := s!"`partial` function `{f.name}` cannot also carry a `decreases` termination measure" }
    | .sig s =>
      if m.layer == .ffi then
        throw { file := file, span := s.span, message := s!"`ffi` module `{m.name}` may only contain `foreign` declarations" }
    | .dataDecl dd =>
      if m.layer == .ffi then
        throw { file := file, span := dd.span, message := s!"`ffi` module `{m.name}` may only contain `foreign` declarations" }
    | .recordDecl rd =>
      if m.layer == .ffi then
        throw { file := file, span := rd.span, message := s!"`ffi` module `{m.name}` may only contain `foreign` declarations" }

/-- Validate 4-layer boundaries, construct permissions, and acyclicity across a module set,
    returning `(filePath, Module)` pairs sorted in topological dependency order. -/
def validateAndSortModules (modules : List (String × Module)) :
    Except ModuleError (List (String × Module)) := do
  -- 1. Check duplicate module names & per-layer constructs
  let mut seen : List String := []
  for (file, m) in modules do
    if seen.contains m.name then
      throw { file := file, span := m.span, message := s!"duplicate module `{m.name}`" }
    seen := m.name :: seen
    checkLayerConstructs file m

  let findMod (name : String) : Option (String × Module) :=
    modules.find? (fun (_, m) => m.name == name)

  -- 2. Validate every import exists & obeys Layer.canImport
  for (file, m) in modules do
    let mut seenAliases : List String := []
    for imp in m.imports do
      if seenAliases.contains imp.aliasName then
        throw { file := file, span := imp.span, message := s!"duplicate import alias `{imp.aliasName}` in module `{m.name}`" }
      seenAliases := imp.aliasName :: seenAliases
      match findMod imp.moduleName with
      | none =>
        throw { file := file, span := imp.span, message := s!"unknown imported module `{imp.moduleName}`" }
      | some (_, target) =>
        if !Layer.canImport m.layer target.layer then
          throw { file := file, span := imp.span, message := s!"layer violation: `{m.layer.name}` module `{m.name}` cannot import `{target.layer.name}` module `{target.name}`" }

  -- 3. Topological sort (Kahn-style iterative peeling, bounded by `modules.length + 1`)
  let mut remaining := modules
  let mut sorted : List (String × Module) := []
  let mut doneNames : List String := []
  for _ in List.range (modules.length + 1) do
    if !remaining.isEmpty then
      let (ready, waiting) :=
        remaining.partition fun (_, m) =>
          m.imports.all (fun imp => doneNames.contains imp.moduleName)
      if ready.isEmpty then
        match waiting with
        | (file, m) :: _ =>
          throw { file := file, span := m.span, message := s!"cyclic module import detected involving `{m.name}`" }
        | [] => pure ()
      else
        sorted := sorted ++ ready
        doneNames := doneNames ++ ready.map (fun (_, m) => m.name)
        remaining := waiting

  if !remaining.isEmpty then
    match remaining with
    | (file, m) :: _ =>
      throw { file := file, span := m.span, message := s!"cyclic module import detected involving `{m.name}`" }
    | [] => pure ()

  return sorted

end Xylem.Core
