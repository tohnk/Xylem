import Xylem.Core.Parser
import Xylem.Core.TypeCheck

namespace Xylem.Core

/-!
Implicit imports for prelude extensions (`BuiltinModules.preludeExtensions`) and for the library
files of compiler-implemented modules.

`Array.push` is compiler-implemented and `Array.map` is ordinary Xylem code in `std/Std/Array.xy`,
but both are spelled `Array.*`. When a module mentions an extension function and has not imported
the extension itself, `parseModule` adds `import Std.Array` for it. Modules that use only
compiler-implemented functions get no extra import, so nothing else is loaded or checked.

`std/Std/SlotMap.xy` adds functions to the compiler-implemented `Std.SlotMap`. Inside that file, the
compiler's half of the module is in scope as if imported.
-/

/-- First use of each extension namespace through a function the compiler does not implement. -/
private def extensionUses : List Token -> List (String × Span) -> List (String × Span)
  | nsTok :: dotTok :: memTok :: rest, acc =>
    let acc' :=
      match nsTok.kind, dotTok.kind, memTok.kind with
      | .upperIdent ns, .dot, .lowerIdent member =>
        let isDerived := member == "compare" || member == "debug" -- `Maybe.compare` comes from `deriving`
        if isDerived || acc.any (fun (n, _) => n == ns) || (lookupBuiltin? ns member).isSome then acc
        else acc ++ [(ns, Span.merge nsTok.span memTok.span)]
      | _, _, _ => acc
    extensionUses (dotTok :: memTok :: rest) acc'
  | _, acc => acc

/-- Add the implicit imports a module needs. An extension never imports itself, and a module only
    receives extensions its layer may import, so `File.readText` in `core` stays a clear error. -/
def addImplicitImports (toks : List Token) (m : Module) : Module :=
  let implicit := (extensionUses toks []).filterMap fun (ns, sp) =>
    match preludeExtensions.find? (fun (n, _, _) => n == ns) with
    | none => none
    | some (_, moduleName, layer) =>
      if m.name == moduleName || !Layer.canImport m.layer layer || m.imports.any (fun i => i.aliasName == ns) then none
      else some { moduleName := moduleName, aliasName := ns, exposingItems := [], span := sp : ImportDecl }
  let ownBuiltins := ((findBuiltinModule? m.name).filter (·.hasLibrary)).toList.map fun b =>
    { moduleName := b.moduleName, aliasName := b.ns, span := m.span
    , exposingItems := b.types.map (fun (n, isOpen) =>
        { name := n, kind := if isOpen then .openType else .opaqueType, span := m.span }) : ImportDecl }
  { m with imports := ownBuiltins ++ m.imports ++ implicit }

/-- Parse a source file as part of a program: `parse` plus implicit prelude imports. -/
def parseModule (source : String) : Except ParseError Module :=
  match lex source with
  | .error e => .error { span := e.span, message := e.message }
  | .ok toks => (parseTokens toks).map (addImplicitImports toks)

end Xylem.Core
