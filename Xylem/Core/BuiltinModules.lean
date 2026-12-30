import Xylem.Core.Layer

namespace Xylem.Core

/-!
Registry of compiler-implemented namespaces and which of them need an `import`.

- **Always in scope:** primitives, `String`/`StrSlice`/`Array`/`Slice`/`Box`, `Ord`/`Hash`,
  `Maybe`/`Result`/`Ordering`/`IoError`, and `Console`/`File`/`FileStat`.
- **Import required (`BuiltinModule`):** heap containers, parallelism, concurrency, and OS services.
  `import Std.Channel` is resolved here rather than on disk, so their type names, constructors, and
  namespaces stay free for user code until a module imports them. A module with `hasLibrary` also has
  an `.xy` file of the same name (`std/Std/SlotMap.xy`) whose functions join the compiler's:
  one import gives both `SlotMap.get` and `SlotMap.fold`.
- **Prelude extensions:** ordinary `.xy` modules whose functions share a namespace with an
  always-in-scope type (`Array.map` next to `Array.push`), imported implicitly on first use.
-/

structure BuiltinModule where
  moduleName : String
  /-- Namespace key used by `lookupBuiltin?` (`Channel` for `Channel.send`). -/
  ns : String
  layer : Layer
  /-- Surface type names this module provides, with whether constructors are visible (`T(..)`). -/
  types : List (String × Bool) := []
  /-- Also has library functions in an `.xy` file of the same name. -/
  hasLibrary : Bool := false
  deriving Repr

def builtinModules : List BuiltinModule :=
  [ { moduleName := "Std.Arena", ns := "Arena", layer := .core, types := [("Arena", false), ("ArenaId", false)]
    , hasLibrary := true }
  , { moduleName := "Std.SlotMap", ns := "SlotMap", layer := .core, types := [("SlotMap", false), ("SlotId", false)]
    , hasLibrary := true }
  , { moduleName := "Std.CompactSlotMap", ns := "CompactSlotMap", layer := .core
    , types := [("CompactSlotMap", false), ("CompactSlotId", false)], hasLibrary := true }
  , { moduleName := "Std.SecondaryMap", ns := "SecondaryMap", layer := .core, types := [("SecondaryMap", false)] }
  , { moduleName := "Std.CompactSecondaryMap", ns := "CompactSecondaryMap", layer := .core
    , types := [("CompactSecondaryMap", false)] }
  , { moduleName := "Std.GcArena", ns := "GcArena", layer := .core, types := [("GcArena", false), ("GcId", false)]
    , hasLibrary := true }
  , { moduleName := "Std.Par", ns := "Par", layer := .core }
  , { moduleName := "Std.Task", ns := "Task", layer := .shell, types := [("Scope", false)] }
  , { moduleName := "Std.Channel", ns := "Channel", layer := .shell
    , types := [("Sender", false), ("Receiver", false), ("TryRecv", true), ("RecvTimeout", true), ("Select2", true)] }
  , { moduleName := "Std.Oneshot", ns := "Oneshot", layer := .shell, types := [("Reply", false), ("Awaiter", false)] }
  , { moduleName := "Std.ReqChannel", ns := "ReqChannel", layer := .shell
    , types := [("ReqSender", false), ("ReqReceiver", false)] }
  , { moduleName := "Std.Cancel", ns := "Cancel", layer := .shell
    , types := [("CancelTrigger", false), ("CancelToken", false)] }
  , { moduleName := "Std.Trap", ns := "Trap", layer := .shell, types := [("TrapError", true)] }
  , { moduleName := "Std.CrashSnapshot", ns := "CrashSnapshot", layer := .shell, types := [("CrashSnapshot", false)] }
  , { moduleName := "Std.Process", ns := "Process", layer := .shell, types := [("Child", false)] }
  , { moduleName := "Std.Dir", ns := "Dir", layer := .shell }
  , { moduleName := "Std.Env", ns := "Env", layer := .shell }
  , { moduleName := "Std.Time", ns := "Time", layer := .shell }
  , { moduleName := "Std.Signal", ns := "Signal", layer := .shell }
  , { moduleName := "Std.Os", ns := "Os", layer := .shell }
  ]

def findBuiltinModule? (moduleName : String) : Option BuiltinModule :=
  builtinModules.find? (fun b => b.moduleName == moduleName)

/-- The import-gated module that provides surface type `tyName`, if any. -/
def builtinModuleOfType? (tyName : String) : Option BuiltinModule :=
  builtinModules.find? (fun b => b.types.any (fun (n, _) => n == tyName))

/-- The import-gated module owning namespace `ns` (`Channel`), or the namespace of one of its types
    (`SlotId` for `SlotId.compare`). -/
def builtinModuleOfNamespace? (ns : String) : Option BuiltinModule :=
  match builtinModules.find? (fun b => b.ns == ns) with
  | some b => some b
  | none => builtinModuleOfType? ns

/-- Types that every module sees without an import and that user code cannot redefine. -/
def alwaysInScopeTypeNames : List String :=
  ["Int", "Int32", "UInt32", "UInt64", "Byte", "Float", "Float32", "Vec2", "Vec3", "Vec4",
   "Bool", "Char", "String", "StrSlice", "Array", "Slice", "Box", "Unit",
   "Console", "File", "FileStat", "Ordering", "Maybe", "Result", "IoError"]

/-- Namespaces that every module sees without an import and that import aliases cannot shadow. -/
def alwaysInScopeNamespaces : List String :=
  alwaysInScopeTypeNames ++ ["Ord", "Hash"]

/-- Every namespace that built-in functions can be called through, imported or not. -/
def builtinNamespaceNames : List String :=
  alwaysInScopeNamespaces ++ builtinModules.flatMap (fun b => b.ns :: b.types.map Prod.fst)

/-- `.xy` modules that extend an always-in-scope namespace, with the layer each one lives in. -/
def preludeExtensions : List (String × String × Layer) := -- `(namespace, moduleName, layer)`
  [ ("Array", "Std.Array", .core), ("String", "Std.String", .core), ("StrSlice", "Std.StrSlice", .core)
  , ("Maybe", "Std.Maybe", .core), ("Result", "Std.Result", .core), ("Char", "Std.Char", .core)
  , ("Int", "Std.Int", .core), ("File", "Std.File", .shell) ]

def isPreludeExtension (moduleName aliasName : String) : Bool :=
  preludeExtensions.any (fun (ns, mn, _) => ns == aliasName && mn == moduleName)

/-- Canonical name of an import-gated type that is represented by a dedicated `InferTy` constructor.
    `%` cannot appear in a surface identifier, so user types can never collide with it. -/
def gatedPrimTypePrefix : String := "%"

end Xylem.Core
