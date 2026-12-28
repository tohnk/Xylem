namespace Xylem.Core

/-!
Pure, total Layer 1 parser for Xylem's minimal `xylem.toml` project manifest (SPEC.md Sections 5–7).
Supports:
  ```toml
  [package]
  name = "my_app"
  entry = "src/Main.xy"
  c_shims = ["c/shim.c"]
  c_flags = ["-O2"]
  link_flags = ["-lm"]

  [package.macos]
  c_shims = ["c/platform_macos.m"]
  c_flags = ["-fobjc-arc"]
  link_flags = ["-framework", "Cocoa", "-framework", "Metal"]

  [package.linux]
  c_shims = ["c/platform_linux.c"]
  c_flags = []
  link_flags = []

  [dependencies]
  platform = "../../libs/platform"

  [verify]
  no_traps_in_core = false
  ```
-/

structure ManifestError where
  line : Nat
  message : String
  deriving Repr, BEq

structure ProjectManifest where
  name : String := "xylem_project"
  entry : String := "src/Main.xy"
  cShims : List String := []
  cFlags : List String := []
  linkFlags : List String := []
  macosCShims : List String := []
  macosCFlags : List String := []
  macosLinkFlags : List String := []
  linuxCShims : List String := []
  linuxCFlags : List String := []
  linuxLinkFlags : List String := []
  dependencies : List (String × String) := []
  noTrapsInCore : Bool := false
  deriving Repr, BEq

/-- Convert a Xylem module name like `Std.HashMap` or `App.Core.Rules` to a relative `.xy` path
    (`Std/HashMap.xy`, `App/Core/Rules.xy`). -/
def moduleNameToRelPath (modName : String) : String :=
  String.intercalate "/" (modName.splitOn ".") ++ ".xy"

private def stripTomlComment (line : String) : String :=
  let rec go (inStr esc : Bool) (acc : List Char) : List Char -> String
    | [] => String.ofList acc.reverse
    | c :: rest =>
      if inStr then
        if esc then go true false (c :: acc) rest
        else if c == '\\' then go true true (c :: acc) rest
        else if c == '"' then go false false (c :: acc) rest
        else go true false (c :: acc) rest
      else
        if c == '#' then String.ofList acc.reverse
        else if c == '"' then go true false (c :: acc) rest
        else go false false (c :: acc) rest
  go false false [] line.toList

private def parseTomlString (lineNo : Nat) (raw : String) : Except ManifestError String :=
  let s := raw.trimAscii.toString
  match s.toList with
  | '"' :: rest =>
    let rec go (esc : Bool) (acc : List Char) : List Char -> Except ManifestError String
      | [] => .error { line := lineNo, message := "unterminated string literal in `xylem.toml`" }
      | c :: cs =>
        if esc then
          let decoded :=
            if c == 'n' then '\n'
            else if c == 'r' then '\r'
            else if c == 't' then '\t'
            else c
          go false (decoded :: acc) cs
        else if c == '\\' then go true acc cs
        else if c == '"' then
          if cs.all Char.isWhitespace then .ok (String.ofList acc.reverse)
          else .error { line := lineNo, message := "unexpected trailing characters after string literal in `xylem.toml`" }
        else go false (c :: acc) cs
    go false [] rest
  | _ => .error { line := lineNo, message := s!"expected quoted string in `xylem.toml`, got `{s}`" }

private def parseTomlBool (lineNo : Nat) (raw : String) : Except ManifestError Bool :=
  match raw.trimAscii.toString with
  | "true" => .ok true
  | "false" => .ok false
  | other => .error { line := lineNo, message := s!"expected `true` or `false` in `xylem.toml`, got `{other}`" }

private def splitTomlArrayItems (lineNo : Nat) (inner : String) : Except ManifestError (List String) :=
  let rec go (inStr esc : Bool) (cur : List Char) (acc : List String) : List Char -> Except ManifestError (List String)
    | [] =>
      if inStr then .error { line := lineNo, message := "unterminated string in array literal in `xylem.toml`" }
      else
        let item := (String.ofList cur.reverse).trimAscii.toString
        if item.isEmpty then .ok acc.reverse
        else .ok (item :: acc).reverse
    | c :: cs =>
      if inStr then
        if esc then go true false (c :: cur) acc cs
        else if c == '\\' then go true true (c :: cur) acc cs
        else if c == '"' then go false false (c :: cur) acc cs
        else go true false (c :: cur) acc cs
      else
        if c == '"' then go true false (c :: cur) acc cs
        else if c == ',' then
          let item := (String.ofList cur.reverse).trimAscii.toString
          if item.isEmpty then .error { line := lineNo, message := "empty item in array literal in `xylem.toml`" }
          else go false false [] (item :: acc) cs
        else go false false (c :: cur) acc cs
  go false false [] [] inner.toList

private def parseTomlStringArray (lineNo : Nat) (raw : String) : Except ManifestError (List String) := do
  let s := raw.trimAscii.toString
  if !s.startsWith "[" || !s.endsWith "]" then
    throw { line := lineNo, message := s!"expected `[...]` string array in `xylem.toml`, got `{s}`" }
  let inner := ((s.drop 1).dropEnd 1).toString.trimAscii.toString
  if inner.isEmpty then return []
  let items <- splitTomlArrayItems lineNo inner
  items.mapM (parseTomlString lineNo)

private def splitKeyVal (line : String) : Option (String × String) :=
  let rec go (acc : List Char) : List Char -> Option (String × String)
    | [] => none
    | '=' :: rest => some ((String.ofList acc.reverse).trimAscii.toString, (String.ofList rest).trimAscii.toString)
    | c :: rest => go (c :: acc) rest
  go [] line.toList

def parseManifest (src : String) : Except ManifestError ProjectManifest := do
  let lines := src.splitOn "\n"
  let mut curSection : String := ""
  let mut manifest : ProjectManifest := {}
  let mut sawName : Bool := false
  let mut lineNo : Nat := 0
  for rawLine in lines do
    lineNo := lineNo + 1
    let cleaned := (stripTomlComment rawLine).trimAscii.toString
    if cleaned.isEmpty then
      pure ()
    else if cleaned.startsWith "[" && cleaned.endsWith "]" then
      let secName := ((cleaned.drop 1).dropEnd 1).toString.trimAscii.toString
      if secName != "package" && secName != "package.macos" && secName != "package.linux"
          && secName != "dependencies" && secName != "verify" then
        throw { line := lineNo, message := s!"unknown section `[{secName}]` in `xylem.toml` (supported: `[package]`, `[package.macos]`, `[package.linux]`, `[dependencies]`, `[verify]`)" }
      curSection := secName
    else
      match splitKeyVal cleaned with
      | none =>
        throw { line := lineNo, message := s!"expected `key = value` or `[section]` in `xylem.toml`, got `{cleaned}`" }
      | some (k, v) =>
        match curSection, k with
        | "package", "name" =>
          let s <- parseTomlString lineNo v
          if s.isEmpty then
            throw { line := lineNo, message := "`[package].name` cannot be empty in `xylem.toml`" }
          sawName := true
          manifest := { manifest with name := s }
        | "package", "version" =>
          let _ <- parseTomlString lineNo v
          pure ()
        | "package", "entry" =>
          let s <- parseTomlString lineNo v
          manifest := { manifest with entry := s }
        | "package", "c_shims" =>
          let xs <- parseTomlStringArray lineNo v
          manifest := { manifest with cShims := xs }
        | "package", "c_flags" =>
          let xs <- parseTomlStringArray lineNo v
          manifest := { manifest with cFlags := xs }
        | "package", "link_flags" =>
          let xs <- parseTomlStringArray lineNo v
          manifest := { manifest with linkFlags := xs }
        | "package.macos", "c_shims" =>
          let xs <- parseTomlStringArray lineNo v
          manifest := { manifest with macosCShims := xs }
        | "package.macos", "c_flags" =>
          let xs <- parseTomlStringArray lineNo v
          manifest := { manifest with macosCFlags := xs }
        | "package.macos", "link_flags" =>
          let xs <- parseTomlStringArray lineNo v
          manifest := { manifest with macosLinkFlags := xs }
        | "package.linux", "c_shims" =>
          let xs <- parseTomlStringArray lineNo v
          manifest := { manifest with linuxCShims := xs }
        | "package.linux", "c_flags" =>
          let xs <- parseTomlStringArray lineNo v
          manifest := { manifest with linuxCFlags := xs }
        | "package.linux", "link_flags" =>
          let xs <- parseTomlStringArray lineNo v
          manifest := { manifest with linuxLinkFlags := xs }
        | "dependencies", depName =>
          if depName.isEmpty then
            throw { line := lineNo, message := "empty dependency name in `[dependencies]` of `xylem.toml`" }
          if manifest.dependencies.any (fun (n, _) => n == depName) then
            throw { line := lineNo, message := s!"duplicate dependency `{depName}` in `[dependencies]` of `xylem.toml`" }
          let depPath <- parseTomlString lineNo v
          if depPath.isEmpty then
            throw { line := lineNo, message := s!"empty path for dependency `{depName}` in `xylem.toml`" }
          manifest := { manifest with dependencies := manifest.dependencies ++ [(depName, depPath)] }
        | "verify", "no_traps_in_core" =>
          let b <- parseTomlBool lineNo v
          manifest := { manifest with noTrapsInCore := b }
        | "", _ =>
          throw { line := lineNo, message := s!"key `{k}` must appear inside a `[package]`, `[dependencies]`, or `[verify]` section in `xylem.toml`" }
        | sec, key =>
          throw { line := lineNo, message := s!"unknown key `{key}` in `[{sec}]` of `xylem.toml`" }
  if !sawName then
    throw { line := 1, message := "missing required `name` under `[package]` in `xylem.toml`" }
  return manifest

end Xylem.Core
