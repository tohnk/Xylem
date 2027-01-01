import Xylem.Core.Ast
import Xylem.Core.BuiltinModules
import Xylem.Core.Int64
import Xylem.Core.Maranget
import Xylem.Core.ModuleGraph

namespace Xylem.Core

/-!
Rank-1 Hindley–Milner typechecker for Xylem v1 (Milestone 3).
Supports:
  - Multi-module resolution with opaque vs open type exports & unused-import checks
  - Built-in prelude (`Int`, `Byte`, `Float`, `Bool`, `Char`, `String`, `Array`, `Arena`,
    `Unit`, `Ordering`, `Maybe`, `Result`) + Layer 3 linear IO (`Console`, `File`)
  - `linear data`, `linear record`, `linear a` kinding (`Affine <: Linear`)
  - First-class read-only borrow types `&'a T` + 2-rule lifetime elision in signatures
  - Auto-deref field access & `case` pattern matching through `&'a T`
  - Explicit `copy expr` (borrows non-linear owned values or clones `&'a T`; forbids `linear`)
  - `foreign` C declarations (Layer 4 `ffi`) & `partial` functions (Layer 3 `shell`)
  - Maranget exhaustiveness, rigid skolem signature vars, `deriving (Eq, Ord)`, `_?` typed holes
-/

structure TypeError where
  file : String := "<input>"
  span : Span
  message : String
  deriving Repr, BEq

inductive InferTy where
  | tVar (id : Nat)
  | int
  | int32
  | uint32
  | uint64
  | byte
  | float
  | float32
  | vec2
  | vec3
  | vec4
  | bool
  | char
  | string
  | unit
  | console
  | file
  | array (elem : InferTy)
  | slice (lifetime : String) (elem : InferTy)
  | strSlice (lifetime : String)
  | box (elem : InferTy)
  | arena (elem : InferTy)
  | arenaId (elem : InferTy)
  | slotMap (elem : InferTy)
  | slotId (elem : InferTy)
  | compactSlotMap (elem : InferTy)
  | compactSlotId (elem : InferTy)
  | secondaryMap (keyElem : InferTy) (valElem : InferTy)
  | compactSecondaryMap (keyElem : InferTy) (valElem : InferTy)
  | gcArena (elem : InferTy)
  | gcId (elem : InferTy)
  | scope
  | sender (elem : InferTy)
  | receiver (elem : InferTy)
  | reply (elem : InferTy)
  | awaiter (elem : InferTy)
  | reqSender (req : InferTy) (resp : InferTy)
  | reqReceiver (req : InferTy) (resp : InferTy)
  | borrow (lifetime : String) (inner : InferTy)
  | tuple (elems : List InferTy)
  | con (name : String) (lifetimes : List String) (args : List InferTy)
  | fn (params : List InferTy) (ret : InferTy) (hrLts : List String := [])
  deriving Repr, BEq

abbrev Subst := List (Nat × InferTy)

def lookupSubst (id : Nat) : Subst -> Option InferTy
  | [] => none
  | (k, v) :: rest => if k == id then some v else lookupSubst id rest

def applySubstLoop (fuel : Nat) (s : Subst) (t : InferTy) : InferTy :=
  match fuel with
  | 0 => t
  | fuel' + 1 =>
    match t with
    | .tVar id =>
      match lookupSubst id s with
      | some t' => applySubstLoop fuel' s t'
      | none => .tVar id
    | .int => .int
    | .int32 => .int32
    | .uint32 => .uint32
    | .uint64 => .uint64
    | .byte => .byte
    | .float => .float
    | .float32 => .float32
    | .vec2 => .vec2
    | .vec3 => .vec3
    | .vec4 => .vec4
    | .bool => .bool
    | .char => .char
    | .string => .string
    | .unit => .unit
    | .console => .console
    | .file => .file
    | .array e => .array (applySubstLoop fuel' s e)
    | .slice lt e => .slice lt (applySubstLoop fuel' s e)
    | .strSlice lt => .strSlice lt
    | .box e => .box (applySubstLoop fuel' s e)
    | .arena e => .arena (applySubstLoop fuel' s e)
    | .arenaId e => .arenaId (applySubstLoop fuel' s e)
    | .slotMap e => .slotMap (applySubstLoop fuel' s e)
    | .slotId e => .slotId (applySubstLoop fuel' s e)
    | .compactSlotMap e => .compactSlotMap (applySubstLoop fuel' s e)
    | .compactSlotId e => .compactSlotId (applySubstLoop fuel' s e)
    | .secondaryMap k v => .secondaryMap (applySubstLoop fuel' s k) (applySubstLoop fuel' s v)
    | .compactSecondaryMap k v => .compactSecondaryMap (applySubstLoop fuel' s k) (applySubstLoop fuel' s v)
    | .gcArena e => .gcArena (applySubstLoop fuel' s e)
    | .gcId e => .gcId (applySubstLoop fuel' s e)
    | .scope => .scope
    | .sender e => .sender (applySubstLoop fuel' s e)
    | .receiver e => .receiver (applySubstLoop fuel' s e)
    | .reply e => .reply (applySubstLoop fuel' s e)
    | .awaiter e => .awaiter (applySubstLoop fuel' s e)
    | .reqSender q r => .reqSender (applySubstLoop fuel' s q) (applySubstLoop fuel' s r)
    | .reqReceiver q r => .reqReceiver (applySubstLoop fuel' s q) (applySubstLoop fuel' s r)
    | .borrow lt inner => .borrow lt (applySubstLoop fuel' s inner)
    | .tuple es => .tuple (es.map (applySubstLoop fuel' s))
    | .con n lts args => .con n lts (args.map (applySubstLoop fuel' s))
    | .fn ps ret hrLts => .fn (ps.map (applySubstLoop fuel' s)) (applySubstLoop fuel' s ret) hrLts

def applySubst (s : Subst) (t : InferTy) : InferTy :=
  applySubstLoop (s.length + 32) s t

private def renderCanonTypeName (n : String) : String :=
  let rec unescMod : List Char -> List Char -> List Char
    | [], acc => acc.reverse
    | '_' :: '_' :: rest, acc => unescMod rest ('_' :: acc)
    | '_' :: 'd' :: rest, acc => unescMod rest ('.' :: acc)
    | c :: rest, acc => unescMod rest (c :: acc)
  match n.splitOn "$" with
  | [mp, tn] => s!"{String.ofList (unescMod mp.toList [])}.{tn}"
  | _ => n

def InferTy.render : InferTy -> String :=
  let rec go (fuel : Nat) (t : InferTy) : String :=
    match fuel with
    | 0 => "..."
    | fuel' + 1 =>
      match t with
      | .tVar id => s!"?t{id}"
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
      | .array e => s!"Array {go fuel' e}"
      | .slice lt e =>
        let ltStr := if lt.startsWith "_elid" then "" else s!"'{lt} "
        s!"Slice {ltStr}{go fuel' e}"
      | .strSlice lt =>
        if lt.startsWith "_elid" then "StrSlice" else s!"StrSlice '{lt}"
      | .box e => s!"Box {go fuel' e}"
      | .arena e => s!"Arena {go fuel' e}"
      | .arenaId e => s!"ArenaId {go fuel' e}"
      | .slotMap e => s!"SlotMap {go fuel' e}"
      | .slotId e => s!"SlotId {go fuel' e}"
      | .compactSlotMap e => s!"CompactSlotMap {go fuel' e}"
      | .compactSlotId e => s!"CompactSlotId {go fuel' e}"
      | .secondaryMap k v => s!"SecondaryMap ({go fuel' k}) ({go fuel' v})"
      | .compactSecondaryMap k v => s!"CompactSecondaryMap ({go fuel' k}) ({go fuel' v})"
      | .gcArena e => s!"GcArena {go fuel' e}"
      | .gcId e => s!"GcId {go fuel' e}"
      | .scope => "Scope"
      | .sender e => s!"Sender {go fuel' e}"
      | .receiver e => s!"Receiver {go fuel' e}"
      | .reply e => s!"Reply {go fuel' e}"
      | .awaiter e => s!"Awaiter {go fuel' e}"
      | .reqSender q r => s!"ReqSender ({go fuel' q}) ({go fuel' r})"
      | .reqReceiver q r => s!"ReqReceiver ({go fuel' q}) ({go fuel' r})"
      | .borrow lt inner =>
        let ltStr := if lt.startsWith "_elid" then "" else s!"'{lt} "
        s!"&{ltStr}{go fuel' inner}"
      | .tuple es => "(" ++ String.intercalate ", " (es.map (go fuel')) ++ ")"
      | .con n [] [] => renderCanonTypeName n
      | .con n lts args =>
        let dispN := renderCanonTypeName n
        let ltParts := lts.map (fun l => s!"'{l}")
        let argParts := args.map fun a =>
          let s := go fuel' a
          match a with
          | .con _ _ (_ :: _) | .fn _ _ _ | .array _ | .slice _ _ | .strSlice _ | .box _ | .arena _
          | .arenaId _ | .slotMap _ | .slotId _ | .compactSlotMap _ | .compactSlotId _ | .secondaryMap _ _ | .compactSecondaryMap _ _ | .gcArena _ | .gcId _
          | .sender _ | .receiver _ | .reply _ | .awaiter _ | .reqSender _ _ | .reqReceiver _ _ => s!"({s})"
          | _ => s
        dispN ++ " " ++ String.intercalate " " (ltParts ++ argParts)
      | .fn ps ret hrLts =>
        let pStrs := ps.map fun p =>
          let s := go fuel' p
          match p with
          | .fn _ _ _ => s!"({s})"
          | _ => s
        let base := String.intercalate " -> " (pStrs ++ [go fuel' ret])
        let explicitHr := hrLts.filter (fun l => !l.startsWith "_elid")
        if explicitHr.isEmpty then base
        else "forall " ++ String.intercalate " " (explicitHr.map (fun l => s!"'{l}")) ++ ". " ++ base
  go 64

def occursInLoop (fuel : Nat) (id : Nat) (s : Subst) (t : InferTy) : Bool :=
  match fuel with
  | 0 => true
  | fuel' + 1 =>
    match applySubst s t with
    | .tVar id' => id == id'
    | .int | .int32 | .uint32 | .uint64 | .byte | .float | .float32 | .vec2 | .vec3 | .vec4
    | .bool | .char | .string | .strSlice _ | .unit | .console | .file | .scope => false
    | .array e | .slice _ e | .box e | .arena e | .arenaId e | .slotMap e | .slotId e | .compactSlotMap e | .compactSlotId e | .gcArena e | .gcId e
    | .sender e | .receiver e | .reply e | .awaiter e | .borrow _ e => occursInLoop fuel' id s e
    | .reqSender q r | .reqReceiver q r | .secondaryMap q r | .compactSecondaryMap q r => occursInLoop fuel' id s q || occursInLoop fuel' id s r
    | .tuple es => es.any (occursInLoop fuel' id s)
    | .con _ _ args => args.any (occursInLoop fuel' id s)
    | .fn ps ret _ => ps.any (occursInLoop fuel' id s) || occursInLoop fuel' id s ret

mutual
  def unifyListLoop (fuel' : Nat) (rigidVars : List Nat) (sp : Span) :
      List (InferTy × InferTy) -> Subst -> Except TypeError Subst
    | [], s => .ok s
    | (x, y) :: rest, s =>
      match unifyLoop fuel' rigidVars sp x y s with
      | .error e => .error e
      | .ok s' => unifyListLoop fuel' rigidVars sp rest s'

  def unifyLoop (fuel : Nat) (rigidVars : List Nat) (sp : Span) (t1 t2 : InferTy) (s : Subst) :
      Except TypeError Subst :=
    match fuel with
    | 0 => .error { span := sp, message := "type unification depth limit exceeded" }
    | fuel' + 1 =>
      let a := applySubst s t1
      let b := applySubst s t2
      match a, b with
      | .int, .int | .int32, .int32 | .uint32, .uint32 | .uint64, .uint64
      | .byte, .byte | .float, .float | .float32, .float32
      | .vec2, .vec2 | .vec3, .vec3 | .vec4, .vec4
      | .bool, .bool | .char, .char
      | .string, .string | .strSlice _, .strSlice _ | .unit, .unit | .console, .console | .file, .file | .scope, .scope =>
        .ok s
      | .tVar i, .tVar j =>
        if i == j then .ok s
        else if rigidVars.contains i && rigidVars.contains j then
          .error { span := sp, message := s!"type mismatch: distinct rigid type parameters `?t{i}` and `?t{j}` cannot be unified" }
        else if rigidVars.contains i then
          .ok ((j, .tVar i) :: s)
        else
          .ok ((i, .tVar j) :: s)
      | .tVar i, other =>
        if rigidVars.contains i then
          .error { span := sp, message := s!"type mismatch: rigid type parameter `?t{i}` cannot be unified with `{other.render}`" }
        else if occursInLoop (s.length + 32) i s other then
          .error { span := sp, message := s!"infinite type: `{a.render}` occurs in `{other.render}`" }
        else
          .ok ((i, other) :: s)
      | other, .tVar j =>
        if rigidVars.contains j then
          .error { span := sp, message := s!"type mismatch: expected `{other.render}`, got rigid type parameter `?t{j}`" }
        else if occursInLoop (s.length + 32) j s other then
          .error { span := sp, message := s!"infinite type: `{b.render}` occurs in `{other.render}`" }
        else
          .ok ((j, other) :: s)
      | .array e1, .array e2 => unifyLoop fuel' rigidVars sp e1 e2 s
      | .slice _ e1, .slice _ e2 => unifyLoop fuel' rigidVars sp e1 e2 s
      | .box e1, .box e2 => unifyLoop fuel' rigidVars sp e1 e2 s
      | .arena e1, .arena e2 => unifyLoop fuel' rigidVars sp e1 e2 s
      | .arenaId e1, .arenaId e2 => unifyLoop fuel' rigidVars sp e1 e2 s
      | .slotMap e1, .slotMap e2 => unifyLoop fuel' rigidVars sp e1 e2 s
      | .slotId e1, .slotId e2 => unifyLoop fuel' rigidVars sp e1 e2 s
      | .compactSlotMap e1, .compactSlotMap e2 => unifyLoop fuel' rigidVars sp e1 e2 s
      | .compactSlotId e1, .compactSlotId e2 => unifyLoop fuel' rigidVars sp e1 e2 s
      | .secondaryMap k1 v1, .secondaryMap k2 v2 =>
        unifyListLoop fuel' rigidVars sp [(k1, k2), (v1, v2)] s
      | .compactSecondaryMap k1 v1, .compactSecondaryMap k2 v2 =>
        unifyListLoop fuel' rigidVars sp [(k1, k2), (v1, v2)] s
      | .gcArena e1, .gcArena e2 => unifyLoop fuel' rigidVars sp e1 e2 s
      | .gcId e1, .gcId e2 => unifyLoop fuel' rigidVars sp e1 e2 s
      | .sender e1, .sender e2 => unifyLoop fuel' rigidVars sp e1 e2 s
      | .receiver e1, .receiver e2 => unifyLoop fuel' rigidVars sp e1 e2 s
      | .reply e1, .reply e2 => unifyLoop fuel' rigidVars sp e1 e2 s
      | .awaiter e1, .awaiter e2 => unifyLoop fuel' rigidVars sp e1 e2 s
      | .reqSender q1 r1, .reqSender q2 r2 =>
        unifyListLoop fuel' rigidVars sp [(q1, q2), (r1, r2)] s
      | .reqReceiver q1 r1, .reqReceiver q2 r2 =>
        unifyListLoop fuel' rigidVars sp [(q1, q2), (r1, r2)] s
      | .borrow _ i1, .borrow _ i2 =>
        -- Lifetime relations are verified in `Ownership.lean`; HM unifies inner borrowed types covariantly.
        unifyLoop fuel' rigidVars sp i1 i2 s
      | .tuple es1, .tuple es2 =>
        if es1.length != es2.length then
          .error { span := sp, message := s!"tuple arity mismatch: expected `{a.render}`, got `{b.render}`" }
        else
          unifyListLoop fuel' rigidVars sp (es1.zip es2) s
      | .con n1 _ args1, .con n2 _ args2 =>
        if n1 != n2 || args1.length != args2.length then
          .error { span := sp, message := s!"type mismatch: expected `{a.render}`, got `{b.render}`" }
        else
          unifyListLoop fuel' rigidVars sp (args1.zip args2) s
      | .fn ps1 r1 _, .fn ps2 r2 _ =>
        if ps1.length != ps2.length then
          .error { span := sp, message := s!"function arity mismatch: expected `{a.render}` ({ps1.length} arg(s)), got `{b.render}` ({ps2.length} arg(s)); Xylem has no implicit partial application" }
        else
          match unifyListLoop fuel' rigidVars sp (ps1.zip ps2) s with
          | .error e => .error e
          | .ok s' => unifyLoop fuel' rigidVars sp r1 r2 s'
      | _, _ =>
        .error { span := sp, message := s!"type mismatch: expected `{a.render}`, got `{b.render}`" }
end

def unify (rigidVars : List Nat) (sp : Span) (t1 t2 : InferTy) (s : Subst) : Except TypeError Subst :=
  unifyLoop 128 rigidVars sp t1 t2 s

/-- Ownership kind classification for Xylem v1 types (SPEC.md Section 4). -/
inductive OwnershipKind where
  | copy
  | affine
  | linear
  deriving Repr, BEq, DecidableEq

structure CtorInfo where
  name : String
  tag : Nat
  typeName : String -- canonical name (`Mod$Type` or prelude `Maybe`)
  lifetimeParams : List String
  typeParams : List Nat
  fieldTys : List InferTy
  deriving Repr

structure AdtInfo where
  name : String -- canonical name (`Mod$Type` or prelude `Maybe`)
  displayName : String -- surface name (`Type`)
  isLinear : Bool
  lifetimeParams : List String
  typeParams : List Nat
  ctors : List CtorInfo
  hasEq : Bool
  hasOrd : Bool
  hasHash : Bool := false
  hasDebug : Bool := false
  isBuiltin : Bool
  isOpaqueExternal : Bool := false
  deriving Repr

structure RecordInfo where
  name : String -- canonical name (`Mod$Rec`)
  displayName : String -- surface name (`Rec`)
  isLinear : Bool
  lifetimeParams : List String
  typeParams : List Nat
  fields : List (String × InferTy)
  hasEq : Bool
  hasOrd : Bool
  hasHash : Bool := false
  hasDebug : Bool := false
  isOpaqueExternal : Bool := false
  deriving Repr

structure Scheme where
  quantVars : List Nat
  linearVars : List Nat -- subset of `quantVars` marked `linear a`
  eqVars : List Nat
  ordVars : List Nat := []
  hashVars : List Nat := []
  ty : InferTy
  isForeign : Bool := false
  cSymbol : String := ""
  deriving Repr

inductive BuiltinOp where
  | assertCond
  | intConst (w : IntWidth) (isMax : Bool)
  | intWrapAdd (w : IntWidth) | intWrapSub (w : IntWidth) | intWrapMul (w : IntWidth)
  | intBitAnd (w : IntWidth) | intBitOr (w : IntWidth) | intBitXor (w : IntWidth) | intBitNot (w : IntWidth)
  | intShl (w : IntWidth) | intLshr (w : IntWidth) | intAshr (w : IntWidth)
  | intRotl (w : IntWidth) | intRotr (w : IntWidth)
  | intCountOnes (w : IntWidth) | intLeadingZeros (w : IntWidth) | intTrailingZeros (w : IntWidth)
  | int32FromInt | int32ToInt | int32WrapFromInt | int32FromUInt32 | int32Quot | int32Rem | int32Compare
  | uint32FromInt | uint32ToInt | uint32WrapFromInt | uint32FromInt32 | uint32Compare
  | uint64FromInt | uint64ToInt | uint64WrapFromInt | uint64WrapToInt | uint64Compare
  | floatAbs | floatSqrt
  | floatCompare | floatFromInt | floatToFloat32 | floatToInt | floatToBits | floatFromBits
  | float32Abs | float32Sqrt
  | float32Compare | float32FromInt | float32FromFloat | float32ToFloat | float32ToInt | float32ToBits | float32FromBits
  | floatMathUn (isF32 : Bool) (op : FloatMathUnOp)
  | floatMathBin (isF32 : Bool) (op : FloatMathBinOp)
  | vecNew (dim : Nat) | vecScale (dim : Nat) | vecDot (dim : Nat) | vecLength (dim : Nat) | vec3Cross
  | byteFromInt | byteToInt | byteWrapFromInt | byteCompare
  | charFromInt | charToInt | charCompare
  | intQuot | intRem | intCompare
  | boolCompare | unitCompare
  -- Milestone 3 String / Array / Arena / Linear IO
  | stringLength | stringAppend | stringAppendSlice | stringPushChar | stringFromInt | stringFromFloat | stringFromBool | floatParse | stringCompare | stringByteAt | stringFromUtf8 | stringFromUtf8Lossy
  | stringAsSlice | stringSlice | stringTrySlice | stringAsBytes | stringToBytes
  | strSliceLen | strSliceByteAt | strSliceCharAt | strSliceSub | strSliceTrySub | strSliceToString | strSliceCompare | strSliceAsBytes | strSliceToBytes
  | arrayLength | arrayGet | arraySet | arrayPush | arrayPop | arrayReplace | arraySwap | arrayAppend | arrayAppendSlice | arrayReplicate
  | arrayAsSlice | arraySlice | arrayTrySlice
  | sliceLen | sliceGet | sliceTryGet | sliceSub | sliceTrySub | sliceToArray
  | boxNew | boxUnbox | boxGet
  | arenaNew | arenaAlloc | arenaGet | arenaTryGet | arenaNext | arenaLen | arenaIdIndex | arenaIdCompare
  | slotMapNew | slotMapInsert | slotMapGet | slotMapNext | slotMapSet | slotMapUpdate | slotMapRemove | slotMapLen | slotMapDrain | slotIdCompare
  | compactSlotMapNew | compactSlotMapInsert | compactSlotMapGet | compactSlotMapNext | compactSlotMapSet | compactSlotMapUpdate | compactSlotMapRemove | compactSlotMapLen | compactSlotMapDrain | compactSlotIdCompare
  | secMapNew | secMapSet | secMapGet | secMapRemove | secMapClear | secMapLen
  | compactSecMapNew | compactSecMapSet | compactSecMapGet | compactSecMapRemove | compactSecMapClear | compactSecMapLen
  | gcArenaNew | gcArenaAlloc | gcArenaGet | gcArenaTryGet | gcArenaSet | gcArenaLen | gcIdIndex | gcIdCompare | gcArenaCompact
  | ordCompare | hashHash
  | parJoin | parMap
  | consolePrint | consolePrintRaw | consoleEprint | consoleEprintRaw | consoleReadLine | consoleReadLineCancel
  | fileOpenWrite | fileOpenAppend | fileOpenRead | fileWrite | fileWriteBytes | fileReadAll | fileReadBytes | fileClose
  | fileExists | fileRemove | fileRename | fileSync | fileSize | fileReadChunk | fileChmod | fileLock | fileTryLock | fileUnlock | fileIsDir | fileStat | fileSeek | dirList | dirCreateAll | dirRemoveAll | dirCwd
  | processArgs | processRun | processRunCancel | processRunBytes
  | processSpawn | processWriteStdin | processCloseStdin | processReadStdout | processReadStderr | processKill | processWaitCancel | processClose
  | envGet | envAll | timeNowMs | timeMonotonicMs | timeMonotonicNs | timeSleepMs
  | taskScope | taskScopeWith | taskSpawn
  | chanNew | chanCloneSender | chanSend | chanCloseSender | chanRecv | chanTryRecv | chanRecvTimeout | chanSelect2 | chanSelect2Timeout | chanCloseReceiver
  | oneshotNew | oneshotSend | oneshotRecv
  | reqChanNew | reqChanCloneSender | reqChanCall | reqChanCloseSender | reqChanAccept | reqChanAcceptTimeout | reqChanCloseReceiver
  | cancelNew | cancelCloneToken | cancelTrigger | cancelCloseTrigger | cancelIsCancelled | cancelCloseToken
  | trapCatchPure | crashSnapOpen | crashSnapCommit | crashSnapClose
  | signalInstallInterrupt | signalWasInterrupted | signalClearInterrupt | osRandomBytes
  deriving Repr, BEq, DecidableEq

def BuiltinOp.requiresShellLayer : BuiltinOp -> Bool
  | .consolePrint | .consolePrintRaw | .consoleEprint | .consoleEprintRaw | .consoleReadLine | .consoleReadLineCancel
  | .fileOpenWrite | .fileOpenAppend | .fileOpenRead | .fileWrite | .fileWriteBytes | .fileReadAll | .fileReadBytes | .fileClose
  | .fileExists | .fileRemove | .fileRename | .fileSync | .fileSize | .fileReadChunk | .fileChmod | .fileLock | .fileTryLock | .fileUnlock | .fileIsDir | .fileStat | .fileSeek | .dirList | .dirCreateAll | .dirRemoveAll | .dirCwd
  | .processArgs | .processRun | .processRunCancel | .processRunBytes
  | .processSpawn | .processWriteStdin | .processCloseStdin | .processReadStdout | .processReadStderr | .processKill | .processWaitCancel | .processClose
  | .envGet | .envAll | .timeNowMs | .timeMonotonicMs | .timeMonotonicNs | .timeSleepMs
  | .taskScope | .taskScopeWith | .taskSpawn
  | .chanNew | .chanCloneSender | .chanSend | .chanCloseSender | .chanRecv | .chanTryRecv | .chanRecvTimeout | .chanSelect2 | .chanSelect2Timeout | .chanCloseReceiver
  | .oneshotNew | .oneshotSend | .oneshotRecv
  | .reqChanNew | .reqChanCloneSender | .reqChanCall | .reqChanCloseSender | .reqChanAccept | .reqChanAcceptTimeout | .reqChanCloseReceiver
  | .cancelNew | .cancelCloneToken | .cancelTrigger | .cancelCloseTrigger | .cancelIsCancelled | .cancelCloseToken
  | .trapCatchPure | .crashSnapOpen | .crashSnapCommit | .crashSnapClose
  | .signalInstallInterrupt | .signalWasInterrupted | .signalClearInterrupt | .osRandomBytes => true
  | _ => false

structure ResolvedFieldStep where
  recName : String
  recArgs : List InferTy
  fieldName : String
  fieldIdx : Nat
  fieldTy : InferTy
  deriving Repr

/-! Typed AST produced by Milestone 3 TypeCheck, checked by Ownership, and lowered by Lower. -/
mutual
  inductive TExpr where
    | intLit (val : Int) (span : Span)
    | int32Lit (val : Int) (span : Span)
    | uint32Lit (val : Nat) (span : Span)
    | uint64Lit (val : Nat) (span : Span)
    | byteLit (val : Nat) (span : Span)
    | floatLit (val : Float) (span : Span)
    | float32Lit (val : Float32) (span : Span)
    | boolLit (val : Bool) (span : Span)
    | charLit (val : Char) (span : Span)
    | stringLit (val : String) (span : Span)
    | unitLit (span : Span)
    | localVar (name : String) (ty : InferTy) (span : Span)
    | topRef (fnName : String) (instArgs : List InferTy) (ty : InferTy) (span : Span)
    | foreignRef (fnName : String) (cSymbol : String) (ty : InferTy) (span : Span)
    | builtinRef (op : BuiltinOp) (instArgs : List InferTy) (ty : InferTy) (span : Span)
    | derivedCompareRef (typeName : String) (instArgs : List InferTy) (ty : InferTy) (span : Span)
    | derivedDebugRef (typeName : String) (instArgs : List InferTy) (ty : InferTy) (span : Span)
    | ctorVal (ctorName : String) (typeName : String) (instArgs : List InferTy) (args : List TExpr) (ty : InferTy) (span : Span)
    | tupleLit (elems : List TExpr) (ty : InferTy) (span : Span)
    | arrayLit (elems : List TExpr) (elemTy : InferTy) (ty : InferTy) (span : Span)
    | recordLit (typeName : String) (instArgs : List InferTy) (fields : List (String × TExpr)) (ty : InferTy) (span : Span)
    | fieldAccess (target : TExpr) (viaBorrow : Bool) (recName : String) (recArgs : List InferTy) (fieldName : String) (fieldIdx : Nat) (ty : InferTy) (span : Span)
    | recordUpdate (base : TExpr) (recName : String) (recArgs : List InferTy) (updates : List (List ResolvedFieldStep × TExpr)) (ty : InferTy) (span : Span)
    | borrow (target : TExpr) (ty : InferTy) (span : Span)
    | copyExpr (target : TExpr) (srcIsBorrow : Bool) (ty : InferTy) (span : Span)
    | lambda (params : List (TPat × InferTy)) (body : TExpr) (ty : InferTy) (span : Span)
    | call (callee : TExpr) (args : List TExpr) (retTy : InferTy) (span : Span)
    | unary (op : UnOp) (arg : TExpr) (ty : InferTy) (span : Span)
    | binary (op : BinOp) (lhs : TExpr) (rhs : TExpr) (operandTy : InferTy) (resTy : InferTy) (span : Span)
    | letIn (binds : List TLetBind) (body : TExpr) (ty : InferTy) (span : Span)
    | caseOf (scrut : TExpr) (scrutTy : InferTy) (viaBorrow : Bool) (arms : List TCaseArm) (ty : InferTy) (span : Span)
    | caseGuards (guards : List TGuardBranch) (ty : InferTy) (span : Span)
    deriving Repr

  inductive TPat where
    | wild (ty : InferTy) (span : Span)
    | var (name : String) (ty : InferTy) (span : Span)
    | boolLit (val : Bool) (span : Span)
    | intLit (val : Int) (span : Span)
    | fixedIntLit (width : IntWidth) (val : Int) (span : Span)
    | charLit (val : Char) (span : Span)
    | unitLit (span : Span)
    | tuple (elems : List TPat) (ty : InferTy) (span : Span)
    | ctor (ctorName : String) (typeName : String) (instArgs : List InferTy) (args : List TPat) (ty : InferTy) (span : Span)
    | record (typeName : String) (instArgs : List InferTy) (fields : List (String × Nat × TPat)) (omittedIndices : List Nat) (ty : InferTy) (span : Span)
    deriving Repr

  structure TLetBind where
    pat : TPat
    patTy : InferTy
    rhs : TExpr
    deriving Repr

  structure TGuardBranch where
    cond : Option TExpr
    body : TExpr
    deriving Repr

  structure TCaseArm where
    pat : TPat
    guards : List TGuardBranch
    body : Option TExpr
    deriving Repr
end

structure TFn where
  name : String -- canonical name (`main` for entry module's `main`, else `Mod$fn`)
  displayName : String
  isPartial : Bool := false
  quantVars : List Nat
  linearVars : List Nat
  eqVars : List Nat
  ordVars : List Nat := []
  hashVars : List Nat := []
  params : List (TPat × InferTy)
  retTy : InferTy
  decreases : Option TExpr := none
  body : TExpr
  span : Span
  deriving Repr

structure TForeignFn where
  name : String
  cSymbol : String
  paramTys : List InferTy
  retTy : InferTy
  span : Span
  deriving Repr

structure TModule where
  file : String
  layer : Layer
  name : String
  exports : List ExportItem
  adts : List AdtInfo
  records : List RecordInfo
  functions : List TFn
  foreigns : List TForeignFn
  subst : Subst
  /-- Canonical names of functions that create containers, including imported ones. Filled in by
      `TModule.withContainerMakers` for HOL export; empty before that. -/
  containerMakers : List String := []
  /-- HOL export assumes nothing about functions this module is handed, not even that two equal calls
      agree. Set for the second trap check in `analyzeTrapSafety`. -/
  unknownCallbacks : Bool := false
  deriving Repr

/-- Exported public interface of a typechecked module for downstream importers. -/
structure ModuleInterface where
  name : String
  layer : Layer
  exports : List ExportItem
  adts : List AdtInfo
  records : List RecordInfo
  transitiveAdts : List AdtInfo := []
  transitiveRecords : List RecordInfo := []
  fnSchemes : List (String × String × Scheme) -- `(surfaceName, canonicalName, scheme)`
  deriving Repr

private def isIgnoredName (name : String) : Bool :=
  name.startsWith "_"

/-- Single-pass simultaneous substitution of type variables (never chains into fresh replacements). -/
def substVars (mapping : List (Nat × InferTy)) (t : InferTy) : InferTy :=
  let rec go (fuel : Nat) (ty : InferTy) : InferTy :=
    match fuel with
    | 0 => ty
    | fuel' + 1 =>
      match ty with
      | .tVar id =>
        match mapping.find? (fun (k, _) => k == id) with
        | some (_, v) => v
        | none => .tVar id
      | .int => .int | .int32 => .int32 | .uint32 => .uint32 | .uint64 => .uint64
      | .byte => .byte | .float => .float | .float32 => .float32
      | .vec2 => .vec2 | .vec3 => .vec3 | .vec4 => .vec4 | .bool => .bool
      | .char => .char | .string => .string | .unit => .unit
      | .console => .console | .file => .file | .scope => .scope
      | .array e => .array (go fuel' e)
      | .slice lt e => .slice lt (go fuel' e)
      | .strSlice lt => .strSlice lt
      | .box e => .box (go fuel' e)
      | .arena e => .arena (go fuel' e)
      | .arenaId e => .arenaId (go fuel' e)
      | .slotMap e => .slotMap (go fuel' e)
      | .slotId e => .slotId (go fuel' e)
      | .compactSlotMap e => .compactSlotMap (go fuel' e)
      | .compactSlotId e => .compactSlotId (go fuel' e)
      | .secondaryMap k v => .secondaryMap (go fuel' k) (go fuel' v)
      | .compactSecondaryMap k v => .compactSecondaryMap (go fuel' k) (go fuel' v)
      | .gcArena e => .gcArena (go fuel' e)
      | .gcId e => .gcId (go fuel' e)
      | .sender e => .sender (go fuel' e)
      | .receiver e => .receiver (go fuel' e)
      | .reply e => .reply (go fuel' e)
      | .awaiter e => .awaiter (go fuel' e)
      | .reqSender q r => .reqSender (go fuel' q) (go fuel' r)
      | .reqReceiver q r => .reqReceiver (go fuel' q) (go fuel' r)
      | .borrow lt inner => .borrow lt (go fuel' inner)
      | .tuple es => .tuple (es.map (go fuel'))
      | .con n lts args => .con n lts (args.map (go fuel'))
      | .fn ps ret hrLts => .fn (ps.map (go fuel')) (go fuel' ret) hrLts
  go 64 t

structure TypeEnv where
  adts : List AdtInfo
  records : List RecordInfo

def TypeEnv.findAdt (env : TypeEnv) (name : String) : Option AdtInfo :=
  env.adts.find? (fun a => a.name == name)

def TypeEnv.findAdtBySurface (env : TypeEnv) (name : String) : Option AdtInfo :=
  env.adts.find? (fun a => a.displayName == name || a.name == name)

def TypeEnv.findRecord (env : TypeEnv) (name : String) : Option RecordInfo :=
  env.records.find? (fun r => r.name == name)

def TypeEnv.findRecordBySurface (env : TypeEnv) (name : String) : Option RecordInfo :=
  env.records.find? (fun r => r.displayName == name || r.name == name)

def TypeEnv.findCtor (env : TypeEnv) (ctorName : String) : Option (AdtInfo × CtorInfo) :=
  env.adts.findSome? fun a =>
    match a.ctors.find? (fun c => c.name == ctorName) with
    | some ci => some (a, ci)
    | none => none

/-- Classify a resolved type as `.copy`, `.affine`, or `.linear` (SPEC.md Section 4.3 & 4.5).
    Tracks visited ADTs for recursion and fails CLOSED to `.linear` on fuel exhaustion so a
    deeply nested linear type can NEVER be silently downgraded to `.affine`! -/
def classifyOwnership (tenv : TypeEnv) (linearVars : List Nat) (s : Subst) (t : InferTy) :
    OwnershipKind :=
  let rec go (fuel : Nat) (visited : List String) (ty : InferTy) : OwnershipKind :=
    match fuel with
    | 0 => .linear
    | fuel' + 1 =>
      match applySubst s ty with
      | .int | .int32 | .uint32 | .uint64 | .byte | .float | .float32
      | .vec2 | .vec3 | .vec4 | .bool | .char | .unit | .borrow _ _
      | .slice _ _ | .strSlice _
      | .arenaId _ | .slotId _ | .compactSlotId _ | .gcId _ => .copy
      | .console | .file | .scope
      | .sender _ | .receiver _ | .reply _ | .awaiter _ | .reqSender _ _ | .reqReceiver _ _ => .linear
      | .string => .affine
      | .array e | .box e | .arena e | .slotMap e | .compactSlotMap e | .gcArena e =>
        match go fuel' visited e with
        | .linear => .linear
        | _ => .affine
      | .secondaryMap _ v | .compactSecondaryMap _ v =>
        match go fuel' visited v with
        | .linear => .linear
        | _ => .affine
      | .tVar id =>
        if linearVars.contains id then .linear else .affine
      | .fn _ _ _ => .affine
      | .tuple es =>
        let ks := es.map (go fuel' visited)
        if ks.contains .linear then .linear
        else .affine -- Tuples are heap-allocated multi-field structs and require explicit `copy` in v1 (SPEC.md Section 4.3)!
      | .con name _ args =>
        let argKs := args.map (go fuel' visited)
        match tenv.findAdt name with
        | some adt =>
          if adt.isLinear || argKs.contains .linear then .linear
          else if adt.ctors.all (fun c => c.fieldTys.isEmpty) then .copy
          else if visited.contains name then .affine
          else
            match adt.ctors with
            | [single] =>
              match single.fieldTys with
              | [innerF] =>
                let mapping := adt.typeParams.zip args
                let instInner := substVars mapping innerF
                go fuel' (name :: visited) instInner
              | _ => .affine
            | _ => .affine
        | none =>
          match tenv.findRecord name with
          | some rinfo =>
            if rinfo.isLinear || argKs.contains .linear then .linear
            else .affine -- All records require explicit `copy` in v1 (SPEC.md Section 4.3)!
          | none => .linear
  go 128 [] t

def preludeTypeEnv : TypeEnv :=
  let ordering : AdtInfo :=
    { name := "Ordering", displayName := "Ordering", isLinear := false
    , lifetimeParams := [], typeParams := []
    , ctors :=
      [ { name := "LT", tag := 0, typeName := "Ordering", lifetimeParams := [], typeParams := [], fieldTys := [] }
      , { name := "EQ", tag := 1, typeName := "Ordering", lifetimeParams := [], typeParams := [], fieldTys := [] }
      , { name := "GT", tag := 2, typeName := "Ordering", lifetimeParams := [], typeParams := [], fieldTys := [] }
      ]
    , hasEq := true, hasOrd := true, hasHash := true, hasDebug := true, isBuiltin := true
    }
  let maybe : AdtInfo :=
    { name := "Maybe", displayName := "Maybe", isLinear := false
    , lifetimeParams := [], typeParams := [0]
    , ctors :=
      [ { name := "Nothing", tag := 0, typeName := "Maybe", lifetimeParams := [], typeParams := [0], fieldTys := [] }
      , { name := "Just", tag := 1, typeName := "Maybe", lifetimeParams := [], typeParams := [0], fieldTys := [.tVar 0] }
      ]
    , hasEq := true, hasOrd := true, hasHash := true, hasDebug := true, isBuiltin := true
    }
  let result : AdtInfo :=
    { name := "Result", displayName := "Result", isLinear := false
    , lifetimeParams := [], typeParams := [0, 1]
    , ctors :=
      [ { name := "Err", tag := 0, typeName := "Result", lifetimeParams := [], typeParams := [0, 1], fieldTys := [.tVar 0] }
      , { name := "Ok", tag := 1, typeName := "Result", lifetimeParams := [], typeParams := [0, 1], fieldTys := [.tVar 1] }
      ]
    , hasEq := true, hasOrd := true, hasHash := true, hasDebug := true, isBuiltin := true
    }
  let ioError : AdtInfo :=
    { name := "IoError", displayName := "IoError", isLinear := false
    , lifetimeParams := [], typeParams := []
    , ctors :=
      [ { name := "Eof", tag := 0, typeName := "IoError", lifetimeParams := [], typeParams := [], fieldTys := [] }
      , { name := "InvalidUtf8", tag := 1, typeName := "IoError", lifetimeParams := [], typeParams := [], fieldTys := [.int] }
      , { name := "NotFound", tag := 2, typeName := "IoError", lifetimeParams := [], typeParams := [], fieldTys := [] }
      , { name := "PermissionDenied", tag := 3, typeName := "IoError", lifetimeParams := [], typeParams := [], fieldTys := [] }
      , { name := "OsError", tag := 4, typeName := "IoError", lifetimeParams := [], typeParams := [], fieldTys := [.int] }
      , { name := "TimedOut", tag := 5, typeName := "IoError", lifetimeParams := [], typeParams := [], fieldTys := [] }
      , { name := "Cancelled", tag := 6, typeName := "IoError", lifetimeParams := [], typeParams := [], fieldTys := [] }
      ]
    , hasEq := true, hasOrd := true, hasHash := true, hasDebug := true, isBuiltin := true
    }
  let tryRecv : AdtInfo :=
    { name := "TryRecv", displayName := "TryRecv", isLinear := false
    , lifetimeParams := [], typeParams := [0]
    , ctors :=
      [ { name := "TryOk", tag := 0, typeName := "TryRecv", lifetimeParams := [], typeParams := [0], fieldTys := [.tVar 0] }
      , { name := "TryEmpty", tag := 1, typeName := "TryRecv", lifetimeParams := [], typeParams := [0], fieldTys := [] }
      , { name := "TryClosed", tag := 2, typeName := "TryRecv", lifetimeParams := [], typeParams := [0], fieldTys := [] }
      ]
    , hasEq := true, hasOrd := true, hasHash := true, hasDebug := true, isBuiltin := true
    }
  let recvTimeout : AdtInfo :=
    { name := "RecvTimeout", displayName := "RecvTimeout", isLinear := false
    , lifetimeParams := [], typeParams := [0]
    , ctors :=
      [ { name := "RecvOk", tag := 0, typeName := "RecvTimeout", lifetimeParams := [], typeParams := [0], fieldTys := [.tVar 0] }
      , { name := "RecvTimedOut", tag := 1, typeName := "RecvTimeout", lifetimeParams := [], typeParams := [0], fieldTys := [] }
      , { name := "RecvClosed", tag := 2, typeName := "RecvTimeout", lifetimeParams := [], typeParams := [0], fieldTys := [] }
      ]
    , hasEq := true, hasOrd := true, hasHash := true, hasDebug := true, isBuiltin := true
    }
  let select2 : AdtInfo :=
    { name := "Select2", displayName := "Select2", isLinear := false
    , lifetimeParams := [], typeParams := [0, 1]
    , ctors :=
      [ { name := "SelectFirst", tag := 0, typeName := "Select2", lifetimeParams := [], typeParams := [0, 1], fieldTys := [.tVar 0] }
      , { name := "SelectSecond", tag := 1, typeName := "Select2", lifetimeParams := [], typeParams := [0, 1], fieldTys := [.tVar 1] }
      , { name := "SelectFirstClosed", tag := 2, typeName := "Select2", lifetimeParams := [], typeParams := [0, 1], fieldTys := [] }
      , { name := "SelectSecondClosed", tag := 3, typeName := "Select2", lifetimeParams := [], typeParams := [0, 1], fieldTys := [] }
      , { name := "SelectBothClosed", tag := 4, typeName := "Select2", lifetimeParams := [], typeParams := [0, 1], fieldTys := [] }
      , { name := "SelectTimedOut", tag := 5, typeName := "Select2", lifetimeParams := [], typeParams := [0, 1], fieldTys := [] }
      ]
    , hasEq := true, hasOrd := true, hasHash := true, hasDebug := true, isBuiltin := true
    }
  let cancelTrigger : AdtInfo :=
    { name := "CancelTrigger", displayName := "CancelTrigger", isLinear := true
    , lifetimeParams := [], typeParams := []
    , ctors :=
      [ { name := "$CancelTrigger", tag := 0, typeName := "CancelTrigger", lifetimeParams := [], typeParams := [], fieldTys := [.uint64] } ]
    , hasEq := false, hasOrd := false, hasHash := false, hasDebug := false, isBuiltin := true, isOpaqueExternal := true
    }
  let cancelToken : AdtInfo :=
    { name := "CancelToken", displayName := "CancelToken", isLinear := true
    , lifetimeParams := [], typeParams := []
    , ctors :=
      [ { name := "$CancelToken", tag := 0, typeName := "CancelToken", lifetimeParams := [], typeParams := [], fieldTys := [.uint64] } ]
    , hasEq := false, hasOrd := false, hasHash := false, hasDebug := false, isBuiltin := true, isOpaqueExternal := true
    }
  let trapError : AdtInfo :=
    { name := "TrapError", displayName := "TrapError", isLinear := false
    , lifetimeParams := [], typeParams := []
    , ctors :=
      [ { name := "TrapError", tag := 0, typeName := "TrapError", lifetimeParams := [], typeParams := [], fieldTys := [.string] } ]
    , hasEq := true, hasOrd := true, hasHash := true, hasDebug := true, isBuiltin := true
    }
  let crashSnapshot : AdtInfo :=
    { name := "CrashSnapshot", displayName := "CrashSnapshot", isLinear := true
    , lifetimeParams := [], typeParams := []
    , ctors :=
      [ { name := "$CrashSnapshot", tag := 0, typeName := "CrashSnapshot", lifetimeParams := [], typeParams := [], fieldTys := [.uint64] } ]
    , hasEq := false, hasOrd := false, hasHash := false, hasDebug := false, isBuiltin := true, isOpaqueExternal := true
    }
  let childAdt : AdtInfo :=
    { name := "Child", displayName := "Child", isLinear := true
    , lifetimeParams := [], typeParams := []
    , ctors :=
      [ { name := "$Child", tag := 0, typeName := "Child", lifetimeParams := [], typeParams := [], fieldTys := [.uint64] } ]
    , hasEq := false, hasOrd := false, hasHash := false, hasDebug := false, isBuiltin := true, isOpaqueExternal := true
    }
  let fileStatRec : RecordInfo :=
    { name := "FileStat", displayName := "FileStat", isLinear := false
    , lifetimeParams := [], typeParams := []
    , fields := [("isFile", .bool), ("isDir", .bool), ("isSymlink", .bool), ("size", .int), ("mtimeMs", .int)]
    , hasEq := true, hasOrd := false, hasHash := false, hasDebug := true
    }
  { adts := [ordering, maybe, result, ioError, tryRecv, recvTimeout, select2, cancelTrigger, cancelToken, trapError, crashSnapshot, childAdt], records := [fileStatRec] }

/-- Prelude ADTs whose constructors are visible without an import (`Ordering`, `Maybe`, `Result`, `IoError`). -/
private def alwaysInScopeAdts : List AdtInfo :=
  preludeTypeEnv.adts.filter (fun a => alwaysInScopeTypeNames.contains a.name)

def lookupBuiltin? (modName member : String) : Option (BuiltinOp × Scheme) :=
  let ordTy := InferTy.con "Ordering" [] []
  let ioErrTy := InferTy.con "IoError" [] []
  let maybeByte := InferTy.con "Maybe" [] [.byte]
  let maybeChar := InferTy.con "Maybe" [] [.char]
  let maybeInt := InferTy.con "Maybe" [] [.int]
  let maybeFloat := InferTy.con "Maybe" [] [.float]
  let maybeFloat32 := InferTy.con "Maybe" [] [.float32]
  let maybeStr := InferTy.con "Maybe" [] [.string]
  let maybeI32 := InferTy.con "Maybe" [] [.int32]
  let maybeU32 := InferTy.con "Maybe" [] [.uint32]
  let maybeU64 := InferTy.con "Maybe" [] [.uint64]
  let resIntStr := InferTy.con "Result" [] [.int, .string]
  let resIoStr := InferTy.con "Result" [] [ioErrTy, .string]
  let resIoMaybeStr := InferTy.con "Result" [] [ioErrTy, maybeStr]
  let resIoBytes := InferTy.con "Result" [] [ioErrTy, .array .byte]
  let resIoStrs := InferTy.con "Result" [] [ioErrTy, .array .string]
  let resIoProc := InferTy.con "Result" [] [ioErrTy, .tuple [.int, .string, .string]]
  let resIoFile := InferTy.con "Result" [] [ioErrTy, .file]
  let resIoUnit := InferTy.con "Result" [] [ioErrTy, .unit]
  let mono (t : InferTy) : Scheme := { quantVars := [], linearVars := [], eqVars := [], ty := t }
  match modName, member with
  | "Float", "abs" => some (.floatAbs, mono (.fn [.float] .float))
  | "Float", "sqrt" => some (.floatSqrt, mono (.fn [.float] .float))
  | "Float", "compare" => some (.floatCompare, mono (.fn [.borrow "_elid0" .float, .borrow "_elid1" .float] ordTy))
  | "Float", "fromInt" => some (.floatFromInt, mono (.fn [.int] .float))
  | "Float", "toFloat32" => some (.floatToFloat32, mono (.fn [.float] .float32))
  | "Float", "toInt" => some (.floatToInt, mono (.fn [.float] maybeInt))
  | "Float", "toBits" => some (.floatToBits, mono (.fn [.float] .uint64))
  | "Float", "fromBits" => some (.floatFromBits, mono (.fn [.uint64] maybeFloat))
  | "Float", "parse" => some (.floatParse, mono (.fn [.strSlice "_elid0"] maybeFloat))
  | "Float", "sin" => some (.floatMathUn false .sin, mono (.fn [.float] .float))
  | "Float", "cos" => some (.floatMathUn false .cos, mono (.fn [.float] .float))
  | "Float", "tan" => some (.floatMathUn false .tan, mono (.fn [.float] .float))
  | "Float", "asin" => some (.floatMathUn false .asin, mono (.fn [.float] .float))
  | "Float", "acos" => some (.floatMathUn false .acos, mono (.fn [.float] .float))
  | "Float", "floor" => some (.floatMathUn false .floor, mono (.fn [.float] .float))
  | "Float", "ceil" => some (.floatMathUn false .ceil, mono (.fn [.float] .float))
  | "Float", "round" => some (.floatMathUn false .round, mono (.fn [.float] .float))
  | "Float", "exp" => some (.floatMathUn false .exp, mono (.fn [.float] .float))
  | "Float", "log" => some (.floatMathUn false .log, mono (.fn [.float] .float))
  | "Float", "atan2" => some (.floatMathBin false .atan2, mono (.fn [.float, .float] .float))
  | "Float", "min" => some (.floatMathBin false .min, mono (.fn [.float, .float] .float))
  | "Float", "max" => some (.floatMathBin false .max, mono (.fn [.float, .float] .float))
  | "Float", "pow" => some (.floatMathBin false .pow, mono (.fn [.float, .float] .float))
  | "Float32", "abs" => some (.float32Abs, mono (.fn [.float32] .float32))
  | "Float32", "sqrt" => some (.float32Sqrt, mono (.fn [.float32] .float32))
  | "Float32", "compare" => some (.float32Compare, mono (.fn [.borrow "_elid0" .float32, .borrow "_elid1" .float32] ordTy))
  | "Float32", "fromInt" => some (.float32FromInt, mono (.fn [.int] .float32))
  | "Float32", "fromFloat" => some (.float32FromFloat, mono (.fn [.float] .float32))
  | "Float32", "toFloat" => some (.float32ToFloat, mono (.fn [.float32] .float))
  | "Float32", "toInt" => some (.float32ToInt, mono (.fn [.float32] maybeInt))
  | "Float32", "toBits" => some (.float32ToBits, mono (.fn [.float32] .uint32))
  | "Float32", "fromBits" => some (.float32FromBits, mono (.fn [.uint32] maybeFloat32))
  | "Float32", "sin" => some (.floatMathUn true .sin, mono (.fn [.float32] .float32))
  | "Float32", "cos" => some (.floatMathUn true .cos, mono (.fn [.float32] .float32))
  | "Float32", "tan" => some (.floatMathUn true .tan, mono (.fn [.float32] .float32))
  | "Float32", "asin" => some (.floatMathUn true .asin, mono (.fn [.float32] .float32))
  | "Float32", "acos" => some (.floatMathUn true .acos, mono (.fn [.float32] .float32))
  | "Float32", "floor" => some (.floatMathUn true .floor, mono (.fn [.float32] .float32))
  | "Float32", "ceil" => some (.floatMathUn true .ceil, mono (.fn [.float32] .float32))
  | "Float32", "round" => some (.floatMathUn true .round, mono (.fn [.float32] .float32))
  | "Float32", "exp" => some (.floatMathUn true .exp, mono (.fn [.float32] .float32))
  | "Float32", "log" => some (.floatMathUn true .log, mono (.fn [.float32] .float32))
  | "Float32", "atan2" => some (.floatMathBin true .atan2, mono (.fn [.float32, .float32] .float32))
  | "Float32", "min" => some (.floatMathBin true .min, mono (.fn [.float32, .float32] .float32))
  | "Float32", "max" => some (.floatMathBin true .max, mono (.fn [.float32, .float32] .float32))
  | "Float32", "pow" => some (.floatMathBin true .pow, mono (.fn [.float32, .float32] .float32))
  | "Vec2", "new" => some (.vecNew 2, mono (.fn [.float32, .float32] .vec2))
  | "Vec2", "scale" => some (.vecScale 2, mono (.fn [.vec2, .float32] .vec2))
  | "Vec2", "dot" => some (.vecDot 2, mono (.fn [.vec2, .vec2] .float32))
  | "Vec2", "length" => some (.vecLength 2, mono (.fn [.vec2] .float32))
  | "Vec3", "new" => some (.vecNew 3, mono (.fn [.float32, .float32, .float32] .vec3))
  | "Vec3", "scale" => some (.vecScale 3, mono (.fn [.vec3, .float32] .vec3))
  | "Vec3", "dot" => some (.vecDot 3, mono (.fn [.vec3, .vec3] .float32))
  | "Vec3", "cross" => some (.vec3Cross, mono (.fn [.vec3, .vec3] .vec3))
  | "Vec3", "length" => some (.vecLength 3, mono (.fn [.vec3] .float32))
  | "Vec4", "new" => some (.vecNew 4, mono (.fn [.float32, .float32, .float32, .float32] .vec4))
  | "Vec4", "scale" => some (.vecScale 4, mono (.fn [.vec4, .float32] .vec4))
  | "Vec4", "dot" => some (.vecDot 4, mono (.fn [.vec4, .vec4] .float32))
  | "Vec4", "length" => some (.vecLength 4, mono (.fn [.vec4] .float32))
  | "Byte", "minValue" => some (.intConst .u8 false, mono .byte)
  | "Byte", "maxValue" => some (.intConst .u8 true, mono .byte)
  | "Byte", "fromInt" => some (.byteFromInt, mono (.fn [.int] maybeByte))
  | "Byte", "toInt" => some (.byteToInt, mono (.fn [.byte] .int))
  | "Byte", "wrappingFromInt" => some (.byteWrapFromInt, mono (.fn [.int] .byte))
  | "Byte", "wrappingAdd" => some (.intWrapAdd .u8, mono (.fn [.byte, .byte] .byte))
  | "Byte", "wrappingSub" => some (.intWrapSub .u8, mono (.fn [.byte, .byte] .byte))
  | "Byte", "wrappingMul" => some (.intWrapMul .u8, mono (.fn [.byte, .byte] .byte))
  | "Byte", "bitAnd" => some (.intBitAnd .u8, mono (.fn [.byte, .byte] .byte))
  | "Byte", "bitOr" => some (.intBitOr .u8, mono (.fn [.byte, .byte] .byte))
  | "Byte", "bitXor" => some (.intBitXor .u8, mono (.fn [.byte, .byte] .byte))
  | "Byte", "bitNot" => some (.intBitNot .u8, mono (.fn [.byte] .byte))
  | "Byte", "shl" => some (.intShl .u8, mono (.fn [.byte, .int] .byte))
  | "Byte", "lshr" => some (.intLshr .u8, mono (.fn [.byte, .int] .byte))
  | "Byte", "rotl" => some (.intRotl .u8, mono (.fn [.byte, .int] .byte))
  | "Byte", "rotr" => some (.intRotr .u8, mono (.fn [.byte, .int] .byte))
  | "Byte", "countOnes" => some (.intCountOnes .u8, mono (.fn [.byte] .int))
  | "Byte", "leadingZeros" => some (.intLeadingZeros .u8, mono (.fn [.byte] .int))
  | "Byte", "trailingZeros" => some (.intTrailingZeros .u8, mono (.fn [.byte] .int))
  | "Byte", "compare" => some (.byteCompare, mono (.fn [.borrow "_elid0" .byte, .borrow "_elid1" .byte] ordTy))
  | "Char", "fromInt" => some (.charFromInt, mono (.fn [.int] maybeChar))
  | "Char", "toInt" => some (.charToInt, mono (.fn [.char] .int))
  | "Char", "compare" => some (.charCompare, mono (.fn [.borrow "_elid0" .char, .borrow "_elid1" .char] ordTy))
  | "Int", "minValue" => some (.intConst .i64 false, mono .int)
  | "Int", "maxValue" => some (.intConst .i64 true, mono .int)
  | "Int", "quot" => some (.intQuot, mono (.fn [.int, .int] .int))
  | "Int", "rem" => some (.intRem, mono (.fn [.int, .int] .int))
  | "Int", "wrappingAdd" => some (.intWrapAdd .i64, mono (.fn [.int, .int] .int))
  | "Int", "wrappingSub" => some (.intWrapSub .i64, mono (.fn [.int, .int] .int))
  | "Int", "wrappingMul" => some (.intWrapMul .i64, mono (.fn [.int, .int] .int))
  | "Int", "bitAnd" => some (.intBitAnd .i64, mono (.fn [.int, .int] .int))
  | "Int", "bitOr" => some (.intBitOr .i64, mono (.fn [.int, .int] .int))
  | "Int", "bitXor" => some (.intBitXor .i64, mono (.fn [.int, .int] .int))
  | "Int", "bitNot" => some (.intBitNot .i64, mono (.fn [.int] .int))
  | "Int", "shl" => some (.intShl .i64, mono (.fn [.int, .int] .int))
  | "Int", "lshr" => some (.intLshr .i64, mono (.fn [.int, .int] .int))
  | "Int", "ashr" => some (.intAshr .i64, mono (.fn [.int, .int] .int))
  | "Int", "rotl" => some (.intRotl .i64, mono (.fn [.int, .int] .int))
  | "Int", "rotr" => some (.intRotr .i64, mono (.fn [.int, .int] .int))
  | "Int", "countOnes" => some (.intCountOnes .i64, mono (.fn [.int] .int))
  | "Int", "leadingZeros" => some (.intLeadingZeros .i64, mono (.fn [.int] .int))
  | "Int", "trailingZeros" => some (.intTrailingZeros .i64, mono (.fn [.int] .int))
  | "Int", "compare" => some (.intCompare, mono (.fn [.borrow "_elid0" .int, .borrow "_elid1" .int] ordTy))
  | "Int32", "minValue" => some (.intConst .i32 false, mono .int32)
  | "Int32", "maxValue" => some (.intConst .i32 true, mono .int32)
  | "Int32", "fromInt" => some (.int32FromInt, mono (.fn [.int] maybeI32))
  | "Int32", "toInt" => some (.int32ToInt, mono (.fn [.int32] .int))
  | "Int32", "wrappingFromInt" => some (.int32WrapFromInt, mono (.fn [.int] .int32))
  | "Int32", "fromUInt32" => some (.int32FromUInt32, mono (.fn [.uint32] .int32))
  | "Int32", "quot" => some (.int32Quot, mono (.fn [.int32, .int32] .int32))
  | "Int32", "rem" => some (.int32Rem, mono (.fn [.int32, .int32] .int32))
  | "Int32", "wrappingAdd" => some (.intWrapAdd .i32, mono (.fn [.int32, .int32] .int32))
  | "Int32", "wrappingSub" => some (.intWrapSub .i32, mono (.fn [.int32, .int32] .int32))
  | "Int32", "wrappingMul" => some (.intWrapMul .i32, mono (.fn [.int32, .int32] .int32))
  | "Int32", "bitAnd" => some (.intBitAnd .i32, mono (.fn [.int32, .int32] .int32))
  | "Int32", "bitOr" => some (.intBitOr .i32, mono (.fn [.int32, .int32] .int32))
  | "Int32", "bitXor" => some (.intBitXor .i32, mono (.fn [.int32, .int32] .int32))
  | "Int32", "bitNot" => some (.intBitNot .i32, mono (.fn [.int32] .int32))
  | "Int32", "shl" => some (.intShl .i32, mono (.fn [.int32, .int] .int32))
  | "Int32", "lshr" => some (.intLshr .i32, mono (.fn [.int32, .int] .int32))
  | "Int32", "ashr" => some (.intAshr .i32, mono (.fn [.int32, .int] .int32))
  | "Int32", "rotl" => some (.intRotl .i32, mono (.fn [.int32, .int] .int32))
  | "Int32", "rotr" => some (.intRotr .i32, mono (.fn [.int32, .int] .int32))
  | "Int32", "countOnes" => some (.intCountOnes .i32, mono (.fn [.int32] .int))
  | "Int32", "leadingZeros" => some (.intLeadingZeros .i32, mono (.fn [.int32] .int))
  | "Int32", "trailingZeros" => some (.intTrailingZeros .i32, mono (.fn [.int32] .int))
  | "Int32", "compare" => some (.int32Compare, mono (.fn [.borrow "_elid0" .int32, .borrow "_elid1" .int32] ordTy))
  | "UInt32", "minValue" => some (.intConst .u32 false, mono .uint32)
  | "UInt32", "maxValue" => some (.intConst .u32 true, mono .uint32)
  | "UInt32", "fromInt" => some (.uint32FromInt, mono (.fn [.int] maybeU32))
  | "UInt32", "toInt" => some (.uint32ToInt, mono (.fn [.uint32] .int))
  | "UInt32", "wrappingFromInt" => some (.uint32WrapFromInt, mono (.fn [.int] .uint32))
  | "UInt32", "fromInt32" => some (.uint32FromInt32, mono (.fn [.int32] .uint32))
  | "UInt32", "wrappingAdd" => some (.intWrapAdd .u32, mono (.fn [.uint32, .uint32] .uint32))
  | "UInt32", "wrappingSub" => some (.intWrapSub .u32, mono (.fn [.uint32, .uint32] .uint32))
  | "UInt32", "wrappingMul" => some (.intWrapMul .u32, mono (.fn [.uint32, .uint32] .uint32))
  | "UInt32", "bitAnd" => some (.intBitAnd .u32, mono (.fn [.uint32, .uint32] .uint32))
  | "UInt32", "bitOr" => some (.intBitOr .u32, mono (.fn [.uint32, .uint32] .uint32))
  | "UInt32", "bitXor" => some (.intBitXor .u32, mono (.fn [.uint32, .uint32] .uint32))
  | "UInt32", "bitNot" => some (.intBitNot .u32, mono (.fn [.uint32] .uint32))
  | "UInt32", "shl" => some (.intShl .u32, mono (.fn [.uint32, .int] .uint32))
  | "UInt32", "lshr" => some (.intLshr .u32, mono (.fn [.uint32, .int] .uint32))
  | "UInt32", "rotl" => some (.intRotl .u32, mono (.fn [.uint32, .int] .uint32))
  | "UInt32", "rotr" => some (.intRotr .u32, mono (.fn [.uint32, .int] .uint32))
  | "UInt32", "countOnes" => some (.intCountOnes .u32, mono (.fn [.uint32] .int))
  | "UInt32", "leadingZeros" => some (.intLeadingZeros .u32, mono (.fn [.uint32] .int))
  | "UInt32", "trailingZeros" => some (.intTrailingZeros .u32, mono (.fn [.uint32] .int))
  | "UInt32", "compare" => some (.uint32Compare, mono (.fn [.borrow "_elid0" .uint32, .borrow "_elid1" .uint32] ordTy))
  | "UInt64", "minValue" => some (.intConst .u64 false, mono .uint64)
  | "UInt64", "maxValue" => some (.intConst .u64 true, mono .uint64)
  | "UInt64", "fromInt" => some (.uint64FromInt, mono (.fn [.int] maybeU64))
  | "UInt64", "toInt" => some (.uint64ToInt, mono (.fn [.uint64] maybeInt))
  | "UInt64", "wrappingFromInt" => some (.uint64WrapFromInt, mono (.fn [.int] .uint64))
  | "UInt64", "wrappingToInt" => some (.uint64WrapToInt, mono (.fn [.uint64] .int))
  | "UInt64", "wrappingAdd" => some (.intWrapAdd .u64, mono (.fn [.uint64, .uint64] .uint64))
  | "UInt64", "wrappingSub" => some (.intWrapSub .u64, mono (.fn [.uint64, .uint64] .uint64))
  | "UInt64", "wrappingMul" => some (.intWrapMul .u64, mono (.fn [.uint64, .uint64] .uint64))
  | "UInt64", "bitAnd" => some (.intBitAnd .u64, mono (.fn [.uint64, .uint64] .uint64))
  | "UInt64", "bitOr" => some (.intBitOr .u64, mono (.fn [.uint64, .uint64] .uint64))
  | "UInt64", "bitXor" => some (.intBitXor .u64, mono (.fn [.uint64, .uint64] .uint64))
  | "UInt64", "bitNot" => some (.intBitNot .u64, mono (.fn [.uint64] .uint64))
  | "UInt64", "shl" => some (.intShl .u64, mono (.fn [.uint64, .int] .uint64))
  | "UInt64", "lshr" => some (.intLshr .u64, mono (.fn [.uint64, .int] .uint64))
  | "UInt64", "rotl" => some (.intRotl .u64, mono (.fn [.uint64, .int] .uint64))
  | "UInt64", "rotr" => some (.intRotr .u64, mono (.fn [.uint64, .int] .uint64))
  | "UInt64", "countOnes" => some (.intCountOnes .u64, mono (.fn [.uint64] .int))
  | "UInt64", "leadingZeros" => some (.intLeadingZeros .u64, mono (.fn [.uint64] .int))
  | "UInt64", "trailingZeros" => some (.intTrailingZeros .u64, mono (.fn [.uint64] .int))
  | "UInt64", "compare" => some (.uint64Compare, mono (.fn [.borrow "_elid0" .uint64, .borrow "_elid1" .uint64] ordTy))
  | "Bool", "compare" => some (.boolCompare, mono (.fn [.borrow "_elid0" .bool, .borrow "_elid1" .bool] ordTy))
  | "Unit", "compare" => some (.unitCompare, mono (.fn [.borrow "_elid0" .unit, .borrow "_elid1" .unit] ordTy))
  -- Stage 7: Built-in polymorphic `Ord.compare` & `Hash.hash`
  | "Ord", "compare" =>
    some (.ordCompare, { quantVars := [0], linearVars := [], eqVars := [], ordVars := [0], hashVars := []
                       , ty := .fn [.borrow "_elid0" (.tVar 0), .borrow "_elid1" (.tVar 0)] ordTy })
  | "Hash", "hash" =>
    some (.hashHash, { quantVars := [0], linearVars := [], eqVars := [], ordVars := [], hashVars := [0]
                     , ty := .fn [.borrow "_elid0" (.tVar 0)] .uint64 })
  -- String
  | "String", "length" => some (.stringLength, mono (.fn [.borrow "_elid0" .string] .int))
  | "String", "append" => some (.stringAppend, mono (.fn [.string, .string] .string))
  | "String", "appendSlice" => some (.stringAppendSlice, mono (.fn [.string, .strSlice "_elid0"] .string))
  | "String", "pushChar" => some (.stringPushChar, mono (.fn [.string, .char] .string))
  | "String", "fromInt" => some (.stringFromInt, mono (.fn [.int] .string))
  | "String", "fromFloat" => some (.stringFromFloat, mono (.fn [.float] .string))
  | "String", "fromBool" => some (.stringFromBool, mono (.fn [.bool] .string))
  | "String", "compare" => some (.stringCompare, mono (.fn [.borrow "_elid0" .string, .borrow "_elid1" .string] ordTy))
  | "String", "byteAt" => some (.stringByteAt, mono (.fn [.borrow "_elid0" .string, .int] .byte))
  | "String", "fromUtf8" => some (.stringFromUtf8, mono (.fn [.array .byte] resIntStr))
  | "String", "fromUtf8Lossy" => some (.stringFromUtf8Lossy, mono (.fn [.borrow "_elid0" (.array .byte)] .string))
  | "String", "asSlice" => some (.stringAsSlice, mono (.fn [.borrow "a" .string] (.strSlice "a")))
  | "String", "slice" => some (.stringSlice, mono (.fn [.borrow "a" .string, .int, .int] (.strSlice "a")))
  | "String", "trySlice" => some (.stringTrySlice, mono (.fn [.borrow "a" .string, .int, .int] (.con "Maybe" [] [.strSlice "a"])))
  | "String", "asBytes" => some (.stringAsBytes, mono (.fn [.borrow "a" .string] (.slice "a" .byte)))
  | "String", "toBytes" => some (.stringToBytes, mono (.fn [.borrow "_elid0" .string] (.array .byte)))
  -- Stage 6: Zero-copy `StrSlice 'a`
  | "StrSlice", "len" => some (.strSliceLen, mono (.fn [.strSlice "_elid0"] .int))
  | "StrSlice", "byteAt" => some (.strSliceByteAt, mono (.fn [.strSlice "_elid0", .int] .byte))
  | "StrSlice", "charAt" => some (.strSliceCharAt, mono (.fn [.strSlice "_elid0", .int] maybeChar))
  | "StrSlice", "sub" => some (.strSliceSub, mono (.fn [.strSlice "a", .int, .int] (.strSlice "a")))
  | "StrSlice", "trySub" => some (.strSliceTrySub, mono (.fn [.strSlice "a", .int, .int] (.con "Maybe" [] [.strSlice "a"])))
  | "StrSlice", "toString" => some (.strSliceToString, mono (.fn [.strSlice "_elid0"] .string))
  | "StrSlice", "compare" => some (.strSliceCompare, mono (.fn [.borrow "_elid0" (.strSlice "_elid2"), .borrow "_elid1" (.strSlice "_elid3")] ordTy))
  | "StrSlice", "asBytes" => some (.strSliceAsBytes, mono (.fn [.strSlice "a"] (.slice "a" .byte)))
  | "StrSlice", "toBytes" => some (.strSliceToBytes, mono (.fn [.strSlice "_elid0"] (.array .byte)))
  -- Array (polymorphic in affine `a`, read-only slices support `linear a`!)
  | "Array", "length" =>
    some (.arrayLength, { quantVars := [0], linearVars := [0], eqVars := [], ty := .fn [.borrow "_elid0" (.array (.tVar 0))] .int })
  | "Array", "get" =>
    some (.arrayGet, { quantVars := [0], linearVars := [0], eqVars := [], ty := .fn [.borrow "a" (.array (.tVar 0)), .int] (.borrow "a" (.tVar 0)) })
  | "Array", "set" =>
    some (.arraySet, { quantVars := [0], linearVars := [], eqVars := [], ty := .fn [.array (.tVar 0), .int, .tVar 0] (.array (.tVar 0)) })
  | "Array", "push" =>
    some (.arrayPush, { quantVars := [0], linearVars := [0], eqVars := [], ty := .fn [.array (.tVar 0), .tVar 0] (.array (.tVar 0)) })
  | "Array", "pop" =>
    some (.arrayPop, { quantVars := [0], linearVars := [0], eqVars := [], ty := .fn [.array (.tVar 0)] (.tuple [.array (.tVar 0), .con "Maybe" [] [.tVar 0]]) })
  | "Array", "replace" =>
    some (.arrayReplace, { quantVars := [0], linearVars := [0], eqVars := [], ty := .fn [.array (.tVar 0), .int, .tVar 0] (.tuple [.array (.tVar 0), .tVar 0]) })
  | "Array", "swap" =>
    some (.arraySwap, { quantVars := [0], linearVars := [0], eqVars := [], ty := .fn [.array (.tVar 0), .int, .int] (.array (.tVar 0)) })
  | "Array", "append" =>
    some (.arrayAppend, { quantVars := [0], linearVars := [0], eqVars := [], ty := .fn [.array (.tVar 0), .array (.tVar 0)] (.array (.tVar 0)) })
  | "Array", "appendSlice" =>
    some (.arrayAppendSlice, { quantVars := [0], linearVars := [], eqVars := [], ty := .fn [.array (.tVar 0), .slice "_elid0" (.tVar 0)] (.array (.tVar 0)) })
  | "Array", "replicate" =>
    some (.arrayReplicate, { quantVars := [0], linearVars := [], eqVars := [], ty := .fn [.int, .tVar 0] (.array (.tVar 0)) })
  | "Array", "asSlice" =>
    some (.arrayAsSlice, { quantVars := [0], linearVars := [0], eqVars := [], ty := .fn [.borrow "a" (.array (.tVar 0))] (.slice "a" (.tVar 0)) })
  | "Array", "slice" =>
    some (.arraySlice, { quantVars := [0], linearVars := [0], eqVars := [], ty := .fn [.borrow "a" (.array (.tVar 0)), .int, .int] (.slice "a" (.tVar 0)) })
  | "Array", "trySlice" =>
    some (.arrayTrySlice, { quantVars := [0], linearVars := [0], eqVars := [], ty := .fn [.borrow "a" (.array (.tVar 0)), .int, .int] (.con "Maybe" [] [.slice "a" (.tVar 0)]) })
  -- Stage 6: Zero-copy `Slice 'a a`
  | "Slice", "len" =>
    some (.sliceLen, { quantVars := [0], linearVars := [0], eqVars := [], ty := .fn [.slice "_elid0" (.tVar 0)] .int })
  | "Slice", "get" =>
    some (.sliceGet, { quantVars := [0], linearVars := [0], eqVars := [], ty := .fn [.slice "a" (.tVar 0), .int] (.borrow "a" (.tVar 0)) })
  | "Slice", "tryGet" =>
    some (.sliceTryGet, { quantVars := [0], linearVars := [0], eqVars := [], ty := .fn [.slice "a" (.tVar 0), .int] (.con "Maybe" [] [.borrow "a" (.tVar 0)]) })
  | "Slice", "sub" =>
    some (.sliceSub, { quantVars := [0], linearVars := [0], eqVars := [], ty := .fn [.slice "a" (.tVar 0), .int, .int] (.slice "a" (.tVar 0)) })
  | "Slice", "trySub" =>
    some (.sliceTrySub, { quantVars := [0], linearVars := [0], eqVars := [], ty := .fn [.slice "a" (.tVar 0), .int, .int] (.con "Maybe" [] [.slice "a" (.tVar 0)]) })
  | "Slice", "toArray" =>
    some (.sliceToArray, { quantVars := [0], linearVars := [], eqVars := [], ty := .fn [.slice "_elid0" (.tVar 0)] (.array (.tVar 0)) })
  -- Stage 5: Explicit heap indirection `Box a` (supports both affine and linear `a`)
  | "Box", "new" =>
    some (.boxNew, { quantVars := [0], linearVars := [0], eqVars := [], ty := .fn [.tVar 0] (.box (.tVar 0)) })
  | "Box", "unbox" =>
    some (.boxUnbox, { quantVars := [0], linearVars := [0], eqVars := [], ty := .fn [.box (.tVar 0)] (.tVar 0) })
  | "Box", "get" =>
    some (.boxGet, { quantVars := [0], linearVars := [0], eqVars := [], ty := .fn [.borrow "a" (.box (.tVar 0))] (.borrow "a" (.tVar 0)) })
  -- Stage 2: Arena (with typed runtime-tagged `ArenaId a`), SlotMap (`SlotId a`), & GcArena (`GcId a`)
  | "Arena", "new" =>
    some (.arenaNew, { quantVars := [0], linearVars := [], eqVars := [], ty := .fn [.unit] (.arena (.tVar 0)) })
  | "Arena", "alloc" =>
    some (.arenaAlloc, { quantVars := [0], linearVars := [], eqVars := [], ty := .fn [.arena (.tVar 0), .tVar 0] (.tuple [.arena (.tVar 0), .arenaId (.tVar 0)]) })
  | "Arena", "get" =>
    some (.arenaGet, { quantVars := [0], linearVars := [], eqVars := [], ty := .fn [.borrow "a" (.arena (.tVar 0)), .arenaId (.tVar 0)] (.borrow "a" (.tVar 0)) })
  | "Arena", "tryGet" =>
    some (.arenaTryGet, { quantVars := [0], linearVars := [], eqVars := [], ty := .fn [.borrow "a" (.arena (.tVar 0)), .arenaId (.tVar 0)] (.con "Maybe" [] [.borrow "a" (.tVar 0)]) })
  | "Arena", "next" =>
    some (.arenaNext, { quantVars := [0], linearVars := [], eqVars := []
                      , ty := .fn [.borrow "_elid0" (.arena (.tVar 0)), .con "Maybe" [] [.arenaId (.tVar 0)]] (.con "Maybe" [] [.arenaId (.tVar 0)]) })
  | "Arena", "len" =>
    some (.arenaLen, { quantVars := [0], linearVars := [], eqVars := [], ty := .fn [.borrow "_elid0" (.arena (.tVar 0))] .int })
  | "ArenaId", "index" =>
    some (.arenaIdIndex, { quantVars := [0], linearVars := [], eqVars := [], ty := .fn [.arenaId (.tVar 0)] .int })
  | "ArenaId", "compare" =>
    some (.arenaIdCompare, { quantVars := [0], linearVars := [], eqVars := []
                           , ty := .fn [.borrow "_elid0" (.arenaId (.tVar 0)), .borrow "_elid1" (.arenaId (.tVar 0))] ordTy })
  | "SlotMap", "new" =>
    some (.slotMapNew, { quantVars := [0], linearVars := [0], eqVars := [], ty := .fn [.unit] (.slotMap (.tVar 0)) })
  | "SlotMap", "insert" =>
    some (.slotMapInsert, { quantVars := [0], linearVars := [0], eqVars := [], ty := .fn [.slotMap (.tVar 0), .tVar 0] (.tuple [.slotMap (.tVar 0), .slotId (.tVar 0)]) })
  | "SlotMap", "get" =>
    some (.slotMapGet, { quantVars := [0], linearVars := [0], eqVars := [], ty := .fn [.borrow "a" (.slotMap (.tVar 0)), .slotId (.tVar 0)] (.con "Maybe" [] [.borrow "a" (.tVar 0)]) })
  | "SlotMap", "next" =>
    some (.slotMapNext, { quantVars := [0], linearVars := [0], eqVars := []
                        , ty := .fn [.borrow "_elid0" (.slotMap (.tVar 0)), .con "Maybe" [] [.slotId (.tVar 0)]] (.con "Maybe" [] [.slotId (.tVar 0)]) })
  | "SlotMap", "set" =>
    some (.slotMapSet, { quantVars := [0], linearVars := [], eqVars := [], ty := .fn [.slotMap (.tVar 0), .slotId (.tVar 0), .tVar 0] (.tuple [.slotMap (.tVar 0), .bool]) })
  | "SlotMap", "update" =>
    some (.slotMapUpdate, { quantVars := [0], linearVars := [0], eqVars := [], ty := .fn [.slotMap (.tVar 0), .slotId (.tVar 0), .fn [.tVar 0] (.tVar 0)] (.tuple [.slotMap (.tVar 0), .bool]) })
  | "SlotMap", "remove" =>
    some (.slotMapRemove, { quantVars := [0], linearVars := [0], eqVars := [], ty := .fn [.slotMap (.tVar 0), .slotId (.tVar 0)] (.tuple [.slotMap (.tVar 0), .con "Maybe" [] [.tVar 0]]) })
  | "SlotMap", "len" =>
    some (.slotMapLen, { quantVars := [0], linearVars := [0], eqVars := [], ty := .fn [.borrow "_elid0" (.slotMap (.tVar 0))] .int })
  | "SlotMap", "drain" =>
    some (.slotMapDrain, { quantVars := [0, 1], linearVars := [0, 1], eqVars := []
                         , ty := .fn [.slotMap (.tVar 0), .tVar 1, .fn [.tVar 1, .tVar 0] (.tVar 1)] (.tVar 1) })
  | "SlotId", "compare" =>
    some (.slotIdCompare, { quantVars := [0], linearVars := [0], eqVars := []
                          , ty := .fn [.borrow "_elid0" (.slotId (.tVar 0)), .borrow "_elid1" (.slotId (.tVar 0))] ordTy })
  -- Stage 5: Opt-in 8-byte bit-packed `CompactSlotMap` / `CompactSlotId` (`16-bit uid | 24-bit gen | 24-bit idx`)
  | "CompactSlotMap", "new" =>
    some (.compactSlotMapNew, { quantVars := [0], linearVars := [0], eqVars := [], ty := .fn [.unit] (.compactSlotMap (.tVar 0)) })
  | "CompactSlotMap", "insert" =>
    some (.compactSlotMapInsert, { quantVars := [0], linearVars := [0], eqVars := [], ty := .fn [.compactSlotMap (.tVar 0), .tVar 0] (.tuple [.compactSlotMap (.tVar 0), .compactSlotId (.tVar 0)]) })
  | "CompactSlotMap", "get" =>
    some (.compactSlotMapGet, { quantVars := [0], linearVars := [0], eqVars := [], ty := .fn [.borrow "a" (.compactSlotMap (.tVar 0)), .compactSlotId (.tVar 0)] (.con "Maybe" [] [.borrow "a" (.tVar 0)]) })
  | "CompactSlotMap", "next" =>
    some (.compactSlotMapNext, { quantVars := [0], linearVars := [0], eqVars := []
                               , ty := .fn [.borrow "_elid0" (.compactSlotMap (.tVar 0)), .con "Maybe" [] [.compactSlotId (.tVar 0)]] (.con "Maybe" [] [.compactSlotId (.tVar 0)]) })
  | "CompactSlotMap", "set" =>
    some (.compactSlotMapSet, { quantVars := [0], linearVars := [], eqVars := [], ty := .fn [.compactSlotMap (.tVar 0), .compactSlotId (.tVar 0), .tVar 0] (.tuple [.compactSlotMap (.tVar 0), .bool]) })
  | "CompactSlotMap", "update" =>
    some (.compactSlotMapUpdate, { quantVars := [0], linearVars := [0], eqVars := [], ty := .fn [.compactSlotMap (.tVar 0), .compactSlotId (.tVar 0), .fn [.tVar 0] (.tVar 0)] (.tuple [.compactSlotMap (.tVar 0), .bool]) })
  | "CompactSlotMap", "remove" =>
    some (.compactSlotMapRemove, { quantVars := [0], linearVars := [0], eqVars := [], ty := .fn [.compactSlotMap (.tVar 0), .compactSlotId (.tVar 0)] (.tuple [.compactSlotMap (.tVar 0), .con "Maybe" [] [.tVar 0]]) })
  | "CompactSlotMap", "len" =>
    some (.compactSlotMapLen, { quantVars := [0], linearVars := [0], eqVars := [], ty := .fn [.borrow "_elid0" (.compactSlotMap (.tVar 0))] .int })
  | "CompactSlotMap", "drain" =>
    some (.compactSlotMapDrain, { quantVars := [0, 1], linearVars := [0, 1], eqVars := []
                                , ty := .fn [.compactSlotMap (.tVar 0), .tVar 1, .fn [.tVar 1, .tVar 0] (.tVar 1)] (.tVar 1) })
  | "CompactSlotId", "compare" =>
    some (.compactSlotIdCompare, { quantVars := [0], linearVars := [0], eqVars := []
                                 , ty := .fn [.borrow "_elid0" (.compactSlotId (.tVar 0)), .borrow "_elid1" (.compactSlotId (.tVar 0))] ordTy })
  | "SecondaryMap", "new" =>
    some (.secMapNew, { quantVars := [0, 1], linearVars := [0], eqVars := []
                      , ty := .fn [.borrow "_elid0" (.slotMap (.tVar 0))] (.secondaryMap (.tVar 0) (.tVar 1)) })
  | "SecondaryMap", "set" =>
    some (.secMapSet, { quantVars := [0, 1], linearVars := [0], eqVars := []
                      , ty := .fn [.secondaryMap (.tVar 0) (.tVar 1), .slotId (.tVar 0), .tVar 1] (.secondaryMap (.tVar 0) (.tVar 1)) })
  | "SecondaryMap", "get" =>
    some (.secMapGet, { quantVars := [0, 1], linearVars := [0], eqVars := []
                      , ty := .fn [.borrow "a" (.secondaryMap (.tVar 0) (.tVar 1)), .slotId (.tVar 0)] (.con "Maybe" [] [.borrow "a" (.tVar 1)]) })
  | "SecondaryMap", "remove" =>
    some (.secMapRemove, { quantVars := [0, 1], linearVars := [0], eqVars := []
                         , ty := .fn [.secondaryMap (.tVar 0) (.tVar 1), .slotId (.tVar 0)] (.tuple [.secondaryMap (.tVar 0) (.tVar 1), .con "Maybe" [] [.tVar 1]]) })
  | "SecondaryMap", "clear" =>
    some (.secMapClear, { quantVars := [0, 1], linearVars := [0], eqVars := []
                        , ty := .fn [.secondaryMap (.tVar 0) (.tVar 1)] (.secondaryMap (.tVar 0) (.tVar 1)) })
  | "SecondaryMap", "len" =>
    some (.secMapLen, { quantVars := [0, 1], linearVars := [0], eqVars := []
                      , ty := .fn [.borrow "_elid0" (.secondaryMap (.tVar 0) (.tVar 1))] .int })
  | "CompactSecondaryMap", "new" =>
    some (.compactSecMapNew, { quantVars := [0, 1], linearVars := [0], eqVars := []
                             , ty := .fn [.borrow "_elid0" (.compactSlotMap (.tVar 0))] (.compactSecondaryMap (.tVar 0) (.tVar 1)) })
  | "CompactSecondaryMap", "set" =>
    some (.compactSecMapSet, { quantVars := [0, 1], linearVars := [0], eqVars := []
                             , ty := .fn [.compactSecondaryMap (.tVar 0) (.tVar 1), .compactSlotId (.tVar 0), .tVar 1] (.compactSecondaryMap (.tVar 0) (.tVar 1)) })
  | "CompactSecondaryMap", "get" =>
    some (.compactSecMapGet, { quantVars := [0, 1], linearVars := [0], eqVars := []
                             , ty := .fn [.borrow "a" (.compactSecondaryMap (.tVar 0) (.tVar 1)), .compactSlotId (.tVar 0)] (.con "Maybe" [] [.borrow "a" (.tVar 1)]) })
  | "CompactSecondaryMap", "remove" =>
    some (.compactSecMapRemove, { quantVars := [0, 1], linearVars := [0], eqVars := []
                                , ty := .fn [.compactSecondaryMap (.tVar 0) (.tVar 1), .compactSlotId (.tVar 0)] (.tuple [.compactSecondaryMap (.tVar 0) (.tVar 1), .con "Maybe" [] [.tVar 1]]) })
  | "CompactSecondaryMap", "clear" =>
    some (.compactSecMapClear, { quantVars := [0, 1], linearVars := [0], eqVars := []
                               , ty := .fn [.compactSecondaryMap (.tVar 0) (.tVar 1)] (.compactSecondaryMap (.tVar 0) (.tVar 1)) })
  | "CompactSecondaryMap", "len" =>
    some (.compactSecMapLen, { quantVars := [0, 1], linearVars := [0], eqVars := []
                             , ty := .fn [.borrow "_elid0" (.compactSecondaryMap (.tVar 0) (.tVar 1))] .int })
  | "GcArena", "new" =>
    some (.gcArenaNew, { quantVars := [0], linearVars := [], eqVars := [], ty := .fn [.unit] (.gcArena (.tVar 0)) })
  | "GcArena", "alloc" =>
    some (.gcArenaAlloc, { quantVars := [0], linearVars := [], eqVars := [], ty := .fn [.gcArena (.tVar 0), .tVar 0] (.tuple [.gcArena (.tVar 0), .gcId (.tVar 0)]) })
  | "GcArena", "get" =>
    some (.gcArenaGet, { quantVars := [0], linearVars := [], eqVars := [], ty := .fn [.borrow "a" (.gcArena (.tVar 0)), .gcId (.tVar 0)] (.borrow "a" (.tVar 0)) })
  | "GcArena", "tryGet" =>
    some (.gcArenaTryGet, { quantVars := [0], linearVars := [], eqVars := [], ty := .fn [.borrow "a" (.gcArena (.tVar 0)), .gcId (.tVar 0)] (.con "Maybe" [] [.borrow "a" (.tVar 0)]) })
  | "GcArena", "set" =>
    some (.gcArenaSet, { quantVars := [0], linearVars := [], eqVars := [], ty := .fn [.gcArena (.tVar 0), .gcId (.tVar 0), .tVar 0] (.gcArena (.tVar 0)) })
  | "GcArena", "len" =>
    some (.gcArenaLen, { quantVars := [0], linearVars := [], eqVars := [], ty := .fn [.borrow "_elid0" (.gcArena (.tVar 0))] .int })
  | "GcId", "index" =>
    some (.gcIdIndex, { quantVars := [0], linearVars := [], eqVars := [], ty := .fn [.gcId (.tVar 0)] .int })
  | "GcId", "compare" =>
    some (.gcIdCompare, { quantVars := [0], linearVars := [], eqVars := []
                        , ty := .fn [.borrow "_elid0" (.gcId (.tVar 0)), .borrow "_elid1" (.gcId (.tVar 0))] ordTy })
  | "GcArena", "compact" =>
    let a := InferTy.tVar 0
    let gid := InferTy.gcId a
    let childFn := InferTy.fn [.borrow "_elid0" a] (.array gid)
    let remapFn := InferTy.fn [a, .fn [gid] gid] a
    some (.gcArenaCompact, { quantVars := [0], linearVars := [], eqVars := []
                           , ty := .fn [.gcArena a, .array gid, childFn, remapFn] (.tuple [.gcArena a, .array gid]) })
  -- Stage 3 (Layers 1 & 2): Deterministic Scoped Fork-Join Parallelism
  | "Par", "join" =>
    some (.parJoin, { quantVars := [0, 1], linearVars := [], eqVars := []
                    , ty := .fn [.fn [.unit] (.tVar 0), .fn [.unit] (.tVar 1)] (.tuple [.tVar 0, .tVar 1]) })
  | "Par", "map" =>
    some (.parMap, { quantVars := [0, 1], linearVars := [], eqVars := []
                   , ty := .fn [.borrow "a" (.array (.tVar 0)), .fn [.borrow "a" (.tVar 0)] (.tVar 1)] (.array (.tVar 1)) })
  -- Layer 3 `shell` linear IO, OS/CLI, & structured concurrency
  | "Console", "print" => some (.consolePrint, mono (.fn [.console, .borrow "_elid0" .string] .console))
  | "Console", "printRaw" => some (.consolePrintRaw, mono (.fn [.console, .borrow "_elid0" .string] .console))
  | "Console", "eprint" => some (.consoleEprint, mono (.fn [.console, .borrow "_elid0" .string] .console))
  | "Console", "eprintRaw" => some (.consoleEprintRaw, mono (.fn [.console, .borrow "_elid0" .string] .console))
  | "Console", "readLine" => some (.consoleReadLine, mono (.fn [.console] (.tuple [.console, resIoStr])))
  | "Console", "readLineCancel" =>
    some (.consoleReadLineCancel, mono (.fn [.console, .borrow "_elid0" (.con "CancelToken" [] []), .int] (.tuple [.console, resIoStr])))
  | "File", "openWrite" => some (.fileOpenWrite, mono (.fn [.borrow "_elid0" .string] resIoFile))
  | "File", "openAppend" => some (.fileOpenAppend, mono (.fn [.borrow "_elid0" .string] resIoFile))
  | "File", "openRead" => some (.fileOpenRead, mono (.fn [.borrow "_elid0" .string] resIoFile))
  | "File", "write" => some (.fileWrite, mono (.fn [.file, .borrow "_elid0" .string] (.tuple [.file, resIoUnit])))
  | "File", "writeBytes" => some (.fileWriteBytes, mono (.fn [.file, .borrow "_elid0" (.array .byte)] (.tuple [.file, resIoUnit])))
  | "File", "readAll" => some (.fileReadAll, mono (.fn [.file] (.tuple [.file, resIoStr])))
  | "File", "readBytes" => some (.fileReadBytes, mono (.fn [.file] (.tuple [.file, resIoBytes])))
  | "File", "close" => some (.fileClose, mono (.fn [.file] resIoUnit))
  | "File", "exists" => some (.fileExists, mono (.fn [.borrow "_elid0" .string] .bool))
  | "File", "remove" => some (.fileRemove, mono (.fn [.borrow "_elid0" .string] resIoUnit))
  | "File", "rename" => some (.fileRename, mono (.fn [.borrow "_elid0" .string, .borrow "_elid1" .string] resIoUnit))
  | "File", "sync" => some (.fileSync, mono (.fn [.file] (.tuple [.file, resIoUnit])))
  | "File", "size" => some (.fileSize, mono (.fn [.borrow "_elid0" .string] (.con "Result" [] [ioErrTy, .int])))
  | "File", "readChunk" => some (.fileReadChunk, mono (.fn [.file, .int] (.tuple [.file, resIoBytes])))
  | "File", "chmod" => some (.fileChmod, mono (.fn [.borrow "_elid0" .string, .int] resIoUnit))
  | "File", "lock" => some (.fileLock, mono (.fn [.file] (.tuple [.file, resIoUnit])))
  | "File", "tryLock" => some (.fileTryLock, mono (.fn [.file] (.tuple [.file, .con "Result" [] [ioErrTy, .bool]])))
  | "File", "unlock" => some (.fileUnlock, mono (.fn [.file] (.tuple [.file, resIoUnit])))
  | "File", "isDir" => some (.fileIsDir, mono (.fn [.borrow "_elid0" .string] .bool))
  | "File", "stat" => some (.fileStat, mono (.fn [.borrow "_elid0" .string] (.con "Result" [] [ioErrTy, .con "FileStat" [] []])))
  | "File", "seek" => some (.fileSeek, mono (.fn [.file, .int] (.tuple [.file, .con "Result" [] [ioErrTy, .int]])))
  | "Dir", "list" => some (.dirList, mono (.fn [.borrow "_elid0" .string] resIoStrs))
  | "Dir", "createAll" => some (.dirCreateAll, mono (.fn [.borrow "_elid0" .string] resIoUnit))
  | "Dir", "removeAll" => some (.dirRemoveAll, mono (.fn [.borrow "_elid0" .string] resIoUnit))
  | "Dir", "cwd" => some (.dirCwd, mono (.fn [.unit] resIoStr))
  | "Process", "args" => some (.processArgs, mono (.fn [.unit] resIoStrs))
  | "Process", "run" => some (.processRun, mono (.fn [.borrow "_elid0" .string, .borrow "_elid1" (.array .string)] resIoProc))
  | "Process", "runCancel" =>
    some (.processRunCancel, mono (.fn [.borrow "_elid0" .string, .borrow "_elid1" (.array .string), .borrow "_elid2" (.con "CancelToken" [] []), .int] resIoProc))
  | "Process", "runBytes" =>
    let resIoProcBytes := InferTy.con "Result" [] [ioErrTy, .tuple [.int, .array .byte, .array .byte]]
    let envArrTy := InferTy.array (.tuple [.string, .string])
    some (.processRunBytes, mono (.fn [.borrow "_elid0" .string, .borrow "_elid1" (.array .string), .borrow "_elid2" .string, .borrow "_elid3" envArrTy, .borrow "_elid4" (.array .byte), .borrow "_elid5" (.con "CancelToken" [] []), .int] resIoProcBytes))
  | "Process", "spawn" =>
    let envArrTy := InferTy.array (.tuple [.string, .string])
    let resIoChild := InferTy.con "Result" [] [ioErrTy, .con "Child" [] []]
    some (.processSpawn, mono (.fn [.borrow "_elid0" .string, .borrow "_elid1" (.array .string), .borrow "_elid2" .string, .borrow "_elid3" envArrTy] resIoChild))
  | "Process", "writeStdin" =>
    some (.processWriteStdin, mono (.fn [.borrow "_elid0" (.con "Child" [] []), .borrow "_elid1" (.array .byte)] (.con "Result" [] [ioErrTy, .int])))
  | "Process", "closeStdin" =>
    some (.processCloseStdin, mono (.fn [.borrow "_elid0" (.con "Child" [] [])] .unit))
  | "Process", "readStdout" =>
    some (.processReadStdout, mono (.fn [.borrow "_elid0" (.con "Child" [] []), .int, .borrow "_elid1" (.con "CancelToken" [] []), .int] resIoBytes))
  | "Process", "readStderr" =>
    some (.processReadStderr, mono (.fn [.borrow "_elid0" (.con "Child" [] []), .int, .borrow "_elid1" (.con "CancelToken" [] []), .int] resIoBytes))
  | "Process", "kill" =>
    some (.processKill, mono (.fn [.borrow "_elid0" (.con "Child" [] [])] resIoUnit))
  | "Process", "waitCancel" =>
    some (.processWaitCancel, mono (.fn [.borrow "_elid0" (.con "Child" [] []), .borrow "_elid1" (.con "CancelToken" [] []), .int] (.con "Result" [] [ioErrTy, .int])))
  | "Process", "close" =>
    some (.processClose, mono (.fn [.con "Child" [] []] .int))
  | "Env", "get" => some (.envGet, mono (.fn [.borrow "_elid0" .string] resIoMaybeStr))
  | "Env", "all" => some (.envAll, mono (.fn [.unit] (.con "Result" [] [ioErrTy, .array (.tuple [.string, .string])])))
  | "Time", "nowMs" => some (.timeNowMs, mono (.fn [.unit] .int))
  | "Time", "monotonicMs" => some (.timeMonotonicMs, mono (.fn [.unit] .int))
  | "Time", "monotonicNs" => some (.timeMonotonicNs, mono (.fn [.unit] .int))
  | "Time", "sleepMs" => some (.timeSleepMs, mono (.fn [.int] .unit))
  | "Task", "scope" =>
    some (.taskScope, { quantVars := [0], linearVars := [0], eqVars := []
                      , ty := .fn [.fn [.scope] (.tuple [.scope, .tVar 0])] (.tVar 0) })
  | "Task", "scopeWith" =>
    some (.taskScopeWith, { quantVars := [0, 1], linearVars := [0, 1], eqVars := []
                          , ty := .fn [.tVar 0, .fn [.scope, .tVar 0] (.tuple [.scope, .tVar 1])] (.tVar 1) })
  | "Task", "spawn" =>
    some (.taskSpawn, { quantVars := [0], linearVars := [0], eqVars := []
                      , ty := .fn [.scope, .tVar 0, .fn [.tVar 0] .unit] .scope })
  | "Channel", "new" =>
    some (.chanNew, { quantVars := [0], linearVars := [], eqVars := []
                    , ty := .fn [.unit] (.tuple [.sender (.tVar 0), .receiver (.tVar 0)]) })
  | "Channel", "cloneSender" =>
    some (.chanCloneSender, { quantVars := [0], linearVars := [], eqVars := []
                            , ty := .fn [.borrow "_elid0" (.sender (.tVar 0))] (.sender (.tVar 0)) })
  | "Channel", "send" =>
    some (.chanSend, { quantVars := [0], linearVars := [], eqVars := []
                     , ty := .fn [.sender (.tVar 0), .tVar 0] (.tuple [.sender (.tVar 0), .bool]) })
  | "Channel", "closeSender" =>
    some (.chanCloseSender, { quantVars := [0], linearVars := [], eqVars := []
                            , ty := .fn [.sender (.tVar 0)] .unit })
  | "Channel", "recv" =>
    some (.chanRecv, { quantVars := [0], linearVars := [], eqVars := []
                     , ty := .fn [.receiver (.tVar 0)] (.tuple [.receiver (.tVar 0), .con "Maybe" [] [.tVar 0]]) })
  | "Channel", "tryRecv" =>
    some (.chanTryRecv, { quantVars := [0], linearVars := [], eqVars := []
                        , ty := .fn [.receiver (.tVar 0)] (.tuple [.receiver (.tVar 0), .con "TryRecv" [] [.tVar 0]]) })
  | "Channel", "recvTimeout" =>
    some (.chanRecvTimeout, { quantVars := [0], linearVars := [], eqVars := []
                            , ty := .fn [.receiver (.tVar 0), .int] (.tuple [.receiver (.tVar 0), .con "RecvTimeout" [] [.tVar 0]]) })
  | "Channel", "select2" =>
    some (.chanSelect2, { quantVars := [0, 1], linearVars := [], eqVars := []
                        , ty := .fn [.receiver (.tVar 0), .receiver (.tVar 1)]
                                    (.tuple [.receiver (.tVar 0), .receiver (.tVar 1), .con "Select2" [] [.tVar 0, .tVar 1]]) })
  | "Channel", "select2Timeout" =>
    some (.chanSelect2Timeout, { quantVars := [0, 1], linearVars := [], eqVars := []
                               , ty := .fn [.receiver (.tVar 0), .receiver (.tVar 1), .int]
                                           (.tuple [.receiver (.tVar 0), .receiver (.tVar 1), .con "Select2" [] [.tVar 0, .tVar 1]]) })
  | "Channel", "closeReceiver" =>
    some (.chanCloseReceiver, { quantVars := [0], linearVars := [], eqVars := []
                              , ty := .fn [.receiver (.tVar 0)] .unit })
  | "Oneshot", "new" =>
    some (.oneshotNew, { quantVars := [0], linearVars := [], eqVars := []
                       , ty := .fn [.unit] (.tuple [.reply (.tVar 0), .awaiter (.tVar 0)]) })
  | "Oneshot", "send" =>
    some (.oneshotSend, { quantVars := [0], linearVars := [], eqVars := []
                        , ty := .fn [.reply (.tVar 0), .tVar 0] .unit })
  | "Oneshot", "recv" =>
    some (.oneshotRecv, { quantVars := [0], linearVars := [], eqVars := []
                        , ty := .fn [.awaiter (.tVar 0)] (.tVar 0) })
  | "ReqChannel", "new" =>
    some (.reqChanNew, { quantVars := [0, 1], linearVars := [], eqVars := []
                       , ty := .fn [.unit] (.tuple [.reqSender (.tVar 0) (.tVar 1), .reqReceiver (.tVar 0) (.tVar 1)]) })
  | "ReqChannel", "cloneSender" =>
    some (.reqChanCloneSender, { quantVars := [0, 1], linearVars := [], eqVars := []
                               , ty := .fn [.borrow "_elid0" (.reqSender (.tVar 0) (.tVar 1))] (.reqSender (.tVar 0) (.tVar 1)) })
  | "ReqChannel", "call" =>
    some (.reqChanCall, { quantVars := [0, 1], linearVars := [], eqVars := []
                        , ty := .fn [.reqSender (.tVar 0) (.tVar 1), .tVar 0]
                                    (.tuple [.reqSender (.tVar 0) (.tVar 1), .con "Maybe" [] [.tVar 1]]) })
  | "ReqChannel", "closeSender" =>
    some (.reqChanCloseSender, { quantVars := [0, 1], linearVars := [], eqVars := []
                               , ty := .fn [.reqSender (.tVar 0) (.tVar 1)] .unit })
  | "ReqChannel", "accept" =>
    some (.reqChanAccept, { quantVars := [0, 1], linearVars := [], eqVars := []
                          , ty := .fn [.reqReceiver (.tVar 0) (.tVar 1)]
                                      (.tuple [.reqReceiver (.tVar 0) (.tVar 1)
                                             , .con "Maybe" [] [.tuple [.tVar 0, .reply (.tVar 1)]]]) })
  | "ReqChannel", "acceptTimeout" =>
    some (.reqChanAcceptTimeout, { quantVars := [0, 1], linearVars := [], eqVars := []
                                 , ty := .fn [.reqReceiver (.tVar 0) (.tVar 1), .int]
                                             (.tuple [.reqReceiver (.tVar 0) (.tVar 1)
                                                    , .con "RecvTimeout" [] [.tuple [.tVar 0, .reply (.tVar 1)]]]) })
  | "ReqChannel", "closeReceiver" =>
    some (.reqChanCloseReceiver, { quantVars := [0, 1], linearVars := [], eqVars := []
                                 , ty := .fn [.reqReceiver (.tVar 0) (.tVar 1)] .unit })
  | "Cancel", "new" =>
    some (.cancelNew, mono (.fn [.unit] (.tuple [.con "CancelTrigger" [] [], .con "CancelToken" [] []])))
  | "Cancel", "cloneToken" =>
    some (.cancelCloneToken, mono (.fn [.borrow "_elid0" (.con "CancelToken" [] [])] (.con "CancelToken" [] [])))
  | "Cancel", "trigger" =>
    some (.cancelTrigger, mono (.fn [.con "CancelTrigger" [] []] .unit))
  | "Cancel", "closeTrigger" =>
    some (.cancelCloseTrigger, mono (.fn [.con "CancelTrigger" [] []] .unit))
  | "Cancel", "isCancelled" =>
    some (.cancelIsCancelled, mono (.fn [.borrow "_elid0" (.con "CancelToken" [] [])] .bool))
  | "Cancel", "closeToken" =>
    some (.cancelCloseToken, mono (.fn [.con "CancelToken" [] []] .unit))
  | "Trap", "catchPure" =>
    some (.trapCatchPure, { quantVars := [0, 1], linearVars := [0], eqVars := []
                          , ty := .fn [.borrow "a" (.tVar 0), .fn [.borrow "a" (.tVar 0)] (.tVar 1)]
                                      (.con "Result" [] [.con "TrapError" [] [], .tVar 1]) })
  | "CrashSnapshot", "open" =>
    some (.crashSnapOpen, mono (.fn [.borrow "_elid0" .string] (.con "Result" [] [ioErrTy, .con "CrashSnapshot" [] []])))
  | "CrashSnapshot", "commit" =>
    some (.crashSnapCommit, mono (.fn [.borrow "_elid0" (.con "CrashSnapshot" [] []), .borrow "_elid1" (.array .byte)] .unit))
  | "CrashSnapshot", "close" =>
    some (.crashSnapClose, mono (.fn [.con "CrashSnapshot" [] []] .unit))
  | "Signal", "installInterrupt" => some (.signalInstallInterrupt, mono (.fn [.unit] .unit))
  | "Signal", "wasInterrupted" => some (.signalWasInterrupted, mono (.fn [.unit] .bool))
  | "Signal", "clearInterrupt" => some (.signalClearInterrupt, mono (.fn [.unit] .unit))
  | "Os", "randomBytes" => some (.osRandomBytes, mono (.fn [.int] resIoBytes))
  | _, _ => none

private def collectTyExprVars (te : TyExpr) : List (String × Bool) :=
  let rec go (acc : List (String × Bool)) : TyExpr -> List (String × Bool)
    | .unit _ => acc
    | .var n isLin _ =>
      match acc.find? (fun (k, _) => k == n) with
      | some (_, prevLin) =>
        if isLin && !prevLin then acc.map (fun (k, l) => if k == n then (k, true) else (k, l))
        else acc
      | none => acc ++ [(n, isLin)]
    | .con _ _ args _ => args.foldl go acc
    | .borrow _ inner _ => go acc inner
    | .tuple es _ => es.foldl go acc
    | .arrow a b _ => go (go acc a) b
    | .forallLt _ body _ => go acc body
    | .paren inner _ => go acc inner
  go [] te

private def countElidedBorrows (te : TyExpr) : List (Option String) :=
  let rec go : TyExpr -> List (Option String)
    | .borrow lt inner _ => lt :: go inner
    | .con "Slice" lts args _ =>
      (if lts.isEmpty then [none] else lts.map some) ++ args.foldl (fun a e => a ++ go e) []
    | .con "StrSlice" lts _ _ =>
      if lts.isEmpty then [none] else lts.map some
    | .con _ lts args _ => lts.map some ++ args.foldl (fun a e => a ++ go e) []
    | .tuple es _ => es.foldl (fun a e => a ++ go e) []
    | .arrow _ _ _ | .forallLt _ _ _ => [] -- Nested function types have independent lifetime elision scopes
    | .paren inner _ => go inner
    | .unit _ | .var _ _ _ => []
  go te

/-- Collect ALL explicit named lifetimes (`'a`) anywhere in a parameter `TyExpr`, including
    inside higher-order function-type parameters such as `(Int -> (&'a String, &'b String)) -> ...`,
    while respecting `forall 'a.` binders (which do not escape outward). -/
private def collectExplicitLts (te : TyExpr) : List String :=
  let rec go : TyExpr -> List String
    | .borrow (some lt) inner _ => lt :: go inner
    | .borrow none inner _ => go inner
    | .con _ lts args _ => lts ++ args.foldl (fun a e => a ++ go e) []
    | .tuple es _ => es.foldl (fun a e => a ++ go e) []
    | .arrow a b _ => go a ++ go b
    | .forallLt bound body _ => (go body).filter (fun l => !bound.contains l)
    | .paren inner _ => go inner
    | .unit _ | .var _ _ _ => []
  go te

private def collectInferOuterBorrows (t : InferTy) : List String :=
  let rec go : InferTy -> List String
    | .borrow lt inner => lt :: go inner
    | .slice lt inner => lt :: go inner
    | .strSlice lt => [lt]
    | .con _ lts args => lts ++ args.foldl (fun a e => a ++ go e) []
    | .array e | .box e | .arena e | .arenaId e | .slotMap e | .slotId e | .compactSlotMap e | .compactSlotId e | .gcArena e | .gcId e
    | .sender e | .receiver e | .reply e | .awaiter e => go e
    | .reqSender q r | .reqReceiver q r | .secondaryMap q r | .compactSecondaryMap q r => go q ++ go r
    | .tuple es => es.foldl (fun a e => a ++ go e) []
    | .fn _ _ _ => [] -- Nested function types have independent lifetime elision scopes
    | _ => []
  go t

/-- Rewrite a visible reference to an import-gated type (`Sender`, `Channel.Sender`) to its internal
    name, and reject one whose module is not imported. User types with the same name pass through. -/
private def resolveGatedTypeName (typeLookup : String -> Option String) (te : TyExpr) :
    Except TypeError TyExpr :=
  match te with
  | .con name lts args sp =>
    match typeLookup name with
    | some canon =>
      .ok (if canon.startsWith gatedPrimTypePrefix then .con canon lts args sp else te)
    | none =>
      match builtinModuleOfType? name with
      | some b =>
        .error { span := sp, message := s!"unknown type `{name}` (add `import {b.moduleName} exposing ({name})`)" }
      | none => .ok te
  | _ => .ok te

private def parseTyExprToInfer (tenv : TypeEnv) (typeLookup : String -> Option String)
    (tvMap : List (String × Nat)) (allowedLifetimes : Option (List String))
    (defaultReturnLt? : Option String) (t : TyExpr)
    (allowLinearVar : Bool := false) : Except TypeError InferTy := do
  let resolveLifetime (allowedLts : Option (List String)) (isReturnPos : Bool)
      (retLt? : Option String) (inScopeLts : List String) (elidIdx : Nat)
      (lt? : Option String) (sp : Span) (kindLabel : String) : Except TypeError (String × Nat) := do
    match lt? with
    | some lt =>
      match allowedLts with
      | some allowed =>
        if !allowed.contains lt then
          throw { span := sp, message := s!"undeclared lifetime `'{lt}` in type declaration" }
        pure (lt, elidIdx)
      | none =>
        if isReturnPos && !inScopeLts.contains lt then
          throw { span := sp, message := s!"undeclared return lifetime `'{lt}` (must appear in a parameter type)" }
        pure (lt, elidIdx)
    | none =>
      match allowedLts with
      | some _ =>
        throw { span := sp, message := s!"{kindLabel} in `data` or `record` declarations must name an explicit lifetime (e.g. `&'a T` / `Slice 'a T` / `StrSlice 'a`)" }
      | none =>
        if isReturnPos then
          match retLt? with
          | some rlt => pure (rlt, elidIdx)
          | none =>
            throw { span := sp, message := "ambiguous or missing lifetime on returned borrow or slice (annotate explicitly with `'a`)" }
        else
          pure (s!"_elid{elidIdx}", elidIdx + 1)
  let rec dedupLts : List String -> List String
    | [] => []
    | x :: xs => let r := dedupLts xs; if r.contains x then r else x :: r
  let rec hasDupLts : List String -> Bool
    | [] => false
    | x :: xs => xs.contains x || hasDupLts xs
  let rec go (fuel : Nat) (elidIdx : Nat) (allowedLts : Option (List String))
      (retLt? : Option String) (isReturnPos : Bool) (isTopFn : Bool)
      (inScopeLts : List String) (te : TyExpr) :
      Except TypeError (InferTy × Nat) := do
    match fuel with
    | 0 => throw { span := te.span, message := "type expression nesting too deep" }
    | fuel' + 1 =>
      let te <- resolveGatedTypeName typeLookup te
      match te with
      | .unit _ => return (.unit, elidIdx)
      | .paren inner _ => go fuel' elidIdx allowedLts retLt? isReturnPos isTopFn inScopeLts inner
      | .var name isLin sp =>
        if isLin && !allowLinearVar then
          throw { span := sp, message := s!"`linear` type-variable kind annotation `{name}` is only allowed in top-level function type signatures" }
        match tvMap.find? (fun (n, _) => n == name) with
        | some (_, id) => return (.tVar id, elidIdx)
        | none => throw { span := sp, message := s!"unbound type variable `{name}`" }
      | .borrow lt? inner sp =>
        let (resolvedLt, nextIdx) <- resolveLifetime allowedLts isReturnPos retLt? inScopeLts elidIdx lt? sp "borrows"
        let (cInner, nextIdx2) <- go fuel' nextIdx allowedLts retLt? isReturnPos false inScopeLts inner
        return (.borrow resolvedLt cInner, nextIdx2)
      | .tuple es _ =>
        let mut idx := elidIdx
        let mut out : List InferTy := []
        for e in es do
          let (ce, idx') <- go fuel' idx allowedLts retLt? isReturnPos false inScopeLts e
          out := out ++ [ce]
          idx := idx'
        return (.tuple out, idx)
      | .con "Int" [] [] _ => return (.int, elidIdx)
      | .con "Int32" [] [] _ => return (.int32, elidIdx)
      | .con "UInt32" [] [] _ => return (.uint32, elidIdx)
      | .con "UInt64" [] [] _ => return (.uint64, elidIdx)
      | .con "Byte" [] [] _ => return (.byte, elidIdx)
      | .con "Float" [] [] _ => return (.float, elidIdx)
      | .con "Float32" [] [] _ => return (.float32, elidIdx)
      | .con "Vec2" [] [] _ => return (.vec2, elidIdx)
      | .con "Vec3" [] [] _ => return (.vec3, elidIdx)
      | .con "Vec4" [] [] _ => return (.vec4, elidIdx)
      | .con "Bool" [] [] _ => return (.bool, elidIdx)
      | .con "Char" [] [] _ => return (.char, elidIdx)
      | .con "String" [] [] _ => return (.string, elidIdx)
      | .con "Unit" [] [] _ => return (.unit, elidIdx)
      | .con "Console" [] [] _ => return (.console, elidIdx)
      | .con "File" [] [] _ => return (.file, elidIdx)
      | .con "%Scope" [] [] _ => return (.scope, elidIdx)
      | .con "Array" [] [elem] _ =>
        let (ce, idx') <- go fuel' elidIdx allowedLts retLt? isReturnPos false inScopeLts elem
        return (.array ce, idx')
      | .con "Array" _ args sp =>
        throw { span := sp, message := s!"`Array` expects 1 type argument, got {args.length}" }
      | .con "Slice" lts [elem] sp =>
        if lts.length > 1 then
          throw { span := sp, message := s!"`Slice` expects at most 1 lifetime parameter, got {lts.length}" }
        let (resolvedLt, nextIdx) <- resolveLifetime allowedLts isReturnPos retLt? inScopeLts elidIdx lts.head? sp "`Slice`"
        let (ce, idx') <- go fuel' nextIdx allowedLts retLt? isReturnPos false inScopeLts elem
        return (.slice resolvedLt ce, idx')
      | .con "Slice" _ args sp =>
        throw { span := sp, message := s!"`Slice` expects 1 type argument (and optional lifetime `'a`), got {args.length}" }
      | .con "StrSlice" lts [] sp =>
        if lts.length > 1 then
          throw { span := sp, message := s!"`StrSlice` expects at most 1 lifetime parameter, got {lts.length}" }
        let (resolvedLt, nextIdx) <- resolveLifetime allowedLts isReturnPos retLt? inScopeLts elidIdx lts.head? sp "`StrSlice`"
        return (.strSlice resolvedLt, nextIdx)
      | .con "StrSlice" _ args sp =>
        throw { span := sp, message := s!"`StrSlice` expects 0 type arguments (and optional lifetime `'a`), got {args.length}" }
      | .con "Box" [] [elem] _ =>
        let (ce, idx') <- go fuel' elidIdx allowedLts retLt? isReturnPos false inScopeLts elem
        return (.box ce, idx')
      | .con "Box" _ args sp =>
        throw { span := sp, message := s!"`Box` expects 1 type argument, got {args.length}" }
      | .con "%Arena" [] [elem] _ =>
        let (ce, idx') <- go fuel' elidIdx allowedLts retLt? isReturnPos false inScopeLts elem
        return (.arena ce, idx')
      | .con "%Arena" _ args sp =>
        throw { span := sp, message := s!"`Arena` expects 1 type argument, got {args.length}" }
      | .con "%ArenaId" [] [elem] _ =>
        let (ce, idx') <- go fuel' elidIdx allowedLts retLt? isReturnPos false inScopeLts elem
        return (.arenaId ce, idx')
      | .con "%ArenaId" _ args sp =>
        throw { span := sp, message := s!"`ArenaId` expects 1 type argument, got {args.length}" }
      | .con "%SlotMap" [] [elem] _ =>
        let (ce, idx') <- go fuel' elidIdx allowedLts retLt? isReturnPos false inScopeLts elem
        return (.slotMap ce, idx')
      | .con "%SlotMap" _ args sp =>
        throw { span := sp, message := s!"`SlotMap` expects 1 type argument, got {args.length}" }
      | .con "%SlotId" [] [elem] _ =>
        let (ce, idx') <- go fuel' elidIdx allowedLts retLt? isReturnPos false inScopeLts elem
        return (.slotId ce, idx')
      | .con "%SlotId" _ args sp =>
        throw { span := sp, message := s!"`SlotId` expects 1 type argument, got {args.length}" }
      | .con "%CompactSlotMap" [] [elem] _ =>
        let (ce, idx') <- go fuel' elidIdx allowedLts retLt? isReturnPos false inScopeLts elem
        return (.compactSlotMap ce, idx')
      | .con "%CompactSlotMap" _ args sp =>
        throw { span := sp, message := s!"`CompactSlotMap` expects 1 type argument, got {args.length}" }
      | .con "%CompactSlotId" [] [elem] _ =>
        let (ce, idx') <- go fuel' elidIdx allowedLts retLt? isReturnPos false inScopeLts elem
        return (.compactSlotId ce, idx')
      | .con "%CompactSlotId" _ args sp =>
        throw { span := sp, message := s!"`CompactSlotId` expects 1 type argument, got {args.length}" }
      | .con "%SecondaryMap" [] [keyT, valT] _ =>
        let (ck, idx1) <- go fuel' elidIdx allowedLts retLt? isReturnPos false inScopeLts keyT
        let (cv, idx2) <- go fuel' idx1 allowedLts retLt? isReturnPos false inScopeLts valT
        return (.secondaryMap ck cv, idx2)
      | .con "%SecondaryMap" _ args sp =>
        throw { span := sp, message := s!"`SecondaryMap` expects 2 type arguments, got {args.length}" }
      | .con "%CompactSecondaryMap" [] [keyT, valT] _ =>
        let (ck, idx1) <- go fuel' elidIdx allowedLts retLt? isReturnPos false inScopeLts keyT
        let (cv, idx2) <- go fuel' idx1 allowedLts retLt? isReturnPos false inScopeLts valT
        return (.compactSecondaryMap ck cv, idx2)
      | .con "%CompactSecondaryMap" _ args sp =>
        throw { span := sp, message := s!"`CompactSecondaryMap` expects 2 type arguments, got {args.length}" }
      | .con "%GcArena" [] [elem] _ =>
        let (ce, idx') <- go fuel' elidIdx allowedLts retLt? isReturnPos false inScopeLts elem
        return (.gcArena ce, idx')
      | .con "%GcArena" _ args sp =>
        throw { span := sp, message := s!"`GcArena` expects 1 type argument, got {args.length}" }
      | .con "%GcId" [] [elem] _ =>
        let (ce, idx') <- go fuel' elidIdx allowedLts retLt? isReturnPos false inScopeLts elem
        return (.gcId ce, idx')
      | .con "%GcId" _ args sp =>
        throw { span := sp, message := s!"`GcId` expects 1 type argument, got {args.length}" }
      | .con "%Sender" [] [elem] _ =>
        let (ce, idx') <- go fuel' elidIdx allowedLts retLt? isReturnPos false inScopeLts elem
        return (.sender ce, idx')
      | .con "%Sender" _ args sp =>
        throw { span := sp, message := s!"`Sender` expects 1 type argument, got {args.length}" }
      | .con "%Receiver" [] [elem] _ =>
        let (ce, idx') <- go fuel' elidIdx allowedLts retLt? isReturnPos false inScopeLts elem
        return (.receiver ce, idx')
      | .con "%Receiver" _ args sp =>
        throw { span := sp, message := s!"`Receiver` expects 1 type argument, got {args.length}" }
      | .con "%Reply" [] [elem] _ =>
        let (ce, idx') <- go fuel' elidIdx allowedLts retLt? isReturnPos false inScopeLts elem
        return (.reply ce, idx')
      | .con "%Reply" _ args sp =>
        throw { span := sp, message := s!"`Reply` expects 1 type argument, got {args.length}" }
      | .con "%Awaiter" [] [elem] _ =>
        let (ce, idx') <- go fuel' elidIdx allowedLts retLt? isReturnPos false inScopeLts elem
        return (.awaiter ce, idx')
      | .con "%Awaiter" _ args sp =>
        throw { span := sp, message := s!"`Awaiter` expects 1 type argument, got {args.length}" }
      | .con "%ReqSender" [] [reqT, respT] _ =>
        let (cq, idx1) <- go fuel' elidIdx allowedLts retLt? isReturnPos false inScopeLts reqT
        let (cr, idx2) <- go fuel' idx1 allowedLts retLt? isReturnPos false inScopeLts respT
        return (.reqSender cq cr, idx2)
      | .con "%ReqSender" _ args sp =>
        throw { span := sp, message := s!"`ReqSender` expects 2 type arguments, got {args.length}" }
      | .con "%ReqReceiver" [] [reqT, respT] _ =>
        let (cq, idx1) <- go fuel' elidIdx allowedLts retLt? isReturnPos false inScopeLts reqT
        let (cr, idx2) <- go fuel' idx1 allowedLts retLt? isReturnPos false inScopeLts respT
        return (.reqReceiver cq cr, idx2)
      | .con "%ReqReceiver" _ args sp =>
        throw { span := sp, message := s!"`ReqReceiver` expects 2 type arguments, got {args.length}" }
      | .con name lts args sp =>
        let canonName := match typeLookup name with | some c => c | none => name
        let expectedInfo? : Option (Nat × Nat) :=
          match tenv.findAdt canonName with
          | some a => some (a.lifetimeParams.length, a.typeParams.length)
          | none =>
            match tenv.findRecord canonName with
            | some r => some (r.lifetimeParams.length, r.typeParams.length)
            | none => none
        match expectedInfo? with
        | none => throw { span := sp, message := s!"unknown type `{name}`" }
        | some (expLts, expArgs) =>
          if lts.length != expLts then
            throw { span := sp, message := s!"type `{name}` expects {expLts} lifetime parameter(s), got {lts.length}" }
          if args.length != expArgs then
            throw { span := sp, message := s!"type `{name}` expects {expArgs} type argument(s), got {args.length}" }
          for lt in lts do
            match allowedLts with
            | some allowed =>
              if !allowed.contains lt then
                throw { span := sp, message := s!"undeclared lifetime `'{lt}` in type declaration" }
            | none =>
              if isReturnPos && !inScopeLts.contains lt then
                throw { span := sp, message := s!"undeclared return lifetime `'{lt}` (must appear in a parameter type)" }
          let mut idx := elidIdx
          let mut cargs : List InferTy := []
          for a in args do
            let (ca, idx') <- go fuel' idx allowedLts retLt? isReturnPos false inScopeLts a
            cargs := cargs ++ [ca]
            idx := idx'
          return (.con canonName lts cargs, idx)
      | .forallLt boundLts body sp =>
        if hasDupLts boundLts then
          throw { span := sp, message := "duplicate lifetime parameter in `forall`" }
        let rec unwrapP : TyExpr -> TyExpr
          | .paren inner _ => unwrapP inner
          | other => other
        match unwrapP body with
        | .arrow a b _ =>
          let rec collectForallChain (f : Nat) (cur : TyExpr) : List TyExpr × TyExpr :=
            match f with
            | 0 => ([], cur)
            | f' + 1 =>
              match cur with
              | .arrow lhs rhs _ =>
                let (ps, r) := collectForallChain f' rhs
                (lhs :: ps, r)
              | other => ([], other)
          let (restPs, retTe) := collectForallChain 64 b
          let paramTes := a :: restPs
          let ownExplicitLts := boundLts ++ paramTes.foldl (fun acc p => acc ++ collectExplicitLts p) []
          let retHasElided := (countElidedBorrows retTe).any Option.isNone
          let innerAllowed := allowedLts.map (· ++ boundLts)
          let mut idx := elidIdx
          let mut cParams : List InferTy := []
          for p in paramTes do
            let (cp, idx') <- go fuel' idx innerAllowed none false false (inScopeLts ++ ownExplicitLts) p
            cParams := cParams ++ [cp]
            idx := idx'
          let actualOuterBorrows := cParams.foldl (fun acc cp => acc ++ collectInferOuterBorrows cp) []
          let singleInputLt? : Option String :=
            match actualOuterBorrows with
            | [lt] => some lt
            | _ => none
          if retHasElided && singleInputLt?.isNone then
            throw { span := retTe.span, message := "cannot elide returned borrow lifetime (including Slice/StrSlice; requires exactly 1 input borrow/slice; annotate explicitly with `'a`)" }
          let nextRetLt? := if retHasElided then singleInputLt? else retLt?
          let (cRet, idxEnd) <- go fuel' idx innerAllowed nextRetLt? true false (inScopeLts ++ ownExplicitLts) retTe
          let autoElids := actualOuterBorrows.filter (fun l => l.startsWith "_elid")
          let hrLts := if isTopFn then [] else dedupLts (boundLts ++ autoElids)
          return (.fn cParams cRet hrLts, idxEnd)
        | _ =>
          throw { span := sp, message := "`forall` lifetime quantification may only wrap a function type (`forall 'a. ... -> ...`)" }
      | .arrow a b _ =>
        let rec collectChain (f : Nat) (cur : TyExpr) : List TyExpr × TyExpr :=
          match f with
          | 0 => ([], cur)
          | f' + 1 =>
            match cur with
            | .arrow lhs rhs _ =>
              let (ps, r) := collectChain f' rhs
              (lhs :: ps, r)
            | other => ([], other)
        let (restPs, retTe) := collectChain 64 b
        let paramTes := a :: restPs
        let ownExplicitLts := paramTes.foldl (fun acc p => acc ++ collectExplicitLts p) []
        let retHasElided := (countElidedBorrows retTe).any Option.isNone
        let mut idx := elidIdx
        let mut cParams : List InferTy := []
        for p in paramTes do
          let (cp, idx') <- go fuel' idx allowedLts none false false (inScopeLts ++ ownExplicitLts) p
          cParams := cParams ++ [cp]
          idx := idx'
        -- Determine the sole outer input borrow lifetime AFTER translating parameters so any
        -- nested function-type parameter (`(&String -> Int) -> &String -> &String`) cannot skew `_elidK`.
        let actualOuterBorrows := cParams.foldl (fun acc cp => acc ++ collectInferOuterBorrows cp) []
        let singleInputLt? : Option String :=
          match actualOuterBorrows with
          | [lt] => some lt
          | _ => none
        if retHasElided && singleInputLt?.isNone then
          throw { span := retTe.span, message := "cannot elide returned borrow lifetime (including Slice/StrSlice; requires exactly 1 input borrow/slice; annotate explicitly with `'a`)" }
        let nextRetLt? := if retHasElided then singleInputLt? else retLt?
        let (cRet, idxEnd) <- go fuel' idx allowedLts nextRetLt? true false (inScopeLts ++ ownExplicitLts) retTe
        let autoElids := actualOuterBorrows.filter (fun l => l.startsWith "_elid")
        let hrLts := if isTopFn then [] else dedupLts autoElids
        return (.fn cParams cRet hrLts, idxEnd)
  let initIsRet :=
    match allowedLifetimes with
    | some _ => false
    | none =>
      match t with
      | .arrow _ _ _ | .forallLt _ _ _ => false
      | _ => true
  let initIsTopFn := allowedLifetimes.isNone
  let (res, _) <- go 128 0 allowedLifetimes defaultReturnLt? initIsRet initIsTopFn [] t
  return res

private structure HoleRecord where
  label : Option String
  expected : InferTy
  env : List (String × InferTy)
  span : Span

private structure EqConstraint where
  ty : InferTy
  span : Span

private structure AffineKindConstraint where
  ty : InferTy
  span : Span

private inductive NumOpKind where
  | arith (opName : String)
  | intMod
  | ordered (opName : String)
  | signedNeg

private structure NumOpConstraint where
  kind : NumOpKind
  ty : InferTy
  span : Span

/-- Reserved parameter suffix; unavailable to source binders. Also used by the Isar parser. -/
def loopParamSuffix : String := "$slot"

private structure LocalBinding where
  id : Nat
  name : String
  ty : InferTy
  span : Span

  -- The source spelling can be shadowed, but an implicit carry always denotes this parameter.
  internalName : Option String := none

private def LocalBinding.ref (b : LocalBinding) : String := b.internalName.getD b.name

private structure ImportScope where
  aliasName : String
  modName : String
  iface : ModuleInterface
  exposingItems : List ExportItem
  builtin? : Option BuiltinModule := none -- set for compiler-implemented modules (`Std.Channel`)

/-- Interface of a compiler-implemented module. Its functions are resolved by `lookupBuiltin?`. -/
private def builtinModuleInterface (b : BuiltinModule) (sp : Span) : ModuleInterface :=
  { name := b.moduleName
  , layer := b.layer
  , exports := b.types.map (fun (n, isOpen) =>
      { name := n, kind := if isOpen then .openType else .opaqueType, span := sp })
  , adts := preludeTypeEnv.adts.filter (fun a => b.types.any (fun (n, _) => n == a.name))
  , records := []
  , fnSchemes := [] }

/-- Join a compiler-implemented module with the interface of its library file. -/
private def ModuleInterface.withLibrary (b lib : ModuleInterface) : ModuleInterface :=
  { b with
    exports := b.exports ++ lib.exports, adts := b.adts ++ lib.adts, records := b.records ++ lib.records
    fnSchemes := b.fnSchemes ++ lib.fnSchemes
    transitiveAdts := b.transitiveAdts ++ lib.transitiveAdts
    transitiveRecords := b.transitiveRecords ++ lib.transitiveRecords }

/-- Canonical name for a type provided by a compiler-implemented module: its prelude ADT name when it
    is an ADT (`TryRecv`), otherwise the internal name of its dedicated `InferTy` constructor. -/
private def builtinModuleTypeCanon? (b : BuiltinModule) (tyName : String) : Option String :=
  if !b.types.any (fun (n, _) => n == tyName) then none
  else if (preludeTypeEnv.findAdt tyName).isSome then some tyName
  else some (gatedPrimTypePrefix ++ tyName)

private structure TCState where
  nextVar : Nat
  nextBindId : Nat
  rigidVars : List Nat
  linearRigidVars : List Nat
  subst : Subst
  usedBinds : List Nat
  usedImports : List String -- module names referenced
  usedExposed : List (String × String) := [] -- `(modName, exposingItemName)` referenced
  holes : List HoleRecord
  eqChecks : List EqConstraint
  ordChecks : List EqConstraint := []
  hashChecks : List EqConstraint := []
  affineChecks : List AffineKindConstraint
  numChecks : List NumOpConstraint := []
  -- Private loop helpers share the enclosing declaration's inference substitution.
  loops : List (String × TFn) := []
  loopCopies : List LocalBinding := []

/-- Peel ALL outer `.borrow` layers from a resolved `InferTy`, returning the innermost explicit
    lifetime (if any) and the underlying non-borrow type. -/
private def peelBorrows (fuel : Nat) (s : Subst) (t : InferTy) : Option String × InferTy :=
  match fuel with
  | 0 => (none, applySubst s t)
  | fuel' + 1 =>
    match applySubst s t with
    | .borrow lt inner =>
      let (innerLt?, base) := peelBorrows fuel' s inner
      (some (innerLt?.getD lt), base)
    | other => (none, other)

private def freshTyVar (st : TCState) : InferTy × TCState :=
  (.tVar st.nextVar, { st with nextVar := st.nextVar + 1 })

private def freshTyVars (n : Nat) (st : TCState) : List InferTy × TCState :=
  let rec go (k : Nat) (acc : List InferTy) (s : TCState) : List InferTy × TCState :=
    match k with
    | 0 => (acc.reverse, s)
    | k' + 1 =>
      let (v, s') := freshTyVar s
      go k' (v :: acc) s'
  go n [] st

private def freshBind (name : String) (ty : InferTy) (span : Span) (st : TCState) :
    LocalBinding × TCState :=
  ({ id := st.nextBindId, name := name, ty := ty, span := span },
   { st with nextBindId := st.nextBindId + 1 })

private def lookupLocal (name : String) : List LocalBinding -> Option LocalBinding
  | [] => none
  | b :: rest => if b.name == name || b.ref == name then some b else lookupLocal name rest

private def lookupTopScheme (name : String) : List (String × String × Scheme) -> Option (String × Scheme)
  | [] => none
  | (surf, canon, sc) :: rest => if surf == name then some (canon, sc) else lookupTopScheme name rest

private def checkUnused (bindings : List LocalBinding) (st : TCState) : Except TypeError Unit := do
  for b in bindings do
    if !isIgnoredName b.name && !st.usedBinds.contains b.id then
      throw { span := b.span, message := s!"unused binding `{b.name}` (prefix with `_` to ignore)" }

private def instantiateScheme (sp : Span) (sc : Scheme) (st : TCState) :
    (InferTy × List InferTy) × TCState :=
  let (freshArgs, st1) := freshTyVars sc.quantVars.length st
  let mapping := sc.quantVars.zip freshArgs
  let instTy := substVars mapping sc.ty
  let newEqs := sc.eqVars.filterMap fun ev =>
    match mapping.find? (fun (k, _) => k == ev) with
    | some (_, tv) => some { ty := tv, span := sp : EqConstraint }
    | none => none
  let newOrds := sc.ordVars.filterMap fun ov =>
    match mapping.find? (fun (k, _) => k == ov) with
    | some (_, tv) => some { ty := tv, span := sp : EqConstraint }
    | none => none
  let newHashes := sc.hashVars.filterMap fun hv =>
    match mapping.find? (fun (k, _) => k == hv) with
    | some (_, tv) => some { ty := tv, span := sp : EqConstraint }
    | none => none
  -- Any quantified var NOT in `sc.linearVars` requires non-linear (`Affine`/`Copy`) argument!
  let newAffs := (sc.quantVars.zip freshArgs).filterMap fun (qv, tv) =>
    if sc.linearVars.contains qv then none
    else some { ty := tv, span := sp : AffineKindConstraint }
  ((instTy, freshArgs), { st1 with
    eqChecks := newEqs ++ st1.eqChecks
    ordChecks := newOrds ++ st1.ordChecks
    hashChecks := newHashes ++ st1.hashChecks
    affineChecks := newAffs ++ st1.affineChecks })

def checkTypeSatisfiesEq (tenv : TypeEnv) (sp : Span) (s : Subst)
    (allowVars : Bool) (t : InferTy) : Except TypeError (List Nat) :=
  let rec go (fuel : Nat) (ty : InferTy) : Except TypeError (List Nat) := do
    match fuel with
    | 0 => throw { span := sp, message := "Eq constraint check depth exceeded" }
    | fuel' + 1 =>
      match applySubst s ty with
      | .int | .int32 | .uint32 | .uint64 | .byte | .float | .float32
      | .vec2 | .vec3 | .vec4 | .bool | .char | .string | .unit
      | .arenaId _ | .slotId _ | .compactSlotId _ | .gcId _ => return []
      | .console | .file | .scope
      | .sender _ | .receiver _ | .reply _ | .awaiter _ | .reqSender _ _ | .reqReceiver _ _ =>
        throw { span := sp, message := "linear IO/concurrency capability types do not satisfy `Eq`" }
      | .borrow _ inner | .slice _ inner => go fuel' inner
      | .strSlice _ => return []
      | .array elem | .box elem => go fuel' elem
      | .arena _ | .slotMap _ | .compactSlotMap _ | .secondaryMap _ _ | .compactSecondaryMap _ _ | .gcArena _ =>
        throw { span := sp, message := "heap arena/slot-map containers do not satisfy `Eq`" }
      | .tVar id =>
        if allowVars then return [id]
        else throw { span := sp, message := s!"cannot verify `Eq` for unresolved type `?t{id}`" }
      | .fn _ _ _ =>
        throw { span := sp, message := "function types do not satisfy `Eq` (cannot compare with `==` or `!=`)" }
      | .tuple es =>
        let mut vs : List Nat := []
        for e in es do
          let ev <- go fuel' e
          for v in ev do if !vs.contains v then vs := vs ++ [v]
        return vs
      | .con name _ args =>
        let hasEq :=
          match tenv.findAdt name with
          | some a => a.hasEq && !a.isLinear
          | none =>
            match tenv.findRecord name with
            | some r => r.hasEq && !r.isLinear
            | none => false
        if !hasEq then
          throw { span := sp, message := s!"type `{name}` does not opt in to `Eq` (add `deriving (Eq)`)" }
        let mut vs : List Nat := []
        for a in args do
          let av <- go fuel' a
          for v in av do if !vs.contains v then vs := vs ++ [v]
        return vs
  go 64 t

def checkTypeSatisfiesOrd (tenv : TypeEnv) (sp : Span) (s : Subst)
    (allowVars : Bool) (t : InferTy) : Except TypeError (List Nat) :=
  let rec go (fuel : Nat) (ty : InferTy) : Except TypeError (List Nat) := do
    match fuel with
    | 0 => throw { span := sp, message := "Ord constraint check depth exceeded" }
    | fuel' + 1 =>
      match applySubst s ty with
      | .int | .int32 | .uint32 | .uint64 | .byte | .float | .float32
      | .bool | .char | .string | .strSlice _ | .unit
      | .arenaId _ | .slotId _ | .compactSlotId _ | .gcId _ => return []
      | .console | .file | .scope
      | .sender _ | .receiver _ | .reply _ | .awaiter _ | .reqSender _ _ | .reqReceiver _ _ =>
        throw { span := sp, message := "linear IO/concurrency capability types do not satisfy `Ord`" }
      | .vec2 | .vec3 | .vec4 =>
        throw { span := sp, message := s!"SIMD vector type `{(applySubst s ty).render}` does not satisfy `Ord`" }
      | .borrow _ inner | .slice _ inner | .array inner | .box inner => go fuel' inner
      | .arena _ | .slotMap _ | .compactSlotMap _ | .secondaryMap _ _ | .compactSecondaryMap _ _ | .gcArena _ =>
        throw { span := sp, message := "heap arena/slot-map containers do not satisfy `Ord`" }
      | .tVar id =>
        if allowVars then return [id]
        else throw { span := sp, message := s!"cannot verify `Ord` for unresolved type `?t{id}`" }
      | .fn _ _ _ =>
        throw { span := sp, message := "function types do not satisfy `Ord`" }
      | .tuple es =>
        let mut vs : List Nat := []
        for e in es do
          let ev <- go fuel' e
          for v in ev do if !vs.contains v then vs := vs ++ [v]
        return vs
      | .con name _ args =>
        let hasOrd :=
          match tenv.findAdt name with
          | some a => a.hasOrd && !a.isLinear
          | none =>
            match tenv.findRecord name with
            | some r => r.hasOrd && !r.isLinear
            | none => false
        if !hasOrd then
          throw { span := sp, message := s!"type `{name}` does not satisfy `Ord` (add `deriving (Ord)`)" }
        let mut vs : List Nat := []
        for a in args do
          let av <- go fuel' a
          for v in av do if !vs.contains v then vs := vs ++ [v]
        return vs
  go 64 t

def checkTypeSatisfiesHash (tenv : TypeEnv) (sp : Span) (s : Subst)
    (allowVars : Bool) (t : InferTy) : Except TypeError (List Nat) :=
  let rec go (fuel : Nat) (ty : InferTy) : Except TypeError (List Nat) := do
    match fuel with
    | 0 => throw { span := sp, message := "Hash constraint check depth exceeded" }
    | fuel' + 1 =>
      match applySubst s ty with
      | .int | .int32 | .uint32 | .uint64 | .byte | .float | .float32
      | .vec2 | .vec3 | .vec4 | .bool | .char | .string | .strSlice _ | .unit
      | .arenaId _ | .slotId _ | .compactSlotId _ | .gcId _ => return []
      | .console | .file | .scope
      | .sender _ | .receiver _ | .reply _ | .awaiter _ | .reqSender _ _ | .reqReceiver _ _ =>
        throw { span := sp, message := "linear IO/concurrency capability types do not satisfy `Hash`" }
      | .borrow _ inner | .slice _ inner | .array inner | .box inner => go fuel' inner
      | .arena _ | .slotMap _ | .compactSlotMap _ | .secondaryMap _ _ | .compactSecondaryMap _ _ | .gcArena _ =>
        throw { span := sp, message := "heap arena/slot-map containers do not satisfy `Hash`" }
      | .tVar id =>
        if allowVars then return [id]
        else throw { span := sp, message := s!"cannot verify `Hash` for unresolved type `?t{id}`" }
      | .fn _ _ _ =>
        throw { span := sp, message := "function types do not satisfy `Hash`" }
      | .tuple es =>
        let mut vs : List Nat := []
        for e in es do
          let ev <- go fuel' e
          for v in ev do if !vs.contains v then vs := vs ++ [v]
        return vs
      | .con name _ args =>
        let hasHash :=
          match tenv.findAdt name with
          | some a => a.hasHash && !a.isLinear
          | none =>
            match tenv.findRecord name with
            | some r => r.hasHash && !r.isLinear
            | none => false
        if !hasHash then
          throw { span := sp, message := s!"type `{name}` does not satisfy `Hash` (add `deriving (Hash)`)" }
        let mut vs : List Nat := []
        for a in args do
          let av <- go fuel' a
          for v in av do if !vs.contains v then vs := vs ++ [v]
        return vs
  go 64 t

/-- Compute projected field/sub-pattern type when matching or accessing through a read-only borrow `&'lt`.
    `Copy` fields yield owned `T`; non-`Copy` fields yield `&'lt T`. -/
private def borrowProjTy (tenv : TypeEnv) (linearVars : List Nat) (s : Subst)
    (lt? : Option String) (fieldTy : InferTy) : InferTy :=
  match lt? with
  | none => fieldTy
  | some lt =>
    match classifyOwnership tenv linearVars s fieldTy with
    | .copy => fieldTy
    | .affine | .linear => .borrow lt fieldTy

private def markImportUsed (modName : String) (st : TCState) : TCState :=
  if st.usedImports.contains modName then st else { st with usedImports := modName :: st.usedImports }

private def markExposedUsed (modName itemName : String) (st : TCState) : TCState :=
  let st1 := markImportUsed modName st
  if st1.usedExposed.contains (modName, itemName) then st1
  else { st1 with usedExposed := (modName, itemName) :: st1.usedExposed }

private def recordOriginUse (orig? : Option (String × Option String)) (st : TCState) : TCState :=
  match orig? with
  | none => st
  | some (mn, none) => markImportUsed mn st
  | some (mn, some exn) => markExposedUsed mn exn st

private def checkBuiltinLayer (curLayer : Layer) (op : BuiltinOp) (ns member : String) (sp : Span) :
    Except TypeError Unit :=
  if op.requiresShellLayer && !curLayer.allowsLinearIoAndPartial then
    .error { span := sp, message := s!"linear IO operation `{ns}.{member}` is only permitted in a `shell` module (found in `{curLayer.name}` module)" }
  else .ok ()

private def checkPat (fuel : Nat) (tenv : TypeEnv)
    (ctorLookup : String -> Option (AdtInfo × CtorInfo × Option (String × Option String)))
    (recLookup : String -> Option (RecordInfo × Option (String × Option String)))
    (irrefutableOnly : Bool) (borrowLt? : Option String) (pat : Pat) (expectedTy : InferTy) (st : TCState) :
    Except TypeError ((TPat × List LocalBinding) × TCState) := do
  match fuel with
  | 0 => throw { span := pat.span, message := "pattern nesting too deep" }
  | fuel' + 1 =>
    -- If matching through one or more borrows `&'lt ... inner`, unwrap inner type for structural matching!
    let (peeledLt?, matchTy) := peelBorrows 32 st.subst expectedTy
    let effLt? := match peeledLt? with | some lt => some lt | none => borrowLt?
    let wrapPatTy (baseTy : InferTy) : InferTy :=
      match peeledLt? with | some lt => .borrow lt baseTy | none => baseTy
    match pat with
    | .wild sp => return ((.wild expectedTy sp, []), st)
    | .var name sp =>
      -- Direct variable binding preserves `expectedTy` verbatim (never strips `&'a Copy` to `Copy`!).
      -- Sub-pattern projections (`.tuple`, `.ctor`, `.record`) apply `borrowProjTy` to their fields.
      let (b, st1) := freshBind name expectedTy sp st
      return ((.var name expectedTy sp, [b]), st1)
    | .unitLit sp =>
      let s' <- unify st.rigidVars sp matchTy .unit st.subst
      return ((.unitLit sp, []), { st with subst := s' })
    | .boolLit b sp =>
      if irrefutableOnly then
        throw { span := sp, message := "refutable boolean pattern is not allowed in `let`, function, or lambda parameter; use exhaustive `case`" }
      let s' <- unify st.rigidVars sp matchTy .bool st.subst
      return ((.boolLit b sp, []), { st with subst := s' })
    | .intLit n sp =>
      if irrefutableOnly then
        throw { span := sp, message := "refutable integer pattern is not allowed in `let`, function, or lambda parameter; use exhaustive `case`" }
      let s' <- unify st.rigidVars sp matchTy .int st.subst
      return ((.intLit n sp, []), { st with subst := s' })
    | .fixedIntLit w n sp =>
      if irrefutableOnly then
        throw { span := sp, message := "refutable integer pattern is not allowed in `let`, function, or lambda parameter; use exhaustive `case`" }
      let wTy : InferTy := match w with
        | .i64 => .int | .i32 => .int32 | .u32 => .uint32 | .u64 => .uint64 | .u8 => .byte
      let s' <- unify st.rigidVars sp matchTy wTy st.subst
      return ((.fixedIntLit w n sp, []), { st with subst := s' })
    | .charLit c sp =>
      if irrefutableOnly then
        throw { span := sp, message := "refutable char pattern is not allowed in `let`, function, or lambda parameter; use exhaustive `case`" }
      let s' <- unify st.rigidVars sp matchTy .char st.subst
      return ((.charLit c sp, []), { st with subst := s' })
    | .tuple elems sp =>
      let (elemTys, st1) := freshTyVars elems.length st
      let s' <- unify st1.rigidVars sp matchTy (.tuple elemTys) st1.subst
      let mut curSt := { st1 with subst := s' }
      let mut tpats : List TPat := []
      let mut binds : List LocalBinding := []
      for (ep, ety) in elems.zip elemTys do
        let subExp := borrowProjTy tenv curSt.linearRigidVars curSt.subst effLt? ety
        let ((tp, bs), stNext) <- checkPat fuel' tenv ctorLookup recLookup irrefutableOnly effLt? ep subExp curSt
        curSt := stNext
        tpats := tpats ++ [tp]
        binds := bs ++ binds
      return ((.tuple tpats (wrapPatTy (.tuple elemTys)) sp, binds), curSt)
    | .ctor cname args sp =>
      match ctorLookup cname with
      | none => throw { span := sp, message := s!"unknown constructor `{cname}` (or its type is exported opaquely)" }
      | some (adt, cinfo, orig?) =>
        let stM := recordOriginUse orig? st
        if adt.isOpaqueExternal then
          throw { span := sp, message := s!"cannot pattern match on opaque type `{adt.displayName}`" }
        if irrefutableOnly && adt.ctors.length != 1 then
          throw { span := sp, message := s!"refutable constructor pattern `{cname}` (type `{adt.displayName}` has {adt.ctors.length} constructors) is not allowed in `let`, function, or lambda parameter; use exhaustive `case`" }
        if args.length != cinfo.fieldTys.length then
          throw { span := sp, message := s!"constructor `{cname}` expects {cinfo.fieldTys.length} field(s), got {args.length}" }
        let (instArgs, st1) := freshTyVars cinfo.typeParams.length stM
        let mapping := cinfo.typeParams.zip instArgs
        let resTy := InferTy.con cinfo.typeName cinfo.lifetimeParams instArgs
        let s' <- unify st1.rigidVars sp matchTy resTy st1.subst
        let mut curSt := { st1 with subst := s' }
        let mut tpats : List TPat := []
        let mut binds : List LocalBinding := []
        for (ap, fty) in args.zip cinfo.fieldTys do
          let instFty := substVars mapping fty
          let subExp := borrowProjTy tenv curSt.linearRigidVars curSt.subst effLt? instFty
          let ((tp, bs), stNext) <- checkPat fuel' tenv ctorLookup recLookup irrefutableOnly effLt? ap subExp curSt
          curSt := stNext
          tpats := tpats ++ [tp]
          binds := bs ++ binds
        return ((.ctor cinfo.name cinfo.typeName instArgs tpats (wrapPatTy resTy) sp, binds), curSt)
    | .record tname fields hasRest sp =>
      match recLookup tname with
      | none => throw { span := sp, message := s!"unknown record type `{tname}` (or it is exported opaquely)" }
      | some (rinfo, orig?) =>
        let stM := recordOriginUse orig? st
        if rinfo.isOpaqueExternal then
          throw { span := sp, message := s!"cannot destructure opaque record `{rinfo.displayName}`" }
        let (instArgs, st1) := freshTyVars rinfo.typeParams.length stM
        let mapping := rinfo.typeParams.zip instArgs
        let resTy := InferTy.con rinfo.name rinfo.lifetimeParams instArgs
        let s' <- unify st1.rigidVars sp matchTy resTy st1.subst
        let mut curSt := { st1 with subst := s' }
        let mut seenNames : List String := []
        let mut tfields : List (String × Nat × TPat) := []
        let mut binds : List LocalBinding := []
        for (fname, fpat) in fields do
          if seenNames.contains fname then
            throw { span := fpat.span, message := s!"duplicate field `{fname}` in record pattern `{tname}`" }
          seenNames := fname :: seenNames
          match rinfo.fields.findIdx? (fun (n, _) => n == fname) with
          | none => throw { span := fpat.span, message := s!"record `{tname}` has no field `{fname}`" }
          | some idx =>
            match rinfo.fields[idx]? with
            | none => throw { span := fpat.span, message := "internal record field index error" }
            | some (_, fty) =>
              let instFty := substVars mapping fty
              let subExp := borrowProjTy tenv curSt.linearRigidVars curSt.subst effLt? instFty
              let ((tp, bs), stNext) <- checkPat fuel' tenv ctorLookup recLookup irrefutableOnly effLt? fpat subExp curSt
              curSt := stNext
              tfields := tfields ++ [(fname, idx, tp)]
              binds := bs ++ binds
        let mut omittedIndices : List Nat := []
        let mut idx : Nat := 0
        for (rfName, rfTy) in rinfo.fields do
          if !seenNames.contains rfName then
            if !hasRest then
              throw { span := sp, message := s!"record pattern `{tname}` is missing field `{rfName}` (list it explicitly or add `, ..`)" }
            else
              -- Reject `..` if an omitted field is `linear` (unless matching through a borrow),
              -- AND record deferred `affineChecks` for late unification (`a := File`)!
              if effLt?.isNone then
                let instFty := substVars mapping rfTy
                if classifyOwnership tenv curSt.linearRigidVars curSt.subst instFty == .linear then
                  throw { span := sp, message := s!"cannot ignore linear field `{rfName}` with `..` in record pattern `{tname}`" }
                curSt := { curSt with affineChecks := { ty := instFty, span := sp } :: curSt.affineChecks }
              omittedIndices := omittedIndices ++ [idx]
          idx := idx + 1
        return ((.record rinfo.name instArgs tfields omittedIndices (wrapPatTy resTy) sp, binds), curSt)

private def checkDuplicatePatVars (binds : List LocalBinding) : Except TypeError Unit := do
  let mut seen : List String := []
  for b in binds do
    if !isIgnoredName b.name then
      if seen.contains b.name then
        throw { span := b.span, message := s!"duplicate pattern binding `{b.name}`" }
      seen := b.name :: seen

private def inferToMColTy (fuel : Nat) (s : Subst) (t : InferTy) : MColTy :=
  match fuel with
  | 0 => .other
  | fuel' + 1 =>
    match applySubst s t with
    | .bool => .bool
    | .unit => .unit
    | .int => .int
    | .char => .char
    | .byte => .byte
    | .float => .float
    | .borrow _ inner => inferToMColTy fuel' s inner
    | .tuple es => .tuple (es.map (inferToMColTy fuel' s))
    | .con n _ args => .nominal n (args.map (inferToMColTy fuel' s))
    | .string | .strSlice _ | .int32 | .uint32 | .uint64 | .float32 | .vec2 | .vec3 | .vec4
    | .array _ | .slice _ _ | .box _ | .arena _ | .arenaId _ | .slotMap _ | .slotId _ | .compactSlotMap _ | .compactSlotId _ | .secondaryMap _ _ | .compactSecondaryMap _ _ | .gcArena _ | .gcId _
    | .console | .file | .scope | .sender _ | .receiver _ | .reply _ | .awaiter _ | .reqSender _ _ | .reqReceiver _ _
    | .fn _ _ _ | .tVar _ => .other

private def tpatToMPat (fuel : Nat) (tenv : TypeEnv) (sp : Span) (p : TPat) :
    Except TypeError MPat :=
  match fuel with
  | 0 => .error { span := sp, message := "pattern exhaustiveness lowering depth exceeded" }
  | fuel' + 1 =>
    match p with
    | .wild _ _ | .var _ _ _ => .ok .wild
    | .boolLit b _ => .ok (.con (.boolLit b) [])
    | .intLit n _ => .ok (.con (.intLit n) [])
    | .fixedIntLit _ n _ => .ok (.con (.intLit n) [])
    | .charLit c _ => .ok (.con (.charLit c) [])
    | .unitLit _ => .ok (.con .unitLit [])
    | .tuple es _ _ => do
      let ms <- es.mapM (tpatToMPat fuel' tenv sp)
      .ok (.con (.tuple es.length) ms)
    | .ctor cname _ _ args _ _ => do
      let ms <- args.mapM (tpatToMPat fuel' tenv sp)
      .ok (.con (.adtCtor cname args.length) ms)
    | .record tname _ fields _ _ psp =>
      match tenv.findRecord tname with
      | none => .error { span := psp, message := s!"internal error: unknown record `{tname}` during exhaustiveness check" }
      | some rinfo => do
        let fnames := rinfo.fields.map Prod.fst
        let orderedArgs <- fnames.mapM fun fn =>
          match fields.find? (fun (n, _, _) => n == fn) with
          | some (_, _, subP) => tpatToMPat fuel' tenv psp subP
          | none => .ok .wild
        .ok (.con (.recordCtor rinfo.displayName fnames) orderedArgs)

private def substInferToMCol (paramMap : List (Nat × MColTy)) : InferTy -> MColTy
  | .tVar id =>
    match paramMap.find? (fun (k, _) => k == id) with
    | some (_, mt) => mt
    | none => .other
  | .bool => .bool
  | .unit => .unit
  | .int => .int
  | .char => .char
  | .byte => .byte
  | .float => .float
  | .borrow _ inner => substInferToMCol paramMap inner
  | .tuple es => .tuple (es.map (substInferToMCol paramMap))
  | .con n _ as => .nominal n (as.map (substInferToMCol paramMap))
  | .string | .strSlice _ | .int32 | .uint32 | .uint64 | .float32 | .vec2 | .vec3 | .vec4
  | .array _ | .slice _ _ | .box _ | .arena _ | .arenaId _ | .slotMap _ | .slotId _ | .compactSlotMap _ | .compactSlotId _ | .secondaryMap _ _ | .compactSecondaryMap _ _ | .gcArena _ | .gcId _
  | .console | .file | .scope | .sender _ | .receiver _ | .reply _ | .awaiter _ | .reqSender _ _ | .reqReceiver _ _
  | .fn _ _ _ => .other

private def buildMarangetOracle (tenv : TypeEnv) : MarangetOracle :=
  { sigOf := fun colTy =>
      match colTy with
      | .bool => .finite [.boolLit true, .boolLit false]
      | .unit => .finite [.unitLit]
      | .tuple es => .finite [.tuple es.length]
      | .nominal name _ =>
        match tenv.findAdt name with
        | some adt => .finite (adt.ctors.map (fun c => .adtCtor c.name c.fieldTys.length))
        | none =>
          match tenv.findRecord name with
          | some r => .finite [.recordCtor r.displayName (r.fields.map Prod.fst)]
          | none => .infinite
      | .int | .char | .byte | .float | .other => .infinite
  , argTysOf := fun colTy c =>
      match colTy, c with
      | .tuple es, .tuple _ => es
      | .nominal name tyArgs, .adtCtor cname _ =>
        match tenv.findAdt name with
        | some adt =>
          match adt.ctors.find? (fun ci => ci.name == cname) with
          | some ci => ci.fieldTys.map (substInferToMCol (adt.typeParams.zip tyArgs))
          | none => []
        | none => []
      | .nominal name tyArgs, .recordCtor _ _ =>
        match tenv.findRecord name with
        | some r => r.fields.map (fun (_, fty) => substInferToMCol (r.typeParams.zip tyArgs) fty)
        | none => []
      | _, _ => []
  }

private def checkGuardExhaustiveness (guards : List GuardBranch) (span : Span) :
    Except TypeError Unit := do
  match guards with
  | [] => throw { span := span, message := "guard block must contain at least one branch" }
  | _ =>
    let rec walk : List GuardBranch -> Except TypeError Unit
      | [] => .ok ()
      | [last] =>
        match last.cond with
        | none => .ok ()
        | some _ =>
          throw { span := last.span, message := "guard block is not exhaustive: final branch must be `| otherwise -> ...`" }
      | g :: rest =>
        match g.cond with
        | none =>
          throw { span := g.span, message := "`otherwise` must be the final guard branch (subsequent guards are unreachable)" }
        | some _ => walk rest
    walk guards

private def collectAppSpine : Expr -> List Expr -> Expr × List Expr
  | .app f a _, acc => collectAppSpine f (a :: acc)
  | head, acc => (head, acc)

/-- The size of the vector whose component a field step reads or replaces, if it is not a record field. -/
def vecDim? (recName : String) : Option Nat :=
  match recName with
  | "$Vec2" => some 2
  | "$Vec3" => some 3
  | "$Vec4" => some 4
  | _ => none

private def resolveRecordField (tenv : TypeEnv) (linearVars : List Nat) (sp : Span)
    (targetTy : InferTy) (fieldName : String) (s : Subst) :
    Except TypeError (Bool × ResolvedFieldStep) := do
  let (borrowLt?, unwrapped) := peelBorrows 32 s targetTy
  let viaBorrow := borrowLt?.isSome
  match unwrapped with
  | .vec2 =>
    match fieldName with
    | "x" => return (viaBorrow, { recName := "$Vec2", recArgs := [], fieldName := "x", fieldIdx := 0, fieldTy := .float32 })
    | "y" => return (viaBorrow, { recName := "$Vec2", recArgs := [], fieldName := "y", fieldIdx := 1, fieldTy := .float32 })
    | _ => throw { span := sp, message := s!"`Vec2` has no field `{fieldName}` (expected `x` or `y`)" }
  | .vec3 =>
    match fieldName with
    | "x" => return (viaBorrow, { recName := "$Vec3", recArgs := [], fieldName := "x", fieldIdx := 0, fieldTy := .float32 })
    | "y" => return (viaBorrow, { recName := "$Vec3", recArgs := [], fieldName := "y", fieldIdx := 1, fieldTy := .float32 })
    | "z" => return (viaBorrow, { recName := "$Vec3", recArgs := [], fieldName := "z", fieldIdx := 2, fieldTy := .float32 })
    | _ => throw { span := sp, message := s!"`Vec3` has no field `{fieldName}` (expected `x`, `y`, or `z`)" }
  | .vec4 =>
    match fieldName with
    | "x" => return (viaBorrow, { recName := "$Vec4", recArgs := [], fieldName := "x", fieldIdx := 0, fieldTy := .float32 })
    | "y" => return (viaBorrow, { recName := "$Vec4", recArgs := [], fieldName := "y", fieldIdx := 1, fieldTy := .float32 })
    | "z" => return (viaBorrow, { recName := "$Vec4", recArgs := [], fieldName := "z", fieldIdx := 2, fieldTy := .float32 })
    | "w" => return (viaBorrow, { recName := "$Vec4", recArgs := [], fieldName := "w", fieldIdx := 3, fieldTy := .float32 })
    | _ => throw { span := sp, message := s!"`Vec4` has no field `{fieldName}` (expected `x`, `y`, `z`, or `w`)" }
  | .con rname _ rargs =>
    match tenv.findRecord rname with
    | none => throw { span := sp, message := s!"type `{rname}` is not a record (cannot access field `.{fieldName}`)" }
    | some rinfo =>
      if rinfo.isOpaqueExternal then
        throw { span := sp, message := s!"cannot access field `.{fieldName}` on opaque record `{rinfo.displayName}`" }
      match rinfo.fields.findIdx? (fun (n, _) => n == fieldName) with
      | none => throw { span := sp, message := s!"record `{rinfo.displayName}` has no field `{fieldName}`" }
      | some idx =>
        match rinfo.fields[idx]? with
        | none => throw { span := sp, message := "internal record field index error" }
        | some (_, rawFty) =>
          let mapping := rinfo.typeParams.zip rargs
          let instFty := substVars mapping rawFty
          let projTy := borrowProjTy tenv linearVars s borrowLt? instFty
          return (viaBorrow, {
            recName := rname
            recArgs := rargs
            fieldName := fieldName
            fieldIdx := idx
            fieldTy := projTy
          })
  | other =>
    throw { span := sp, message := s!"cannot access field `.{fieldName}` on non-record type `{other.render}`" }

private structure ResolveCtx where
  curLayer : Layer
  curFnName : String
  loopSelf : Option String := none
  tenv : TypeEnv
  tops : List (String × String × Scheme)
  imports : List ImportScope
  ctorLookup : String -> Option (AdtInfo × CtorInfo × Option (String × Option String))
  recLookup : String -> Option (RecordInfo × Option (String × Option String))
  typeLookupWithOrigin : String -> Option (String × Option (String × Option String))
  exposedValOrigin : List (String × String × String) -- `(canonName, modName, exName)` for exposed values
  enclosingErrDefers : List (Expr × Bool × List (String × InferTy) × Span) := []

private def isTPlaceExprLocal : TExpr -> Bool
  | .localVar _ _ _ => true
  | .fieldAccess t _ _ _ _ _ _ _ => isTPlaceExprLocal t
  | _ => false

def collectTPatNames (fuel : Nat) (p : TPat) : List String :=
  match fuel with
  | 0 => []
  | fuel' + 1 =>
    match p with
    | .wild _ _ | .boolLit _ _ | .intLit _ _ | .fixedIntLit _ _ _ | .charLit _ _ | .unitLit _ => []
    | .var name _ _ => [name]
    | .tuple elems _ _ => elems.foldl (fun acc e => acc ++ collectTPatNames fuel' e) []
    | .ctor _ _ _ args _ _ => args.foldl (fun acc a => acc ++ collectTPatNames fuel' a) []
    | .record _ _ fields _ _ _ => fields.foldl (fun acc (_, _, fp) => acc ++ collectTPatNames fuel' fp) []

private def collectTExprFreeVarsLocal (fuel : Nat) (bound : List String) (e : TExpr) : List String :=
  match fuel with
  | 0 => []
  | fuel' + 1 =>
    match e with
    | .intLit _ _ | .int32Lit _ _ | .uint32Lit _ _ | .uint64Lit _ _ | .byteLit _ _
    | .floatLit _ _ | .float32Lit _ _ | .boolLit _ _ | .charLit _ _ | .stringLit _ _ | .unitLit _
    | .topRef _ _ _ _ | .foreignRef _ _ _ _ | .builtinRef _ _ _ _ | .derivedCompareRef _ _ _ _ | .derivedDebugRef _ _ _ _ => []
    | .localVar n _ _ => if bound.contains n then [] else [n]
    | .ctorVal _ _ _ args _ _ | .tupleLit args _ _ | .arrayLit args _ _ _ =>
      args.foldl (fun acc a => acc ++ collectTExprFreeVarsLocal fuel' bound a) []
    | .recordLit _ _ fields _ _ =>
      fields.foldl (fun acc (_, v) => acc ++ collectTExprFreeVarsLocal fuel' bound v) []
    | .fieldAccess t _ _ _ _ _ _ _ | .borrow t _ _ | .copyExpr t _ _ _ | .unary _ t _ _ =>
      collectTExprFreeVarsLocal fuel' bound t
    | .recordUpdate base _ _ updates _ _ =>
      let bvs := collectTExprFreeVarsLocal fuel' bound base
      updates.foldl (fun acc (_, v) => acc ++ collectTExprFreeVarsLocal fuel' bound v) bvs
    | .binary _ lhs rhs _ _ _ =>
      collectTExprFreeVarsLocal fuel' bound lhs ++ collectTExprFreeVarsLocal fuel' bound rhs
    | .call callee args _ _ =>
      let cvs := collectTExprFreeVarsLocal fuel' bound callee
      args.foldl (fun acc a => acc ++ collectTExprFreeVarsLocal fuel' bound a) cvs
    | .lambda params body _ _ =>
      let pns := params.foldl (fun acc (p, _) => acc ++ collectTPatNames 64 p) []
      collectTExprFreeVarsLocal fuel' (pns ++ bound) body
    | .letIn binds body _ _ =>
      let (curB, acc) := binds.foldl (fun (b, vs) lb =>
        let rvs := collectTExprFreeVarsLocal fuel' b lb.rhs
        (collectTPatNames 64 lb.pat ++ b, vs ++ rvs)) (bound, [])
      acc ++ collectTExprFreeVarsLocal fuel' curB body
    | .caseOf scrut _ _ arms _ _ =>
      let svs := collectTExprFreeVarsLocal fuel' bound scrut
      arms.foldl (fun acc arm =>
        let ab := collectTPatNames 64 arm.pat ++ bound
        let gvs := arm.guards.foldl (fun ga g =>
          let cvs := match g.cond with | some c => collectTExprFreeVarsLocal fuel' ab c | none => []
          ga ++ cvs ++ collectTExprFreeVarsLocal fuel' ab g.body) []
        let bvs := match arm.body with | some b => collectTExprFreeVarsLocal fuel' ab b | none => []
        acc ++ gvs ++ bvs) svs
    | .caseGuards guards _ _ =>
      guards.foldl (fun acc g =>
        let cvs := match g.cond with | some c => collectTExprFreeVarsLocal fuel' bound c | none => []
        acc ++ cvs ++ collectTExprFreeVarsLocal fuel' bound g.body) []

/-- Collect non-Copy local variable names referenced in genuine move position in a typed `TExpr`
    (excluding `Copy` values, `&place`, `copy place`, `Copy`-field projections on places, place
    operands of `==`/`!=`, place callees of calls, and borrowed `case` place scrutinees) so
    `defer`/`errdefer` disarms ONLY when a tracked non-Copy resource is actually consumed. -/
private def collectTExprMovedVars (fuel : Nat) (tenv : TypeEnv) (linVars : List Nat) (s : Subst)
    (e : TExpr) : List String :=
  match fuel with
  | 0 => []
  | fuel' + 1 =>
    match e with
    | .intLit _ _ | .int32Lit _ _ | .uint32Lit _ _ | .uint64Lit _ _ | .byteLit _ _
    | .floatLit _ _ | .float32Lit _ _ | .boolLit _ _ | .charLit _ _ | .stringLit _ _ | .unitLit _
    | .topRef _ _ _ _ | .foreignRef _ _ _ _ | .builtinRef _ _ _ _ | .derivedCompareRef _ _ _ _ | .derivedDebugRef _ _ _ _ => []
    | .localVar n ty _ =>
      if classifyOwnership tenv linVars s ty != .copy then [n] else []
    | .borrow target _ _ =>
      if isTPlaceExprLocal target then [] else collectTExprMovedVars fuel' tenv linVars s target
    | .copyExpr target srcIsBorrow _ _ =>
      if !srcIsBorrow && isTPlaceExprLocal target then []
      else collectTExprMovedVars fuel' tenv linVars s target
    | .fieldAccess target viaBorrow _ _ _ _ ty _ =>
      if viaBorrow then
        collectTExprMovedVars fuel' tenv linVars s target
      else if classifyOwnership tenv linVars s ty == .copy && isTPlaceExprLocal target then
        []
      else
        collectTExprMovedVars fuel' tenv linVars s target
    | .recordUpdate base _ _ updates _ _ =>
      collectTExprMovedVars fuel' tenv linVars s base ++
        updates.foldl (fun acc (_, v) => acc ++ collectTExprMovedVars fuel' tenv linVars s v) []
    | .recordLit _ _ fs _ _ =>
      fs.foldl (fun acc (_, v) => acc ++ collectTExprMovedVars fuel' tenv linVars s v) []
    | .ctorVal _ _ _ args _ _ | .tupleLit args _ _ | .arrayLit args _ _ _ =>
      args.foldl (fun acc a => acc ++ collectTExprMovedVars fuel' tenv linVars s a) []
    | .unary _ a _ _ => collectTExprMovedVars fuel' tenv linVars s a
    | .binary .eq l r _ _ _ | .binary .neq l r _ _ _ =>
      (if isTPlaceExprLocal l then [] else collectTExprMovedVars fuel' tenv linVars s l) ++
      (if isTPlaceExprLocal r then [] else collectTExprMovedVars fuel' tenv linVars s r)
    | .binary _ l r _ _ _ =>
      collectTExprMovedVars fuel' tenv linVars s l ++ collectTExprMovedVars fuel' tenv linVars s r
    | .call callee args _ _ =>
      let calMoved := if isTPlaceExprLocal callee then [] else collectTExprMovedVars fuel' tenv linVars s callee
      args.foldl (fun acc a => acc ++ collectTExprMovedVars fuel' tenv linVars s a) calMoved
    | .lambda params body _ _ =>
      -- Closures move every captured outer non-Copy variable (`Ownership.lean`).
      let bound := params.foldl (fun acc (p, _) => acc ++ collectTPatNames 64 p) []
      collectTExprFreeVarsLocal 256 bound body
    | .letIn bs b _ _ =>
      let (vs, bound) := bs.foldl (fun (accV, accB) lb =>
        let rvs := (collectTExprMovedVars fuel' tenv linVars s lb.rhs).filter (fun v => !accB.contains v)
        (accV ++ rvs, accB ++ collectTPatNames 64 lb.pat)) ([], [])
      vs ++ (collectTExprMovedVars fuel' tenv linVars s b).filter (fun v => !bound.contains v)
    | .caseOf scrut _ viaBorrow arms _ _ =>
      let sMoved :=
        if viaBorrow && isTPlaceExprLocal scrut then []
        else collectTExprMovedVars fuel' tenv linVars s scrut
      sMoved ++ arms.foldl (fun acc arm =>
        let bound := collectTPatNames 64 arm.pat
        let bvs := match arm.body with
          | some eb => collectTExprMovedVars fuel' tenv linVars s eb
          | none => arm.guards.foldl (fun ga (g : TGuardBranch) =>
              ga ++
              (match g.cond with | some c => collectTExprMovedVars fuel' tenv linVars s c | none => []) ++
              collectTExprMovedVars fuel' tenv linVars s g.body) []
        acc ++ bvs.filter (fun v => !bound.contains v)) []
    | .caseGuards gs _ _ =>
      gs.foldl (fun acc (g : TGuardBranch) =>
        acc ++
        (match g.cond with | some c => collectTExprMovedVars fuel' tenv linVars s c | none => []) ++
        collectTExprMovedVars fuel' tenv linVars s g.body) []

private def collectAstPatNames (fuel : Nat) (p : Pat) : List String :=
  match fuel with
  | 0 => []
  | fuel' + 1 =>
    match p with
    | .wild _ | .boolLit _ _ | .intLit _ _ | .fixedIntLit _ _ _ | .charLit _ _ | .unitLit _ => []
    | .var name _ => [name]
    | .tuple elems _ => elems.foldl (fun acc e => acc ++ collectAstPatNames fuel' e) []
    | .ctor _ args _ => args.foldl (fun acc a => acc ++ collectAstPatNames fuel' a) []
    | .record _ fields _ _ => fields.foldl (fun acc (_, fp) => acc ++ collectAstPatNames fuel' fp) []

/-- Free names under lexical shadowing. The second use of this walk, for still unsolved
    loop captures, omits explicitly borrowed places, so `&xs` can infer an owned array
    even when its enclosing function has no type annotation. -/
private def collectAstNames (includeLoans : Bool) (fuel : Nat) (bound : List String) (e : Expr) : List String :=
  match fuel with
  | 0 => []
  | fuel' + 1 =>
    match e with
    | .intLit _ _ | .int32Lit _ _ | .uint32Lit _ _ | .uint64Lit _ _ | .byteLit _ _
    | .floatLit _ _ | .float32Lit _ _ | .boolLit _ _ | .charLit _ _ | .stringLit _ _ | .unitLit _
    | .qualVar _ _ _ | .ctor _ _ | .qualCtor _ _ _ | .hole _ _ => []
    | .var name _ => if bound.contains name then [] else [name]
    | .tuple elems _ | .arrayLit elems _ =>
      elems.foldl (fun acc el => acc ++ collectAstNames includeLoans fuel' bound el) []
    | .loopIn _ names d body _ =>
      let scope := names ++ bound
      (d.toList ++ [body]).flatMap (collectAstNames includeLoans fuel' scope)
    | .recur fields _ | .recordLit _ fields _ =>
      fields.foldl (fun acc (_, fe) => acc ++ collectAstNames includeLoans fuel' bound fe) []
    | .recordUpdate base updates _ =>
      let bvs := collectAstNames includeLoans fuel' bound base
      updates.foldl (fun acc (_, ue) => acc ++ collectAstNames includeLoans fuel' bound ue) bvs
    | .borrow (.var name _) _ => if !includeLoans || bound.contains name then [] else [name]
    | .fieldAccess target _ _ | .borrow target _ | .copyExpr target _ | .unary _ target _ | .tryExpr target _ =>
      collectAstNames includeLoans fuel' bound target
    | .binary _ lhs rhs _ =>
      collectAstNames includeLoans fuel' bound lhs ++ collectAstNames includeLoans fuel' bound rhs
    | .app fn arg _ =>
      collectAstNames includeLoans fuel' bound fn ++ collectAstNames includeLoans fuel' bound arg
    | .lambda params body _ =>
      let pNames := params.foldl (fun acc p => acc ++ collectAstPatNames 64 p) []
      collectAstNames includeLoans fuel' (pNames ++ bound) body
    | .letIn binds body _ =>
      let (curBound, accVars) := binds.foldl (fun (b, acc) lb =>
        let rvs := collectAstNames includeLoans fuel' b lb.rhs
        let pns := collectAstPatNames 64 lb.pat
        (pns ++ b, acc ++ rvs)) (bound, [])
      accVars ++ collectAstNames includeLoans fuel' curBound body
    | .caseOf scrut arms _ =>
      let svs := collectAstNames includeLoans fuel' bound scrut
      arms.foldl (fun acc arm =>
        let armBound := collectAstPatNames 64 arm.pat ++ bound
        let gvs := arm.guards.foldl (fun gacc g =>
          let cvs := match g.cond with | some c => collectAstNames includeLoans fuel' armBound c | none => []
          gacc ++ cvs ++ collectAstNames includeLoans fuel' armBound g.body) []
        let bvs := match arm.body with | some b => collectAstNames includeLoans fuel' armBound b | none => []
        acc ++ gvs ++ bvs) svs
    | .caseGuards guards _ =>
      guards.foldl (fun acc g =>
        let cvs := match g.cond with | some c => collectAstNames includeLoans fuel' bound c | none => []
        acc ++ cvs ++ collectAstNames includeLoans fuel' bound g.body) []

private def collectAstFreeVars := collectAstNames true

private def dedupStrings (xs : List String) : List String :=
  xs.foldl (fun acc x => if acc.contains x then acc else acc ++ [x]) []

private def exprHasUnscopedTry (fuel : Nat) (e : Expr) : Bool :=
  match fuel with
  | 0 => false
  | fuel' + 1 =>
    match e with
    | .tryExpr _ _ => true
    | .loopIn _ _ _ body _ => exprHasUnscopedTry fuel' body
    | .recur us _ => us.any (fun (_, e) => exprHasUnscopedTry fuel' e)
    | .lambda _ _ _ => false
    | .intLit _ _ | .int32Lit _ _ | .uint32Lit _ _ | .uint64Lit _ _ | .byteLit _ _
    | .floatLit _ _ | .float32Lit _ _ | .boolLit _ _ | .charLit _ _ | .stringLit _ _
    | .unitLit _ | .var _ _ | .qualVar _ _ _ | .ctor _ _ | .qualCtor _ _ _ | .hole _ _ => false
    | .tuple es _ | .arrayLit es _ => es.any (exprHasUnscopedTry fuel')
    | .recordLit _ fs _ => fs.any (fun (_, fe) => exprHasUnscopedTry fuel' fe)
    | .recordUpdate base us _ =>
      exprHasUnscopedTry fuel' base || us.any (fun (_, ue) => exprHasUnscopedTry fuel' ue)
    | .fieldAccess t _ _ | .borrow t _ | .copyExpr t _ | .unary _ t _ =>
      exprHasUnscopedTry fuel' t
    | .binary _ l r _ | .app l r _ =>
      exprHasUnscopedTry fuel' l || exprHasUnscopedTry fuel' r
    | .letIn bs body _ =>
      bs.any (fun b => b.kind == .tryBind || exprHasUnscopedTry fuel' b.rhs) ||
      exprHasUnscopedTry fuel' body
    | .caseOf scrut arms _ =>
      exprHasUnscopedTry fuel' scrut ||
      arms.any fun a =>
        (match a.body with | some b => exprHasUnscopedTry fuel' b | none => false) ||
        a.guards.any (fun g =>
          (match g.cond with | some c => exprHasUnscopedTry fuel' c | none => false) ||
          exprHasUnscopedTry fuel' g.body)
    | .caseGuards gs _ =>
      gs.any (fun g =>
        (match g.cond with | some c => exprHasUnscopedTry fuel' c | none => false) ||
        exprHasUnscopedTry fuel' g.body)

private def extractExprTryBinds (fuel : Nat) (e : Expr) (counter : Nat) (nested := false) :
    Except TypeError (Expr × List LetBind × Nat) := do
  match fuel with
  | 0 => throw { span := e.span, message := "internal `try` lowering recursion limit exceeded" }
  | fuel' + 1 =>
    match e with
    | .letIn _ (.loopIn ..) sp =>
      -- Only lift the whole expression, never an individual `try` across an iteration.
      if !nested || !exprHasUnscopedTry 128 e then return (e, [], counter)
      let name := s!"loopValue${sp.startPos.offset}_{counter}"
      return (.var name sp, [{ pat := .var name sp, rhs := e, span := sp }], counter + 1)
    | .tryExpr inner sp =>
      let (inner', b1, c1) <- extractExprTryBinds fuel' inner counter true
      let v := s!"tryExpr${sp.startPos.offset}_{c1}"
      let bind : LetBind := { pat := .var v sp, rhs := inner', kind := .tryBind, span := sp }
      return (.var v sp, b1 ++ [bind], c1 + 1)
    | .binary op l r sp =>
      let (l', b1, c1) <- extractExprTryBinds fuel' l counter true
      if (op == .and || op == .or) && exprHasUnscopedTry 128 r then
        throw { span := r.span, message := "cannot use `try` on the right-hand side of short-circuit `&&`/`||`; bind it in a `let` or `case` branch first" }
      let (r', b2, c2) <- extractExprTryBinds fuel' r c1 true
      return (.binary op l' r' sp, b1 ++ b2, c2)
    | .app f a sp =>
      let (f', b1, c1) <- extractExprTryBinds fuel' f counter true
      let (a', b2, c2) <- extractExprTryBinds fuel' a c1 true
      return (.app f' a' sp, b1 ++ b2, c2)
    | .unary op a sp =>
      let (a', b1, c1) <- extractExprTryBinds fuel' a counter true
      return (.unary op a' sp, b1, c1)
    | .fieldAccess t fld sp =>
      let (t', b1, c1) <- extractExprTryBinds fuel' t counter true
      return (.fieldAccess t' fld sp, b1, c1)
    | .borrow t sp =>
      let (t', b1, c1) <- extractExprTryBinds fuel' t counter true
      return (.borrow t' sp, b1, c1)
    | .copyExpr t sp =>
      let (t', b1, c1) <- extractExprTryBinds fuel' t counter true
      return (.copyExpr t' sp, b1, c1)
    | .tuple es sp =>
      let mut out : List Expr := []
      let mut bs : List LetBind := []
      let mut c := counter
      for el in es do
        let (el', b1, c1) <- extractExprTryBinds fuel' el c true
        out := out ++ [el']
        bs := bs ++ b1
        c := c1
      return (.tuple out sp, bs, c)
    | .arrayLit es sp =>
      let mut out : List Expr := []
      let mut bs : List LetBind := []
      let mut c := counter
      for el in es do
        let (el', b1, c1) <- extractExprTryBinds fuel' el c true
        out := out ++ [el']
        bs := bs ++ b1
        c := c1
      return (.arrayLit out sp, bs, c)
    | .recordLit tn fs sp =>
      let mut out : List (String × Expr) := []
      let mut bs : List LetBind := []
      let mut c := counter
      for (fn, fe) in fs do
        let (fe', b1, c1) <- extractExprTryBinds fuel' fe c true
        out := out ++ [(fn, fe')]
        bs := bs ++ b1
        c := c1
      return (.recordLit tn out sp, bs, c)
    | .recordUpdate base us sp =>
      let (base', b0, c0) <- extractExprTryBinds fuel' base counter true
      let mut out : List (List String × Expr) := []
      let mut bs : List LetBind := b0
      let mut c := c0
      for (fp, fe) in us do
        let (fe', b1, c1) <- extractExprTryBinds fuel' fe c true
        out := out ++ [(fp, fe')]
        bs := bs ++ b1
        c := c1
      return (.recordUpdate base' out sp, bs, c)
    | .caseOf scrut arms sp =>
      let (scrut', b1, c1) <- extractExprTryBinds fuel' scrut counter true
      return (.caseOf scrut' arms sp, b1, c1)
    | _ => return (e, [], counter)

private def wrapExprTry (e : Expr) : Except TypeError Expr := do
  let (e', bs, _) <- extractExprTryBinds 256 e 0
  if bs.isEmpty then return e
  else return .letIn bs e' e.span

private def wrapCaseTailInCtor (fuel : Nat) (ctorName : String) (e : Expr) : Expr :=
  match fuel with
  | 0 => .app (.ctor ctorName e.span) e e.span
  | fuel' + 1 =>
    match e with
    | .caseOf scrut arms sp =>
      let arms' := arms.map fun a =>
        { a with
          body := a.body.map (wrapCaseTailInCtor fuel' ctorName)
          guards := a.guards.map fun g => { g with body := wrapCaseTailInCtor fuel' ctorName g.body } }
      .caseOf scrut arms' sp
    | .caseGuards gs sp =>
      let gs' := gs.map fun g => { g with body := wrapCaseTailInCtor fuel' ctorName g.body }
      .caseGuards gs' sp
    | .recur .. => e
    | .loopIn label names d body sp => .loopIn label names d (wrapCaseTailInCtor fuel' ctorName body) sp
    | .letIn bs body sp =>
      .letIn bs (wrapCaseTailInCtor fuel' ctorName body) sp
    | _ => .app (.ctor ctorName e.span) e e.span

private def isCaseWithArmTry : Expr -> Bool
  | .caseOf _ arms _ =>
    arms.any fun a =>
      (match a.body with | some b => exprHasUnscopedTry 128 b | none => false) ||
      a.guards.any (fun g => exprHasUnscopedTry 128 g.body)
  | .caseGuards gs _ =>
    gs.any (fun g => exprHasUnscopedTry 128 g.body)
  | _ => false

/-- Only descend through expression-result positions. Any `recur` in a condition,
    initializer, argument or lambda survives this pass and is rejected by inference.
    Bind updates before permuting them so effects follow source order, not slot order. -/
private def lowerLoopTail (fuel : Nat) (params : List LocalBinding) (slots : List String)
    (self : String) (e : Expr) : Except TypeError Expr := do
  let fuel'+1 := fuel | throw { span := e.span, message := "loop nesting limit exceeded" }
  let go := lowerLoopTail fuel' params slots self
  let guardBody (g : GuardBranch) := do pure { g with body := ← go g.body }
  match e with
  | .letIn bs body sp => return .letIn bs (← go body) sp
  | .caseOf scrut arms sp =>
    let arms' <- arms.mapM fun a => do
      return { a with body := ← a.body.mapM go, guards := ← a.guards.mapM guardBody }
    return .caseOf scrut arms' sp
  | .caseGuards gs sp => return .caseGuards (← gs.mapM guardBody) sp
  | .recur fields sp =>
    let mut temps : List (String × String) := []
    let mut binds : List LetBind := []
    for (name, rhs) in fields do
      if !slots.contains name then
        throw { span := rhs.span, message := s!"unknown loop binding `{name}` in `recur`" }
      if temps.any (·.1 == name) then
        throw { span := rhs.span, message := s!"duplicate `recur` update for `{name}`" }
      let tmp := s!"next${name}"
      temps := (name, tmp) :: temps
      binds := { pat := .var tmp rhs.span, rhs, span := rhs.span } :: binds
    let call := params.foldl (fun call p =>
      let arg := (temps.lookup p.name).getD p.ref
      Expr.app call (.var arg sp) sp) (.var self sp)
    return if binds.isEmpty then call else .letIn binds.reverse call sp
  | _ => return e

/-- Ordinary `defer` saves the result, cleans up, then returns it. A loop back edge
    instead runs cleanup *after* the ordered update temporaries and *before* the call.
    Only push through branches containing a back edge, and never move a cleanup under a
    binder that could change its meaning. Nested loops have different self symbols. -/
private def finishDeferred (fuel : Nat) (self : Option String) (clean : List TLetBind)
    (result : String) (ty : InferTy) (sp : Span) (body : TExpr) : Except TypeError TExpr := do
  let save (e : TExpr) :=
    let b : TLetBind := { pat := .var result ty sp, patTy := ty, rhs := e }
    TExpr.letIn (b :: clean) (.localVar result ty sp) ty sp
  let some loopName := self | return save body
  let names := clean.flatMap (fun b => collectTExprFreeVarsLocal fuel [] b.rhs)
  let checkScope (ps : List TPat) : Except TypeError Unit := do
    if let some n := (ps.flatMap (collectTPatNames fuel)).find? names.contains then
      throw { span := sp, message := s!"cannot defer cleanup across `recur` when `{n}` is shadowed; rename the inner binding" }
  let rec visit (n : Nat) (e : TExpr) : Except TypeError (Option TExpr) := do
    let n'+1 := n | throw { span := sp, message := "loop cleanup nesting limit exceeded" }
    let guards (gs : List TGuardBranch) := gs.mapM fun g => do
      let v <- visit n' g.body
      return (v.isSome, {g with body := v.getD (save g.body)})
    match e with
    | .call (.topRef fn ..) .. =>
      return if fn == loopName then some (.letIn clean e ty sp) else none
    | .letIn bs inner t s =>
      let some newBody <- visit n' inner | return none
      checkScope (bs.map (·.pat))
      return some (.letIn bs newBody t s)
    | .caseGuards gs t s =>
      let out <- guards gs
      return if out.any (·.1) then some (.caseGuards (out.map Prod.snd) t s) else none
    | .caseOf x xt br arms t s =>
      let out <- arms.mapM fun a => do
        let gs <- guards a.guards
        let v := (← a.body.mapM (visit n')).join
        return (v.isSome || gs.any (·.1), { a with guards := gs.map Prod.snd, body := v.or (a.body.map save) })
      if !out.any (·.1) then return none
      checkScope (arms.map (·.pat))
      return some (.caseOf x xt br (out.map Prod.snd) t s)
    | _ => return none
  return (← visit fuel body).getD (save body)

mutual
private def inferLetSeq (fuel : Nat) (ctx : ResolveCtx)
    (locals : List LocalBinding) (added : List LocalBinding)
    (activeDefers : List (Expr × Bool × List (String × InferTy) × Span))
    (remBinds : List LetBind) (body : Expr) (sp : Span) (st : TCState) :
    Except TypeError ((TExpr × InferTy) × TCState) := do
  match fuel with
  | 0 => throw { span := sp, message := "internal typechecker recursion limit exceeded" }
  | fuel' + 1 =>
    let clearCtx := { ctx with enclosingErrDefers := [] }
    let disarmDefers (curSt : TCState)
        (defers : List (Expr × Bool × List (String × InferTy) × Span))
        (consumed : List String) (rebound : List LocalBinding) :
        List (Expr × Bool × List (String × InferTy) × Span) :=
      defers.filter fun (_, _, tracked, _) =>
        !tracked.any (fun (v, vty) =>
          classifyOwnership ctx.tenv curSt.linearRigidVars curSt.subst vty != .copy &&
          (consumed.contains v || consumed.contains (v ++ loopParamSuffix)) &&
          !rebound.any (fun pb =>
            pb.name == v &&
            classifyOwnership ctx.tenv curSt.linearRigidVars curSt.subst pb.ty != .copy))
    let emitDeferBinds (defers : List (Expr × Bool × List (String × InferTy) × Span))
        (curLocals : List LocalBinding) (curSt : TCState) :
        Except TypeError (List TLetBind × TCState) := do
      let mut out : List TLetBind := []
      let mut stAcc := curSt
      for (cleanExpr, _, _, cleanSp) in defers do
        let ((tclean, cleanTy), stN) <- inferExpr fuel' clearCtx curLocals cleanExpr stAcc
        stAcc := { stN with affineChecks := { ty := cleanTy, span := cleanSp } :: stN.affineChecks }
        out := out ++ [{ pat := .wild cleanTy cleanSp, patTy := cleanTy, rhs := tclean }]
      return (out, stAcc)
    let finishTryBind (bPat : Pat) (bSpan : Span) (trhs : TExpr) (rhsTy : InferTy)
        (st1 : TCState) (rest : List LetBind) :
        Except TypeError ((TExpr × InferTy) × TCState) := do
      let consumed := collectTExprMovedVars 128 ctx.tenv st1.linearRigidVars st1.subst trhs
      let errDefers := disarmDefers st1 activeDefers consumed []
      match applySubst st1.subst rhsTy with
      | .con "Result" [] [errTy, okTy] =>
        let ((tpat, patBinds), st2) <- checkPat 64 ctx.tenv ctx.ctorLookup ctx.recLookup true none bPat okTy st1
        checkDuplicatePatVars patBinds
        let okDefers := disarmDefers st2 activeDefers consumed patBinds
        let ((trest, restTy), st3) <- inferLetSeq fuel' ctx (patBinds ++ locals) (patBinds ++ added) okDefers rest body sp st2
        match applySubst st3.subst restTy with
        | .con "Maybe" _ _ =>
          throw { span := bSpan, message := "cannot use `try` on `Result` inside an expression returning `Maybe` (convert explicitly instead of mixing `Result` and `Maybe`)" }
        | _ => pure ()
        let (finalOkTy, st4) := freshTyVar st3
        let resFullTy := InferTy.con "Result" [] [errTy, finalOkTy]
        let sUnif <-
          match unify st4.rigidVars bSpan resFullTy restTy st4.subst with
          | .ok s => pure s
          | .error ue =>
            throw { span := bSpan, message := s!"`try` on `Result` requires enclosing `let` to return `Result` with matching error type: {ue.message}" }
        let st5 := { st4 with subst := sUnif }
        let (errCleanBinds, st6) <- emitDeferBinds errDefers locals st5
        let errVar := s!"tryErr${bSpan.startPos.offset}_{st6.nextVar}"
        let st7 := { st6 with nextVar := st6.nextVar + 1 }
        let errVal : TExpr := .ctorVal "Err" "Result" [errTy, finalOkTy] [.localVar errVar errTy bSpan] resFullTy bSpan
        let errBody : TExpr :=
          if errCleanBinds.isEmpty then errVal
          else .letIn errCleanBinds errVal resFullTy bSpan
        let okArm : TCaseArm :=
          { pat := .ctor "Ok" "Result" [errTy, okTy] [tpat] rhsTy bSpan
          , guards := [], body := some trest }
        let errArm : TCaseArm :=
          { pat := .ctor "Err" "Result" [errTy, okTy] [.var errVar errTy bSpan] rhsTy bSpan
          , guards := [], body := some errBody }
        return ((.caseOf trhs rhsTy false [okArm, errArm] resFullTy sp, resFullTy), st7)
      | .con "Maybe" [] [okTy] =>
        let ((tpat, patBinds), st2) <- checkPat 64 ctx.tenv ctx.ctorLookup ctx.recLookup true none bPat okTy st1
        checkDuplicatePatVars patBinds
        let okDefers := disarmDefers st2 activeDefers consumed patBinds
        let ((trest, restTy), st3) <- inferLetSeq fuel' ctx (patBinds ++ locals) (patBinds ++ added) okDefers rest body sp st2
        match applySubst st3.subst restTy with
        | .con "Result" _ _ =>
          throw { span := bSpan, message := "cannot use `try` on `Maybe` inside an expression returning `Result` (convert explicitly instead of mixing `Result` and `Maybe`)" }
        | _ => pure ()
        let (finalOkTy, st4) := freshTyVar st3
        let mbFullTy := InferTy.con "Maybe" [] [finalOkTy]
        let sUnif <-
          match unify st4.rigidVars bSpan mbFullTy restTy st4.subst with
          | .ok s => pure s
          | .error ue =>
            throw { span := bSpan, message := s!"`try` on `Maybe` requires enclosing `let` to return `Maybe`: {ue.message}" }
        let st5 := { st4 with subst := sUnif }
        let (errCleanBinds, st6) <- emitDeferBinds errDefers locals st5
        let nothVal : TExpr := .ctorVal "Nothing" "Maybe" [finalOkTy] [] mbFullTy bSpan
        let nothBody : TExpr :=
          if errCleanBinds.isEmpty then nothVal
          else .letIn errCleanBinds nothVal mbFullTy bSpan
        let justArm : TCaseArm :=
          { pat := .ctor "Just" "Maybe" [okTy] [tpat] rhsTy bSpan
          , guards := [], body := some trest }
        let nothArm : TCaseArm :=
          { pat := .ctor "Nothing" "Maybe" [okTy] [] rhsTy bSpan
          , guards := [], body := some nothBody }
        return ((.caseOf trhs rhsTy false [justArm, nothArm] mbFullTy sp, mbFullTy), st6)
      | other =>
        throw { span := bSpan, message := s!"`try` requires a `Result` or `Maybe` expression, got `{other.render}`" }
    match remBinds with
    | [] =>
      let (body', bodyTryBinds, _) <- extractExprTryBinds 256 body 0
      -- A tail loop in an `errdefer` scope must distinguish an ordinary `Err` value
      -- from a `try` exit. Keep the cleanup outside the lifted function entirely.
      if (body matches .loopIn ..) && activeDefers.any (·.2.1) && exprHasUnscopedTry 128 body then
        let tmp := s!"loopExit${body.span.startPos.offset}"
        inferLetSeq fuel' ctx locals added activeDefers
          [{pat := .var tmp sp, rhs := body, span := sp}] (.var tmp sp) sp st
      else if !bodyTryBinds.isEmpty then
        inferLetSeq fuel' ctx locals added activeDefers bodyTryBinds body' sp st
      else
        let errOnlyDefers := activeDefers.filter (fun (_, isErr, _, _) => isErr)
        let bodyCtx := { ctx with enclosingErrDefers := errOnlyDefers }
        let ((tbody, bodyTy), st1) <- inferExpr fuel' bodyCtx locals body st
        let normalDefers := activeDefers.filter (fun (_, isErr, _, _) => !isErr)
        if normalDefers.isEmpty then
          checkUnused added st1
          return ((tbody, bodyTy), st1)
        else
          let (cleanBinds, st2) <- emitDeferBinds normalDefers locals st1
          checkUnused added st2
          let resVar := s!"deferRes${sp.startPos.offset}_{st2.nextVar}"
          let st3 := { st2 with nextVar := st2.nextVar + 1 }
          let done <- finishDeferred fuel' ctx.loopSelf cleanBinds resVar bodyTy sp tbody
          return ((done, bodyTy), st3)
    | b :: rest =>
      match b.kind with
      | .deferStmt | .errdeferStmt =>
        if ctx.curLayer != .shell then
          let kw := if b.kind == .errdeferStmt then "errdefer" else "defer"
          throw { span := b.span, message := s!"`{kw}` is only permitted in Layer 3 `shell` modules" }
        if exprHasUnscopedTry 128 b.rhs then
          let kw := if b.kind == .errdeferStmt then "errdefer" else "defer"
          throw { span := b.span, message := s!"cannot use `try` inside a `{kw}` cleanup expression" }
        -- Validate cleanup expression & non-linear return type up front even if no later `try` fires.
        let ((tclean, cleanTy), st1) <- inferExpr fuel' clearCtx locals b.rhs st
        let st2 := { st1 with affineChecks := { ty := cleanTy, span := b.span } :: st1.affineChecks }
        let rawTracked := collectTExprMovedVars 128 ctx.tenv st2.linearRigidVars st2.subst tclean
        let tracked := rawTracked.filterMap fun n =>
          match lookupLocal n locals with
          | some lb =>
            if classifyOwnership ctx.tenv st2.linearRigidVars st2.subst lb.ty != .copy then
              some (n, lb.ty)
            else none
          | none => none
        let nextDefers := (b.rhs, b.kind == .errdeferStmt, tracked, b.span) :: activeDefers
        inferLetSeq fuel' ctx locals added nextDefers rest body sp st2
      | .normal =>
        let (rhs', preTryBinds, _) <- extractExprTryBinds 256 b.rhs 0
        if !preTryBinds.isEmpty then
          inferLetSeq fuel' ctx locals added activeDefers (preTryBinds ++ [{ b with rhs := rhs' }] ++ rest) body sp st
        else if (b.rhs matches .letIn _ (.loopIn ..) _ | .loopIn ..) && exprHasUnscopedTry 128 b.rhs then
          -- Wrap only the normal exits. Do this even when the ordinary value is itself
          -- a Result/Maybe: otherwise an error could be observed as data by the caller.
          let wrapped (ctor : String) := inferExpr fuel' clearCtx locals (wrapCaseTailInCtor 256 ctor b.rhs) st
          let ((trhs, rhsTy), st1) <- match wrapped "Ok" with
            | .ok v => pure v
            | .error err => match wrapped "Just" with
              | .ok v => pure v
              | .error _ => throw err
          finishTryBind b.pat b.span trhs rhsTy st1 rest
        else if isCaseWithArmTry b.rhs then
          match inferExpr fuel' clearCtx locals b.rhs st with
          | .ok ((trhs, rhsTy), st1) =>
            let ((tpat, patBinds), st2) <- checkPat 64 ctx.tenv ctx.ctorLookup ctx.recLookup true none b.pat rhsTy st1
            checkDuplicatePatVars patBinds
            let consumed := collectTExprMovedVars 128 ctx.tenv st2.linearRigidVars st2.subst trhs
            let nextDefers := disarmDefers st2 activeDefers consumed patBinds
            let ((trest, restTy), st3) <- inferLetSeq fuel' ctx (patBinds ++ locals) (patBinds ++ added) nextDefers rest body sp st2
            return ((.letIn [{ pat := tpat, patTy := rhsTy, rhs := trhs }] trest restTy sp, restTy), st3)
          | .error _ =>
            let okWrapped := wrapCaseTailInCtor 64 "Ok" b.rhs
            match inferExpr fuel' clearCtx locals okWrapped st with
            | .ok ((trhs, rhsTy), st1) =>
              finishTryBind b.pat b.span trhs rhsTy st1 rest
            | .error errOk =>
              if (errOk.message.splitOn "cannot use `try` on `Maybe`").length >= 2 then
                let justWrapped := wrapCaseTailInCtor 64 "Just" b.rhs
                let ((trhs, rhsTy), st1) <- inferExpr fuel' clearCtx locals justWrapped st
                finishTryBind b.pat b.span trhs rhsTy st1 rest
              else
                throw errOk
        else
          let ((trhs, rhsTy), st1) <- inferExpr fuel' clearCtx locals b.rhs st
          let ((tpat, patBinds), st2) <- checkPat 64 ctx.tenv ctx.ctorLookup ctx.recLookup true none b.pat rhsTy st1
          checkDuplicatePatVars patBinds
          let consumed := collectTExprMovedVars 128 ctx.tenv st2.linearRigidVars st2.subst trhs
          let nextDefers := disarmDefers st2 activeDefers consumed patBinds
          let ((trest, restTy), st3) <- inferLetSeq fuel' ctx (patBinds ++ locals) (patBinds ++ added) nextDefers rest body sp st2
          return ((.letIn [{ pat := tpat, patTy := rhsTy, rhs := trhs }] trest restTy sp, restTy), st3)
      | .tryBind =>
        let (rhs', preTryBinds, _) <- extractExprTryBinds 256 b.rhs 0
        if !preTryBinds.isEmpty then
          inferLetSeq fuel' ctx locals added activeDefers (preTryBinds ++ [{ b with rhs := rhs' }] ++ rest) body sp st
        else
          let ((trhs, rhsTy), st1) <- inferExpr fuel' clearCtx locals b.rhs st
          finishTryBind b.pat b.span trhs rhsTy st1 rest

private def inferExpr (fuel : Nat) (ctx : ResolveCtx)
    (locals : List LocalBinding) (e : Expr) (st : TCState) :
    Except TypeError ((TExpr × InferTy) × TCState) := do
  match fuel with
  | 0 => throw { span := e.span, message := "internal typechecker recursion limit exceeded" }
  | fuel' + 1 =>
    match e with
    | .intLit n sp => return ((.intLit n sp, .int), st)
    | .int32Lit n sp => return ((.int32Lit n sp, .int32), st)
    | .uint32Lit n sp => return ((.uint32Lit n sp, .uint32), st)
    | .uint64Lit n sp => return ((.uint64Lit n sp, .uint64), st)
    | .byteLit n sp => return ((.byteLit n sp, .byte), st)
    | .floatLit f sp => return ((.floatLit f sp, .float), st)
    | .float32Lit f sp => return ((.float32Lit f sp, .float32), st)
    | .boolLit b sp => return ((.boolLit b sp, .bool), st)
    | .charLit c sp => return ((.charLit c sp, .char), st)
    | .stringLit s sp => return ((.stringLit s sp, .string), st)
    | .unitLit sp => return ((.unitLit sp, .unit), st)
    | .hole lbl sp =>
      let (tv, st1) := freshTyVar st
      let envSnap := locals.map (fun b => (b.name, b.ty))
      let rec' : HoleRecord := { label := lbl, expected := tv, env := envSnap, span := sp }
      return ((.unitLit sp, tv), { st1 with holes := rec' :: st1.holes })
    | .var name sp =>
      match lookupLocal name locals with
      | some b =>
        return ((.localVar b.ref b.ty sp, b.ty), { st with usedBinds := b.id :: st.usedBinds })
      | none =>
        match lookupTopScheme name ctx.tops with
        | some (canonName, sc) =>
          let stM :=
            match ctx.exposedValOrigin.find? (fun (cn, _, _) => cn == canonName) with
            | some (_, mn, exn) => markExposedUsed mn exn st
            | none => st
          let ((instTy, instArgs), st1) := instantiateScheme sp sc stM
          if canonName.startsWith gatedPrimTypePrefix then
            -- `import Std.Time exposing (nowMs)`: the canonical name is `%Time.nowMs`.
            match (canonName.drop 1).toString.splitOn "." with
            | [ns, member] =>
              match lookupBuiltin? ns member with
              | some (op, _) =>
                checkBuiltinLayer ctx.curLayer op ns member sp
                return ((.builtinRef op instArgs instTy sp, instTy), st1)
              | none => throw { span := sp, message := s!"unbound identifier `{name}`" }
            | _ => throw { span := sp, message := s!"unbound identifier `{name}`" }
          else if sc.isForeign then
            return ((.foreignRef canonName sc.cSymbol instTy sp, instTy), st1)
          else
            match instTy with
            | .fn _ _ _ =>
              return ((.topRef canonName instArgs instTy sp, instTy), st1)
            | _ =>
              return ((.call (.topRef canonName instArgs (.fn [] instTy) sp) [] instTy sp, instTy), st1)
        | none =>
          if name == "assert" then
            let assertTy := InferTy.fn [.bool] .unit
            return ((.builtinRef .assertCond [] assertTy sp, assertTy), st)
          else
            throw { span := sp, message := s!"unbound identifier `{name}`" }
    | .qualVar modName member sp =>
      -- 1. Values exported by an imported module
      let imp? := ctx.imports.find? (fun imp => imp.aliasName == modName)
      let exportedBy? := imp?.filter (fun imp => imp.iface.exports.any (fun ex => ex.kind == .value && ex.name == member))
      match exportedBy? with
      | some imp =>
        let stM := markImportUsed imp.modName st
        match imp.iface.fnSchemes.find? (fun (surf, _, _) => surf == member) with
        | some (_, canonName, sc) =>
          let ((instTy, instArgs), st1) := instantiateScheme sp sc stM
          if sc.isForeign then
            return ((.foreignRef canonName sc.cSymbol instTy sp, instTy), st1)
          else
            match instTy with
            | .fn _ _ _ => return ((.topRef canonName instArgs instTy sp, instTy), st1)
            | _ => return ((.call (.topRef canonName instArgs (.fn [] instTy) sp) [] instTy sp, instTy), st1)
        | none =>
          throw { span := sp, message := s!"unknown value `{member}` in module `{imp.modName}`" }
      | none =>
        -- 2. Compiler-implemented functions: an imported builtin module (under any alias), an
        --    always-in-scope namespace (also when a prelude extension such as `Std.Array` shares it),
        --    or the namespace of an exposed builtin type (`SlotId.compare`).
        let isExtension := imp?.any (fun imp => isPreludeExtension imp.modName imp.aliasName)
        let builtinNs? : Option (String × Option (String × Option String)) :=
          match imp? with
          | some imp =>
            match imp.builtin? with
            | some b => some (b.ns, some (imp.modName, none))
            | none => if isExtension then some (modName, none) else none
          | none =>
            if alwaysInScopeNamespaces.contains modName then some (modName, none)
            else
              match ctx.typeLookupWithOrigin modName with
              | some (canon, orig?) =>
                if canon == gatedPrimTypePrefix ++ modName then some (modName, orig?) else none
              | none => none
        let builtin? := builtinNs?.bind fun (ns, orig?) =>
          (lookupBuiltin? ns member).map (fun (op, sc) => (op, sc, orig?))
        match builtin? with
        | some (op, sc, orig?) =>
          checkBuiltinLayer ctx.curLayer op modName member sp
          let ((instTy, instArgs), st1) := instantiateScheme sp sc (recordOriginUse orig? st)
          return ((.builtinRef op instArgs instTy sp, instTy), st1)
        | none =>
          -- 3. Check `Type.compare` (`deriving (Ord)`) & `Type.debug` (`deriving (Debug)`) on visible local/exposed/prelude types ONLY
          if (imp?.isNone || isExtension) && (member == "compare" || member == "debug") then
            let ordTy := InferTy.con "Ordering" [] []
            let canonAndOrig? : Option (String × Option (String × Option String)) :=
              match ctx.typeLookupWithOrigin modName with
              | some res => some res
              | none =>
                if ["Ordering", "Maybe", "Result", "IoError", "FileStat"].contains modName then some (modName, none) else none
            match canonAndOrig? with
            | none => throw { span := sp, message := s!"unknown qualified identifier `{modName}.{member}`" }
            | some (canonT, orig?) =>
              let stM := recordOriginUse orig? st
              match ctx.tenv.findAdt canonT with
              | some adt =>
                if member == "compare" then
                  if !adt.hasOrd then
                    throw { span := sp, message := s!"`{modName}` does not derive `Ord` (add `deriving (Ord)` to generate `{modName}.compare`)" }
                  let (instArgs, st1) := freshTyVars adt.typeParams.length stM
                  let t := InferTy.con adt.name adt.lifetimeParams instArgs
                  let cmpTy := InferTy.fn [.borrow "_elid0" t, .borrow "_elid1" t] ordTy
                  let newOrds := instArgs.map (fun tv => { ty := tv, span := sp : EqConstraint })
                  let st2 := { st1 with ordChecks := newOrds ++ st1.ordChecks }
                  return ((.derivedCompareRef adt.name instArgs cmpTy sp, cmpTy), st2)
                else
                  if !adt.hasDebug then
                    throw { span := sp, message := s!"`{modName}` does not derive `Debug` (add `deriving (Debug)` to generate `{modName}.debug`)" }
                  let (instArgs, st1) := freshTyVars adt.typeParams.length stM
                  let t := InferTy.con adt.name adt.lifetimeParams instArgs
                  let dbgTy := InferTy.fn [.borrow "_elid0" t] .string
                  return ((.derivedDebugRef adt.name instArgs dbgTy sp, dbgTy), st1)
              | none =>
                match ctx.tenv.findRecord canonT with
                | some recInfo =>
                  if member == "compare" then
                    if !recInfo.hasOrd then
                      throw { span := sp, message := s!"`{modName}` does not derive `Ord` (add `deriving (Ord)` to generate `{modName}.compare`)" }
                    let (instArgs, st1) := freshTyVars recInfo.typeParams.length stM
                    let t := InferTy.con recInfo.name recInfo.lifetimeParams instArgs
                    let cmpTy := InferTy.fn [.borrow "_elid0" t, .borrow "_elid1" t] ordTy
                    let newOrds := instArgs.map (fun tv => { ty := tv, span := sp : EqConstraint })
                    let st2 := { st1 with ordChecks := newOrds ++ st1.ordChecks }
                    return ((.derivedCompareRef recInfo.name instArgs cmpTy sp, cmpTy), st2)
                  else
                    if !recInfo.hasDebug then
                      throw { span := sp, message := s!"`{modName}` does not derive `Debug` (add `deriving (Debug)` to generate `{modName}.debug`)" }
                    let (instArgs, st1) := freshTyVars recInfo.typeParams.length stM
                    let t := InferTy.con recInfo.name recInfo.lifetimeParams instArgs
                    let dbgTy := InferTy.fn [.borrow "_elid0" t] .string
                    return ((.derivedDebugRef recInfo.name instArgs dbgTy sp, dbgTy), st1)
                | none =>
                  throw { span := sp, message := s!"unknown qualified identifier `{modName}.{member}`" }
          else
            match imp? with
            | some imp => throw { span := sp, message := s!"module `{imp.modName}` does not export `{member}`" }
            | none =>
              match builtinModuleOfNamespace? modName with
              | some b =>
                match lookupBuiltin? modName member with
                | some (op, _) =>
                  checkBuiltinLayer ctx.curLayer op modName member sp
                  if b.ns == modName then
                    throw { span := sp, message := s!"`{modName}.{member}` needs `import {b.moduleName}`" }
                  else
                    throw { span := sp, message := s!"`{modName}.{member}` needs `import {b.moduleName} exposing ({modName})`" }
                | none =>
                  if b.hasLibrary && b.ns == modName then
                    throw { span := sp, message := s!"`{modName}.{member}` needs `import {b.moduleName}`" }
                  throw { span := sp, message := s!"unknown qualified identifier `{modName}.{member}`" }
              | none =>
                match preludeExtensions.find? (fun (ns, _, l) => ns == modName && !Layer.canImport ctx.curLayer l) with
                | some (_, _, l) =>
                  throw { span := sp, message := s!"unknown qualified identifier `{modName}.{member}` (functions beyond the compiler built-ins on `{modName}` are only available in a `{l.name}` module)" }
                | none => throw { span := sp, message := s!"unknown qualified identifier `{modName}.{member}`" }
    | .ctor cname sp =>
      match ctx.ctorLookup cname with
      | none => throw { span := sp, message := s!"unknown constructor `{cname}` (or its type is exported opaquely)" }
      | some (adt, cinfo, orig?) =>
        let stM := recordOriginUse orig? st
        if adt.isOpaqueExternal then
          throw { span := sp, message := s!"cannot construct opaque type `{adt.displayName}`" }
        if !cinfo.fieldTys.isEmpty then
          throw { span := sp, message := s!"constructor `{cname}` expects {cinfo.fieldTys.length} argument(s) (Xylem has no implicit partial application)" }
        let (instArgs, st1) := freshTyVars cinfo.typeParams.length stM
        let resTy := InferTy.con cinfo.typeName cinfo.lifetimeParams instArgs
        return ((.ctorVal cinfo.name cinfo.typeName instArgs [] resTy sp, resTy), st1)
    | .qualCtor modName cname sp =>
      match ctx.imports.find? (fun imp => imp.aliasName == modName) with
      | none =>
        let qualName := s!"{modName}.{cname}"
        if (ctx.ctorLookup qualName).isSome then
          inferExpr fuel' ctx locals (.ctor qualName sp) st
        else
          throw { span := sp, message := s!"unknown module alias `{modName}` in qualified constructor `{modName}.{cname}`" }
      | some imp =>
        let stM := markImportUsed imp.modName st
        let found? := imp.iface.adts.findSome? fun a =>
          match a.ctors.find? (fun c => c.name == cname) with
          | some ci => some (a, ci)
          | none => none
        match found? with
        | none =>
          throw { span := sp, message := s!"module `{imp.modName}` has no constructor `{cname}`" }
        | some (adt, cinfo) =>
          let isOpenExport := imp.iface.exports.any (fun ex => ex.kind == .openType && ex.name == adt.displayName)
          if !isOpenExport then
            throw { span := sp, message := s!"cannot construct `{modName}.{cname}`: type `{adt.displayName}` is not exported openly from `{imp.modName}`" }
          if !cinfo.fieldTys.isEmpty then
            throw { span := sp, message := s!"constructor `{modName}.{cname}` expects {cinfo.fieldTys.length} argument(s) (Xylem has no implicit partial application)" }
          let (instArgs, st1) := freshTyVars cinfo.typeParams.length stM
          let resTy := InferTy.con cinfo.typeName cinfo.lifetimeParams instArgs
          return ((.ctorVal cname cinfo.typeName instArgs [] resTy sp, resTy), st1)
    | .tuple elems sp =>
      let mut curSt := st
      let mut telems : List TExpr := []
      let mut etys : List InferTy := []
      for el in elems do
        let ((te, ty), st1) <- inferExpr fuel' ctx locals el curSt
        curSt := st1
        telems := telems ++ [te]
        etys := etys ++ [ty]
      let resTy := InferTy.tuple etys
      return ((.tupleLit telems resTy sp, resTy), curSt)
    | .arrayLit elems sp =>
      let (elemTy, st0) := freshTyVar st
      let mut curSt := { st0 with affineChecks := { ty := elemTy, span := sp } :: st0.affineChecks }
      let mut telems : List TExpr := []
      for el in elems do
        let ((te, ty), st1) <- inferExpr fuel' ctx locals el curSt
        let s' <- unify st1.rigidVars el.span elemTy ty st1.subst
        curSt := { st1 with subst := s' }
        telems := telems ++ [te]
      let resTy := InferTy.array elemTy
      return ((.arrayLit telems elemTy resTy sp, resTy), curSt)
    | .recordLit tname fields sp =>
      match ctx.recLookup tname with
      | none => throw { span := sp, message := s!"unknown record type `{tname}` (or it is exported opaquely)" }
      | some (rinfo, orig?) =>
        let stM := recordOriginUse orig? st
        if rinfo.isOpaqueExternal then
          throw { span := sp, message := s!"cannot construct opaque record `{rinfo.displayName}`" }
        let (instArgs, st1) := freshTyVars rinfo.typeParams.length stM
        let mapping := rinfo.typeParams.zip instArgs
        let resTy := InferTy.con rinfo.name rinfo.lifetimeParams instArgs
        let mut curSt := st1
        let mut provided : List (String × TExpr) := []
        for (fname, fexpr) in fields do
          if provided.any (fun (n, _) => n == fname) then
            throw { span := fexpr.span, message := s!"duplicate field `{fname}` in record `{tname}`" }
          match rinfo.fields.find? (fun (n, _) => n == fname) with
          | none => throw { span := fexpr.span, message := s!"record `{tname}` has no field `{fname}`" }
          | some (_, rawFty) =>
            let ((tf, fty), st2) <- inferExpr fuel' ctx locals fexpr curSt
            let instFty := substVars mapping rawFty
            let s' <- unify st2.rigidVars fexpr.span instFty fty st2.subst
            curSt := { st2 with subst := s' }
            provided := provided ++ [(fname, tf)]
        let mut ordered : List (String × TExpr) := []
        for (rfName, _) in rinfo.fields do
          match provided.find? (fun (n, _) => n == rfName) with
          | none => throw { span := sp, message := s!"record `{tname}` construction is missing field `{rfName}`" }
          | some pair => ordered := ordered ++ [pair]
        return ((.recordLit rinfo.name instArgs ordered resTy sp, resTy), curSt)
    | .fieldAccess target fieldName sp =>
      let ((ttarget, targetTy), st1) <- inferExpr fuel' ctx locals target st
      let (viaBorrow, step) <- resolveRecordField ctx.tenv st1.linearRigidVars sp targetTy fieldName st1.subst
      return ((.fieldAccess ttarget viaBorrow step.recName step.recArgs step.fieldName step.fieldIdx step.fieldTy sp, step.fieldTy), st1)
    | .recordUpdate base updates sp =>
      let ((tbase, baseTy), st1) <- inferExpr fuel' ctx locals base st
      let (recName, recArgs) <-
        match applySubst st1.subst baseTy with
        | .borrow _ _ => throw { span := base.span, message := "cannot update a borrowed record (borrows are strictly read-only)" }
        | .con rn _ rargs =>
          match ctx.tenv.findRecord rn with
          | some rinfo =>
            if rinfo.isOpaqueExternal then
              throw { span := base.span, message := s!"cannot update opaque record `{rinfo.displayName}`" }
            pure (rn, rargs)
          | none => throw { span := base.span, message := s!"cannot update non-record type `{rn}`" }
        | .vec2 => pure ("$Vec2", [])
        | .vec3 => pure ("$Vec3", [])
        | .vec4 => pure ("$Vec4", [])
        | other => throw { span := base.span, message := s!"cannot update non-record type `{other.render}`" }
      let mut curSt := st1
      let mut resolvedUpdates : List (List ResolvedFieldStep × TExpr) := []
      let mut seenPaths : List (List String) := []
      let isPathPrefix (a b : List String) : Bool :=
        a.length <= b.length && (a.zip b).all (fun (x, y) => x == y)
      for (path, valExpr) in updates do
        if seenPaths.contains path then
          throw { span := valExpr.span, message := s!"duplicate field update path `{String.intercalate "." path}`" }
        if seenPaths.any (fun prev => isPathPrefix prev path || isPathPrefix path prev) then
          throw { span := valExpr.span, message := s!"overlapping record update path `{String.intercalate "." path}`" }
        seenPaths := path :: seenPaths
        let mut curTy := baseTy
        let mut steps : List ResolvedFieldStep := []
        for seg in path do
          let (stepViaBorrow, step) <- resolveRecordField ctx.tenv curSt.linearRigidVars valExpr.span curTy seg curSt.subst
          if stepViaBorrow then
            throw { span := valExpr.span, message := s!"cannot update field `{seg}` through a read-only borrow" }
          steps := steps ++ [step]
          curTy := step.fieldTy
        -- Overwriting a field drops its old value, so `.linear` fields can NEVER be overwritten!
        if classifyOwnership ctx.tenv curSt.linearRigidVars curSt.subst curTy == .linear then
          throw { span := valExpr.span, message := s!"cannot overwrite linear field `{String.intercalate "." path}` with record update (destructure and explicitly discharge it instead)" }
        curSt := { curSt with affineChecks := { ty := curTy, span := valExpr.span } :: curSt.affineChecks }
        let ((tval, valTy), st2) <- inferExpr fuel' ctx locals valExpr curSt
        let s' <- unify st2.rigidVars valExpr.span curTy valTy st2.subst
        curSt := { st2 with subst := s' }
        resolvedUpdates := resolvedUpdates ++ [(steps, tval)]
      return ((.recordUpdate tbase recName recArgs resolvedUpdates baseTy sp, baseTy), curSt)
    | .borrow target sp =>
      let ((ttarget, targetTy), st1) <- inferExpr fuel' ctx locals target st
      match applySubst st1.subst targetTy with
      | .borrow lt inner =>
        -- Re-borrowing `&r` produces `&'lt inner` cleanly
        return ((.borrow ttarget (.borrow lt inner) sp, .borrow lt inner), st1)
      | other =>
        let bTy := InferTy.borrow "_local" other
        return ((.borrow ttarget bTy sp, bTy), st1)
    | .copyExpr target sp =>
      let ((ttarget, targetTy), st1) <- inferExpr fuel' ctx locals target st
      let (srcIsBorrow, ownedTy) :=
        match applySubst st1.subst targetTy with
        | .borrow _ inner => (true, inner)
        | other => (false, other)
      if classifyOwnership ctx.tenv st1.linearRigidVars st1.subst ownedTy == .linear then
        throw { span := sp, message := s!"cannot `copy` linear type `{ownedTy.render}`" }
      let st2 := { st1 with affineChecks := { ty := ownedTy, span := sp } :: st1.affineChecks }
      return ((.copyExpr ttarget srcIsBorrow ownedTy sp, ownedTy), st2)
    | .lambda params body sp =>
      let mut curSt := st
      let mut paramBinds : List LocalBinding := []
      let mut typedParams : List (TPat × InferTy) := []
      let mut paramTys : List InferTy := []
      for p in params do
        let (tv, st1) := freshTyVar curSt
        let ((tp, bs), st2) <- checkPat 64 ctx.tenv ctx.ctorLookup ctx.recLookup true none p tv st1
        curSt := st2
        paramBinds := bs ++ paramBinds
        typedParams := typedParams ++ [(tp, tv)]
        paramTys := paramTys ++ [tv]
      checkDuplicatePatVars paramBinds
      let lamCtx := { ctx with enclosingErrDefers := [], loopSelf := none }
      let bodyW <- wrapExprTry body
      let ((tbody, bodyTy), stEnd) <- inferExpr fuel' lamCtx (paramBinds ++ locals) bodyW curSt
      checkUnused paramBinds stEnd
      let fnTy := InferTy.fn paramTys bodyTy
      return ((.lambda typedParams tbody fnTy sp, fnTy), stEnd)
    | .app _ _ sp =>
      let (head, args) := collectAppSpine e []
      match head with
      | .ctor cname csp =>
        match ctx.ctorLookup cname with
        | none => throw { span := csp, message := s!"unknown constructor `{cname}` (or its type is exported opaquely)" }
        | some (adt, cinfo, orig?) =>
          let stM := recordOriginUse orig? st
          if adt.isOpaqueExternal then
            throw { span := csp, message := s!"cannot construct opaque type `{adt.displayName}`" }
          if args.length != cinfo.fieldTys.length then
            throw { span := sp, message := s!"constructor `{cname}` expects {cinfo.fieldTys.length} argument(s), got {args.length}" }
          let (instArgs, st1) := freshTyVars cinfo.typeParams.length stM
          let mapping := cinfo.typeParams.zip instArgs
          let resTy := InferTy.con cinfo.typeName cinfo.lifetimeParams instArgs
          let mut curSt := st1
          let mut targs : List TExpr := []
          for (a, fty) in args.zip cinfo.fieldTys do
            let ((ta, aTy), st2) <- inferExpr fuel' ctx locals a curSt
            let instFty := substVars mapping fty
            let s' <- unify st2.rigidVars a.span instFty aTy st2.subst
            curSt := { st2 with subst := s' }
            targs := targs ++ [ta]
          return ((.ctorVal cinfo.name cinfo.typeName instArgs targs resTy sp, resTy), curSt)
      | .qualCtor modName cname csp =>
        match ctx.imports.find? (fun imp => imp.aliasName == modName) with
        | none =>
          let qualName := s!"{modName}.{cname}"
          if (ctx.ctorLookup qualName).isSome then
            inferExpr fuel' ctx locals (args.foldl (fun f a => .app f a sp) (.ctor qualName csp)) st
          else
            throw { span := csp, message := s!"unknown module alias `{modName}` in qualified constructor `{modName}.{cname}`" }
        | some imp =>
          let stM := markImportUsed imp.modName st
          let found? := imp.iface.adts.findSome? fun a =>
            match a.ctors.find? (fun c => c.name == cname) with
            | some ci => some (a, ci)
            | none => none
          match found? with
          | none =>
            throw { span := csp, message := s!"module `{imp.modName}` has no constructor `{cname}`" }
          | some (adt, cinfo) =>
            let isOpenExport := imp.iface.exports.any (fun ex => ex.kind == .openType && ex.name == adt.displayName)
            if !isOpenExport then
              throw { span := csp, message := s!"cannot construct `{modName}.{cname}`: type `{adt.displayName}` is not exported openly from `{imp.modName}`" }
            if args.length != cinfo.fieldTys.length then
              throw { span := sp, message := s!"constructor `{modName}.{cname}` expects {cinfo.fieldTys.length} argument(s), got {args.length}" }
            let (instArgs, st1) := freshTyVars cinfo.typeParams.length stM
            let mapping := cinfo.typeParams.zip instArgs
            let resTy := InferTy.con cinfo.typeName cinfo.lifetimeParams instArgs
            let mut curSt := st1
            let mut targs : List TExpr := []
            for (a, fty) in args.zip cinfo.fieldTys do
              let ((ta, aTy), st2) <- inferExpr fuel' ctx locals a curSt
              let instFty := substVars mapping fty
              let s' <- unify st2.rigidVars a.span instFty aTy st2.subst
              curSt := { st2 with subst := s' }
              targs := targs ++ [ta]
            return ((.ctorVal cname cinfo.typeName instArgs targs resTy sp, resTy), curSt)
      | _ =>
        let ((thead, headTy), st1) <- inferExpr fuel' ctx locals head st
        let mut curSt := st1
        let mut targs : List TExpr := []
        let mut argTys : List InferTy := []
        let expParamTys? : Option (List InferTy) :=
          match (peelBorrows 32 st1.subst headTy).2 with
          | .fn ps _ _ => if ps.length == args.length then some ps else none
          | _ => none
        let mut argIdx : Nat := 0
        for a in args do
          let expArgTy? : Option InferTy :=
            match expParamTys? with
            | some ps => ps[argIdx]?.map (applySubst curSt.subst)
            | none => none
          let ((ta, aTy), st2) <-
            match a, expArgTy? with
            | .lambda params body lsp, some (.fn expPs _ _) =>
              if expPs.length == params.length then do
                let mut lamSt := curSt
                let mut paramBinds : List LocalBinding := []
                let mut typedParams : List (TPat × InferTy) := []
                let mut paramTys : List InferTy := []
                for (p, ep) in params.zip expPs do
                  let ep' := applySubst lamSt.subst ep
                  let ((tp, bs), s2) <- checkPat 64 ctx.tenv ctx.ctorLookup ctx.recLookup true none p ep' lamSt
                  lamSt := s2
                  paramBinds := bs ++ paramBinds
                  typedParams := typedParams ++ [(tp, ep')]
                  paramTys := paramTys ++ [ep']
                checkDuplicatePatVars paramBinds
                let lamCtx := { ctx with enclosingErrDefers := [], loopSelf := none }
                let bodyW <- wrapExprTry body
                let ((tbody, bodyTy), stEnd) <- inferExpr fuel' lamCtx (paramBinds ++ locals) bodyW lamSt
                checkUnused paramBinds stEnd
                let fnTy := InferTy.fn paramTys bodyTy
                pure ((.lambda typedParams tbody fnTy lsp, fnTy), stEnd)
              else
                inferExpr fuel' ctx locals a curSt
            | _, _ =>
              inferExpr fuel' ctx locals a curSt
          -- Eagerly propagate known argument types left-to-right so later lambda args
          -- (e.g. `Par.map &xs (\x -> ...)`, `GcArena.compact gc roots (\n -> ...)`) see them!
          curSt <-
            match expArgTy? with
            | some expTy => do
              let sStep <- unify st2.rigidVars a.span expTy aTy st2.subst
              pure { st2 with subst := sStep }
            | none => pure st2
          targs := targs ++ [ta]
          argTys := argTys ++ [aTy]
          argIdx := argIdx + 1
        let (retTy, st3) := freshTyVar curSt
        let (_, unwrappedHead) := peelBorrows 32 st3.subst headTy
        let s' <- unify st3.rigidVars sp unwrappedHead (.fn argTys retTy) st3.subst
        return ((.call thead targs retTy sp, retTy), { st3 with subst := s' })
    | .unary op arg sp =>
      let ((targ, argTy), st1) <- inferExpr fuel' ctx locals arg st
      match op with
      | .not =>
        let s' <- unify st1.rigidVars arg.span .bool argTy st1.subst
        return ((.unary .not targ .bool sp, .bool), { st1 with subst := s' })
      | .neg =>
        let nc : NumOpConstraint := { kind := .signedNeg, ty := argTy, span := sp }
        return ((.unary .neg targ argTy sp, argTy), { st1 with numChecks := nc :: st1.numChecks })
    | .binary op lhs rhs sp =>
      let ((tlhs, lhsTy), st1) <- inferExpr fuel' ctx locals lhs st
      let ((trhs, rhsTy), st2) <- inferExpr fuel' ctx locals rhs st1
      match op with
      | .add | .sub | .mul | .div =>
        let s1 <- unify st2.rigidVars sp lhsTy rhsTy st2.subst
        let opName := match op with | .add => "+" | .sub => "-" | .mul => "*" | _ => "/"
        let nc : NumOpConstraint := { kind := .arith opName, ty := lhsTy, span := sp }
        return ((.binary op tlhs trhs lhsTy lhsTy sp, lhsTy), { st2 with subst := s1, numChecks := nc :: st2.numChecks })
      | .mod =>
        let s1 <- unify st2.rigidVars sp lhsTy rhsTy st2.subst
        let nc : NumOpConstraint := { kind := .intMod, ty := lhsTy, span := sp }
        return ((.binary .mod tlhs trhs lhsTy lhsTy sp, lhsTy), { st2 with subst := s1, numChecks := nc :: st2.numChecks })
      | .lt | .le | .gt | .ge =>
        let s1 <- unify st2.rigidVars sp lhsTy rhsTy st2.subst
        let opName := match op with | .lt => "<" | .le => "<=" | .gt => ">" | _ => ">="
        let nc : NumOpConstraint := { kind := .ordered opName, ty := lhsTy, span := sp }
        return ((.binary op tlhs trhs lhsTy .bool sp, .bool), { st2 with subst := s1, numChecks := nc :: st2.numChecks })
      | .and | .or =>
        let s1 <- unify st2.rigidVars lhs.span .bool lhsTy st2.subst
        let s2 <- unify st2.rigidVars rhs.span .bool rhsTy s1
        return ((.binary op tlhs trhs .bool .bool sp, .bool), { st2 with subst := s2 })
      | .eq | .neq =>
        let s1 <- unify st2.rigidVars sp lhsTy rhsTy st2.subst
        let eqC : EqConstraint := { ty := lhsTy, span := sp }
        let st3 := { st2 with subst := s1, eqChecks := eqC :: st2.eqChecks }
        return ((.binary op tlhs trhs lhsTy .bool sp, .bool), st3)
      | .pipe =>
        throw { span := sp, message := "internal error: `|>` was not desugared before typechecking" }
    | .recur _ sp =>
      throw { span := sp, message := "`recur` must be in tail position of the innermost `loop` (not inside a lambda or argument)" }
    | .loopIn label slots measure body sp =>
      let localName := label.getD s!"#{sp.startPos.offset}"
      let self := s!"{ctx.curFnName}$loop${localName}"
      let exprs := body :: measure.toList
      let free := dedupStrings (exprs.flatMap (collectAstFreeVars 2048 slots))
      let captures := free.filter (fun n => (lookupLocal n locals).isSome)
      let byValue := exprs.flatMap (collectAstNames false 2048 slots)
      let (ret, st0) := freshTyVar st
      let mut cur := st0
      let mut params : List LocalBinding := []
      let mut initial : List TExpr := []
      for n in slots ++ captures do
        let some b := lookupLocal n locals | throw { span := sp, message := s!"missing loop binding `{n}`" }
        let ty := applySubst cur.subst b.ty
        let own := classifyOwnership ctx.tenv cur.linearRigidVars cur.subst ty
        let invariant := !slots.contains n
        if invariant && own == .linear then
          throw { span := sp, message := s!"linear resource `{n}` must be an explicit loop binding" }
        -- Don't prematurely turn an unknown unannotated parameter into a borrow.
        let unresolved := match ty with | .tVar id => !cur.rigidVars.contains id | _ => false
        let byRef := invariant && own != .copy && (!unresolved || !byValue.contains n)
        let paramTy := if byRef then InferTy.borrow "_local" ty else ty
        let arg := TExpr.localVar b.ref ty sp
        initial := initial ++ [if byRef then TExpr.borrow arg paramTy sp else arg]
        let (param, next) := freshBind n paramTy b.span cur
        params := params ++ [{param with internalName := some (n ++ loopParamSuffix)}]
        cur := { next with
          usedBinds := b.id :: next.usedBinds
          loopCopies := if invariant && unresolved && !byRef then b :: next.loopCopies else next.loopCopies
          affineChecks := if byRef then { ty, span := sp } :: next.affineChecks else next.affineChecks }
      let fnTy := InferTy.fn (params.map (·.ty)) ret
      let sc : Scheme := { ty := fnTy, quantVars := [], eqVars := [], linearVars := [] }
      let inner := { ctx with tops := (self, self, sc) :: ctx.tops, enclosingErrDefers := [], loopSelf := some self }
      let lowered <- lowerLoopTail fuel' params slots self body
      let ((tbody, bodyTy), st1) <- inferExpr fuel' inner params (← wrapExprTry lowered) cur
      let subst <- unify st1.rigidVars sp ret bodyTy st1.subst
      cur := { st1 with subst }
      let mut dec := none
      if let some d := measure then
        let ((td, dty), st2) <- inferExpr fuel' inner params d cur
        let subst <- unify st2.rigidVars d.span .int dty st2.subst
        cur := { st2 with subst }
        dec := some td
      checkUnused params cur
      if cur.loops.any (fun (_, f) => f.name == self) then
        throw { span := sp, message := s!"duplicate loop name `{localName}` in this function" }
      let helper : TFn :=
        { name := self, displayName := localName
        , quantVars := [], linearVars := [], eqVars := [], body := tbody, decreases := dec
        , params := params.map (fun p => (.var p.ref p.ty sp, p.ty)), retTy := ret, span := sp }
      let call := TExpr.call (.topRef self [] fnTy sp) initial ret sp
      return ((call, ret), {cur with loops := (ctx.curFnName, helper) :: cur.loops})
    | .tryExpr _ sp =>
      throw { span := sp, message := "`try` is only permitted in `let` bindings, `case` arms, or a `Result`/`Maybe`-returning body" }
    | .letIn binds body sp =>
      let hasSpecial :=
        !ctx.enclosingErrDefers.isEmpty ||
        binds.any (fun b => b.kind != .normal || exprHasUnscopedTry 128 b.rhs) ||
        exprHasUnscopedTry 128 body
      if !hasSpecial then
        let clearCtx := { ctx with enclosingErrDefers := [] }
        let mut curLocals := locals
        let mut added : List LocalBinding := []
        let mut tbinds : List TLetBind := []
        let mut curSt := st
        for b in binds do
          let ((trhs, rhsTy), st1) <- inferExpr fuel' clearCtx curLocals b.rhs curSt
          let ((tpat, patBinds), st2) <- checkPat 64 ctx.tenv ctx.ctorLookup ctx.recLookup true none b.pat rhsTy st1
          checkDuplicatePatVars patBinds
          curLocals := patBinds ++ curLocals
          added := patBinds ++ added
          tbinds := tbinds ++ [{ pat := tpat, patTy := rhsTy, rhs := trhs }]
          curSt := st2
        let ((tbody, bodyTy), st2) <- inferExpr fuel' ctx curLocals body curSt
        checkUnused added st2
        return ((.letIn tbinds tbody bodyTy sp, bodyTy), st2)
      else
        inferLetSeq fuel' ctx locals [] ctx.enclosingErrDefers binds body sp st
    | .caseGuards guards sp =>
      checkGuardExhaustiveness guards sp
      let clearCtx := { ctx with enclosingErrDefers := [] }
      let (resTy, st0) := freshTyVar st
      let mut curSt := st0
      let mut tguards : List TGuardBranch := []
      for g in guards do
        let tcond <-
          match g.cond with
          | none => pure none
          | some c =>
            if exprHasUnscopedTry 128 c then
              throw { span := c.span, message := "cannot use `try` inside a `case` guard condition; bind it before the `case`" }
            let ((tc, cTy), st1) <- inferExpr fuel' clearCtx locals c curSt
            let s' <- unify st1.rigidVars c.span .bool cTy st1.subst
            curSt := { st1 with subst := s' }
            pure (some tc)
        let bodyW <- wrapExprTry g.body
        let ((tbody, bTy), st2) <- inferExpr fuel' ctx locals bodyW curSt
        let s' <- unify st2.rigidVars g.body.span resTy bTy st2.subst
        curSt := { st2 with subst := s' }
        tguards := tguards ++ [{ cond := tcond, body := tbody }]
      return ((.caseGuards tguards resTy sp, resTy), curSt)
    | .caseOf scrut arms sp =>
      let clearCtx := { ctx with enclosingErrDefers := [] }
      let ((tscrut, scrutTy), st0) <- inferExpr fuel' clearCtx locals scrut st
      let (borrowLt?, _) := peelBorrows 32 st0.subst scrutTy
      let viaBorrow := borrowLt?.isSome
      let (resTy, st1) := freshTyVar st0
      let mut curSt := st1
      let mut tarms : List TCaseArm := []
      for arm in arms do
        let ((tpat, patBinds), st2) <- checkPat 64 ctx.tenv ctx.ctorLookup ctx.recLookup false borrowLt? arm.pat scrutTy curSt
        checkDuplicatePatVars patBinds
        curSt := st2
        let locals' := patBinds ++ locals
        match arm.body with
        | some bExpr =>
          let bExprW <- wrapExprTry bExpr
          let ((tbody, bTy), st3) <- inferExpr fuel' ctx locals' bExprW curSt
          let s' <- unify st3.rigidVars bExpr.span resTy bTy st3.subst
          curSt := { st3 with subst := s' }
          checkUnused patBinds curSt
          tarms := tarms ++ [{ pat := tpat, guards := [], body := some tbody }]
        | none =>
          checkGuardExhaustiveness arm.guards arm.span
          let mut tguards : List TGuardBranch := []
          for g in arm.guards do
            let tcond <-
              match g.cond with
              | none => pure none
              | some c =>
                if exprHasUnscopedTry 128 c then
                  throw { span := c.span, message := "cannot use `try` inside a `case` guard condition; bind it before the `case`" }
                let ((tc, cTy), stG1) <- inferExpr fuel' clearCtx locals' c curSt
                let s' <- unify stG1.rigidVars c.span .bool cTy stG1.subst
                curSt := { stG1 with subst := s' }
                pure (some tc)
            let bodyW <- wrapExprTry g.body
            let ((tbody, bTy), stG2) <- inferExpr fuel' ctx locals' bodyW curSt
            let s' <- unify stG2.rigidVars g.body.span resTy bTy stG2.subst
            curSt := { stG2 with subst := s' }
            tguards := tguards ++ [{ cond := tcond, body := tbody }]
          checkUnused patBinds curSt
          tarms := tarms ++ [{ pat := tpat, guards := tguards, body := none }]
      let (_, unwrappedScrut) := peelBorrows 32 curSt.subst scrutTy
      match unwrappedScrut with
      | .fn _ _ _ => throw { span := sp, message := "cannot pattern match on a function value" }
      | .tVar _ => throw { span := sp, message := "cannot determine scrutinee type for `case` exhaustiveness check" }
      | _ =>
        let oracle := buildMarangetOracle ctx.tenv
        let colTy := inferToMColTy 64 curSt.subst scrutTy
        let mpats <- tarms.mapM (fun a => tpatToMPat 64 ctx.tenv sp a.pat)
        match checkPatterns oracle colTy mpats with
        | .ok => pure ()
        | .redundantArm idx =>
          let armSp := match arms[idx]? with | some a => a.span | none => sp
          throw { span := armSp, message := "unreachable / redundant `case` arm" }
        | .missingPattern witness =>
          throw { span := sp, message := s!"non-exhaustive `case` expression: missing pattern `{witness}`" }
        | .depthExceeded msg =>
          throw { span := sp, message := msg }
      return ((.caseOf tscrut scrutTy viaBorrow tarms resTy sp, resTy), curSt)
end

private def formatHoleError (h : HoleRecord) (s : Subst) : TypeError :=
  let lblStr := match h.label with
    | none => "_?"
    | some l => s!"_?{l}"
  let expStr := (applySubst s h.expected).render
  let scopeLines :=
    if h.env.isEmpty then
      "  in scope: (none)"
    else
      let items := h.env.reverse.map (fun (n, t) => s!"    {n} : {(applySubst s t).render}")
      "  in scope:\n" ++ String.intercalate "\n" items
  { span := h.span
  , message := s!"typed hole `{lblStr}`\n  expected type: {expStr}\n{scopeLines}"
  }

/-- Provably injective module-name encoder: `_` -> `__`, `.` -> `_d`.
    Preserves single-segment names without `_`/`.` (e.g. `Unboxed` -> `Unboxed`), while
    strictly separating `module A.B` (`A_dB`) from `module A_B` (`A__B`) and `module A_dB` (`A__dB`). -/
def escapeModName (modName : String) : String :=
  String.ofList (modName.toList.foldr (fun c acc =>
    if c == '_' then '_' :: '_' :: acc
    else if c == '.' then '_' :: 'd' :: acc
    else c :: acc) [])

def qualifyName (modName : String) (isEntryMain : Bool) (name : String) : String :=
  if isEntryMain && name == "main" then "main"
  else s!"{escapeModName modName}${name}"

private def hasDupList (xs : List String) : Bool :=
  (xs.foldl (fun (dup, seen) x => if seen.contains x then (true, seen) else (dup, x :: seen)) (false, [])).1

/-- True iff resolved type `ty` directly or indirectly contains Layer 3 linear IO capabilities
    (`Console` or `File`), including through local/imported ADT or record definitions. -/
def hasIoCapType (tenv : TypeEnv) (s : Subst) (ty : InferTy) : Bool :=
  let rec check (fuel : Nat) (visited : List String) (t : InferTy) : Bool :=
    match fuel with
    | 0 => true -- conservative fail-closed
    | fuel' + 1 =>
      match applySubst s t with
      | .console | .file | .scope
      | .sender _ | .receiver _ | .reply _ | .awaiter _ | .reqSender _ _ | .reqReceiver _ _ => true
      | .array e | .slice _ e | .box e | .arena e | .arenaId e | .slotMap e | .slotId e | .compactSlotMap e | .compactSlotId e | .gcArena e | .gcId e | .borrow _ e =>
        check fuel' visited e
      | .secondaryMap k v | .compactSecondaryMap k v => check fuel' visited k || check fuel' visited v
      | .tuple es => es.any (check fuel' visited)
      | .fn ps r _ => ps.any (check fuel' visited) || check fuel' visited r
      | .con n _ args =>
        if args.any (check fuel' visited) then true
        else if visited.contains n then false
        else
          let vis' := n :: visited
          match tenv.findAdt n with
          | some adt => adt.ctors.any (fun c => c.fieldTys.any (check fuel' vis'))
          | none =>
            match tenv.findRecord n with
            | some r => r.fields.any (fun (_, fty) => check fuel' vis' fty)
            | none => false
      | _ => false
  check 64 [] ty

/-!
Stage 1 Global HM Principal Inference & Strict Written-Signature Helpers:
- Dependency-ordered Kosaraju SCCs over unannotated top-level functions (callees first).
- Principal `quantVars`, `eqVars`, and `linearVars` generalization for unannotated SCCs.
- Explicit-signature enforcement for higher-ranked borrow lifetimes and 2+-input return borrows.
- Intra-SCC recursive `.topRef` instantiation rewriting so `Lower.lean` receives matching `instArgs`.
-/

/-- Pure fuel-bounded Kosaraju SCC algorithm returning SCCs in **callees-first** topological order. -/
private def computeUnannotSccs (nodes : List String) (edges : List (String × List String)) :
    List (List String) :=
  let getAdj (g : List (String × List String)) (u : String) : List String :=
    match g.find? (fun (k, _) => k == u) with
    | some (_, nbrs) => nbrs
    | none => []
  let revEdges : List (String × List String) :=
    nodes.map fun v =>
      let callers := nodes.filter fun u => (getAdj edges u).contains v
      (v, callers)
  let rec dfs1 (fuel : Nat) (u : String) (vis : List String) (revPost : List String) :
      List String × List String :=
    match fuel with
    | 0 => (vis, revPost)
    | fuel' + 1 =>
      if vis.contains u then (vis, revPost)
      else
        let vis1 := u :: vis
        let (vis2, rp2) := (getAdj edges u).foldl (fun (vAcc, rAcc) w =>
          dfs1 fuel' w vAcc rAcc) (vis1, revPost)
        (vis2, u :: rp2)
  let dfsFuel := nodes.length * (nodes.length + 2) + 32
  let (_, revPost) := nodes.foldl (fun (vis, rp) u => dfs1 dfsFuel u vis rp) ([], [])
  let rec dfs2 (fuel : Nat) (u : String) (vis : List String) (comp : List String) :
      List String × List String :=
    match fuel with
    | 0 => (vis, comp)
    | fuel' + 1 =>
      if vis.contains u then (vis, comp)
      else
        let vis1 := u :: vis
        let comp1 := comp ++ [u]
        (getAdj revEdges u).foldl (fun (vAcc, cAcc) w =>
          dfs2 fuel' w vAcc cAcc) (vis1, comp1)
  let (_, sccsCalleesFirst) := revPost.foldl (fun (vis, sccs) u =>
    if vis.contains u then (vis, sccs)
    else
      let (vis', comp) := dfs2 dfsFuel u vis []
      (vis', comp :: sccs)) ([], [])
  sccsCalleesFirst

private def collectFreeTyVars (fuel : Nat) (s : Subst) (t : InferTy) (acc : List Nat) : List Nat :=
  match fuel with
  | 0 => acc
  | fuel' + 1 =>
    match applySubst s t with
    | .tVar id => if acc.contains id then acc else acc ++ [id]
    | .int | .int32 | .uint32 | .uint64 | .byte | .float | .float32 | .vec2 | .vec3 | .vec4
    | .bool | .char | .string | .strSlice _ | .unit | .console | .file | .scope => acc
    | .array e | .slice _ e | .box e | .arena e | .arenaId e | .slotMap e | .slotId e | .compactSlotMap e | .compactSlotId e | .gcArena e | .gcId e
    | .sender e | .receiver e | .reply e | .awaiter e | .borrow _ e => collectFreeTyVars fuel' s e acc
    | .reqSender q r | .reqReceiver q r | .secondaryMap q r | .compactSecondaryMap q r =>
      let a1 := collectFreeTyVars fuel' s q acc
      collectFreeTyVars fuel' s r a1
    | .tuple es => es.foldl (fun a e => collectFreeTyVars fuel' s e a) acc
    | .con _ _ args => args.foldl (fun a e => collectFreeTyVars fuel' s e a) acc
    | .fn ps r _ =>
      let a1 := ps.foldl (fun a p => collectFreeTyVars fuel' s p a) acc
      collectFreeTyVars fuel' s r a1

private def tyHasBorrowAny (fuel : Nat) (s : Subst) (t : InferTy) : Bool :=
  match fuel with
  | 0 => true -- fail-closed
  | fuel' + 1 =>
    match applySubst s t with
    | .borrow _ _ | .slice _ _ | .strSlice _ => true
    | .int | .int32 | .uint32 | .uint64 | .byte | .float | .float32 | .vec2 | .vec3 | .vec4
    | .bool | .char | .string | .unit | .console | .file | .scope | .tVar _ => false
    | .array e | .box e | .arena e | .arenaId e | .slotMap e | .slotId e | .compactSlotMap e | .compactSlotId e | .gcArena e | .gcId e
    | .sender e | .receiver e | .reply e | .awaiter e => tyHasBorrowAny fuel' s e
    | .reqSender q r | .reqReceiver q r | .secondaryMap q r | .compactSecondaryMap q r => tyHasBorrowAny fuel' s q || tyHasBorrowAny fuel' s r
    | .tuple es => es.any (tyHasBorrowAny fuel' s)
    | .con _ lts args => !lts.isEmpty || args.any (tyHasBorrowAny fuel' s)
    | .fn ps r _ => ps.any (tyHasBorrowAny fuel' s) || tyHasBorrowAny fuel' s r

private def hasHigherRankedBorrowTy (fuel : Nat) (s : Subst) (t : InferTy) : Bool :=
  match fuel with
  | 0 => true -- fail-closed
  | fuel' + 1 =>
    match applySubst s t with
    | .fn ps r _ =>
      ps.any (tyHasBorrowAny fuel' s) || tyHasBorrowAny fuel' s r
    | .int | .int32 | .uint32 | .uint64 | .byte | .float | .float32 | .vec2 | .vec3 | .vec4
    | .bool | .char | .string | .strSlice _ | .unit | .console | .file | .scope | .tVar _ => false
    | .array e | .slice _ e | .box e | .arena e | .arenaId e | .slotMap e | .slotId e | .compactSlotMap e | .compactSlotId e | .gcArena e | .gcId e
    | .sender e | .receiver e | .reply e | .awaiter e | .borrow _ e => hasHigherRankedBorrowTy fuel' s e
    | .reqSender q r | .reqReceiver q r | .secondaryMap q r | .compactSecondaryMap q r =>
      hasHigherRankedBorrowTy fuel' s q || hasHigherRankedBorrowTy fuel' s r
    | .tuple es => es.any (hasHigherRankedBorrowTy fuel' s)
    | .con _ _ args => args.any (hasHigherRankedBorrowTy fuel' s)

private def setOuterBorrowLtsConst (fuel : Nat) (ltName : String) (t : InferTy) : InferTy :=
  match fuel with
  | 0 => t
  | fuel' + 1 =>
    match t with
    | .borrow _ inner => .borrow ltName (setOuterBorrowLtsConst fuel' ltName inner)
    | .slice _ inner => .slice ltName (setOuterBorrowLtsConst fuel' ltName inner)
    | .strSlice _ => .strSlice ltName
    | .array e => .array (setOuterBorrowLtsConst fuel' ltName e)
    | .box e => .box (setOuterBorrowLtsConst fuel' ltName e)
    | .arena e => .arena (setOuterBorrowLtsConst fuel' ltName e)
    | .arenaId e => .arenaId (setOuterBorrowLtsConst fuel' ltName e)
    | .slotMap e => .slotMap (setOuterBorrowLtsConst fuel' ltName e)
    | .slotId e => .slotId (setOuterBorrowLtsConst fuel' ltName e)
    | .compactSlotMap e => .compactSlotMap (setOuterBorrowLtsConst fuel' ltName e)
    | .compactSlotId e => .compactSlotId (setOuterBorrowLtsConst fuel' ltName e)
    | .secondaryMap k v => .secondaryMap (setOuterBorrowLtsConst fuel' ltName k) (setOuterBorrowLtsConst fuel' ltName v)
    | .compactSecondaryMap k v => .compactSecondaryMap (setOuterBorrowLtsConst fuel' ltName k) (setOuterBorrowLtsConst fuel' ltName v)
    | .gcArena e => .gcArena (setOuterBorrowLtsConst fuel' ltName e)
    | .gcId e => .gcId (setOuterBorrowLtsConst fuel' ltName e)
    | .sender e => .sender (setOuterBorrowLtsConst fuel' ltName e)
    | .receiver e => .receiver (setOuterBorrowLtsConst fuel' ltName e)
    | .reply e => .reply (setOuterBorrowLtsConst fuel' ltName e)
    | .awaiter e => .awaiter (setOuterBorrowLtsConst fuel' ltName e)
    | .reqSender q r => .reqSender (setOuterBorrowLtsConst fuel' ltName q) (setOuterBorrowLtsConst fuel' ltName r)
    | .reqReceiver q r => .reqReceiver (setOuterBorrowLtsConst fuel' ltName q) (setOuterBorrowLtsConst fuel' ltName r)
    | .tuple es => .tuple (es.map (setOuterBorrowLtsConst fuel' ltName))
    | .con n lts args =>
      .con n (lts.map fun _ => ltName) (args.map (setOuterBorrowLtsConst fuel' ltName))
    | .fn ps r hrLts => .fn ps r hrLts -- nested function types have independent lifetime scopes
    | .int | .int32 | .uint32 | .uint64 | .byte | .float | .float32 | .vec2 | .vec3 | .vec4
    | .bool | .char | .string | .unit | .console | .file | .scope | .tVar _ => t

private def setOuterBorrowLtsFresh (fuel : Nat) (nextIdx : Nat) (t : InferTy) : InferTy × Nat :=
  match fuel with
  | 0 => (t, nextIdx)
  | fuel' + 1 =>
    match t with
    | .borrow _ inner =>
      let lt := s!"_elid{nextIdx}"
      let (inner', idx') := setOuterBorrowLtsFresh fuel' (nextIdx + 1) inner
      (.borrow lt inner', idx')
    | .slice _ inner =>
      let lt := s!"_elid{nextIdx}"
      let (inner', idx') := setOuterBorrowLtsFresh fuel' (nextIdx + 1) inner
      (.slice lt inner', idx')
    | .strSlice _ =>
      let lt := s!"_elid{nextIdx}"
      (.strSlice lt, nextIdx + 1)
    | .array e =>
      let (e', idx') := setOuterBorrowLtsFresh fuel' nextIdx e
      (.array e', idx')
    | .box e =>
      let (e', idx') := setOuterBorrowLtsFresh fuel' nextIdx e
      (.box e', idx')
    | .arena e =>
      let (e', idx') := setOuterBorrowLtsFresh fuel' nextIdx e
      (.arena e', idx')
    | .arenaId e =>
      let (e', idx') := setOuterBorrowLtsFresh fuel' nextIdx e
      (.arenaId e', idx')
    | .slotMap e =>
      let (e', idx') := setOuterBorrowLtsFresh fuel' nextIdx e
      (.slotMap e', idx')
    | .slotId e =>
      let (e', idx') := setOuterBorrowLtsFresh fuel' nextIdx e
      (.slotId e', idx')
    | .compactSlotMap e =>
      let (e', idx') := setOuterBorrowLtsFresh fuel' nextIdx e
      (.compactSlotMap e', idx')
    | .compactSlotId e =>
      let (e', idx') := setOuterBorrowLtsFresh fuel' nextIdx e
      (.compactSlotId e', idx')
    | .secondaryMap k v =>
      let (k', idx1) := setOuterBorrowLtsFresh fuel' nextIdx k
      let (v', idx2) := setOuterBorrowLtsFresh fuel' idx1 v
      (.secondaryMap k' v', idx2)
    | .compactSecondaryMap k v =>
      let (k', idx1) := setOuterBorrowLtsFresh fuel' nextIdx k
      let (v', idx2) := setOuterBorrowLtsFresh fuel' idx1 v
      (.compactSecondaryMap k' v', idx2)
    | .gcArena e =>
      let (e', idx') := setOuterBorrowLtsFresh fuel' nextIdx e
      (.gcArena e', idx')
    | .gcId e =>
      let (e', idx') := setOuterBorrowLtsFresh fuel' nextIdx e
      (.gcId e', idx')
    | .sender e =>
      let (e', idx') := setOuterBorrowLtsFresh fuel' nextIdx e
      (.sender e', idx')
    | .receiver e =>
      let (e', idx') := setOuterBorrowLtsFresh fuel' nextIdx e
      (.receiver e', idx')
    | .reply e =>
      let (e', idx') := setOuterBorrowLtsFresh fuel' nextIdx e
      (.reply e', idx')
    | .awaiter e =>
      let (e', idx') := setOuterBorrowLtsFresh fuel' nextIdx e
      (.awaiter e', idx')
    | .reqSender q r =>
      let (q', idx1) := setOuterBorrowLtsFresh fuel' nextIdx q
      let (r', idx2) := setOuterBorrowLtsFresh fuel' idx1 r
      (.reqSender q' r', idx2)
    | .reqReceiver q r =>
      let (q', idx1) := setOuterBorrowLtsFresh fuel' nextIdx q
      let (r', idx2) := setOuterBorrowLtsFresh fuel' idx1 r
      (.reqReceiver q' r', idx2)
    | .tuple es =>
      let (es', idx') := es.foldl (fun (acc, idx) e =>
        let (e', i') := setOuterBorrowLtsFresh fuel' idx e
        (acc ++ [e'], i')) ([], nextIdx)
      (.tuple es', idx')
    | .con n lts args =>
      let (lts', idx1) := lts.foldl (fun (acc, idx) _ =>
        (acc ++ [s!"_elid{idx}"], idx + 1)) ([], nextIdx)
      let (args', idx2) := args.foldl (fun (acc, idx) a =>
        let (a', i') := setOuterBorrowLtsFresh fuel' idx a
        (acc ++ [a'], i')) ([], idx1)
      (.con n lts' args', idx2)
    | .fn ps r hrLts => (.fn ps r hrLts, nextIdx)
    | .int | .int32 | .uint32 | .uint64 | .byte | .float | .float32 | .vec2 | .vec3 | .vec4
    | .bool | .char | .string | .unit | .console | .file | .scope | .tVar _ => (t, nextIdx)

private def syncTPatWithTy (fuel : Nat) (s : Subst) (p : TPat) (targetTy : InferTy) : TPat :=
  match fuel with
  | 0 => p
  | fuel' + 1 =>
    match p with
    | .wild _ sp => .wild targetTy sp
    | .var n _ sp => .var n targetTy sp
    | .boolLit v sp => .boolLit v sp
    | .intLit v sp => .intLit v sp
    | .fixedIntLit w v sp => .fixedIntLit w v sp
    | .charLit v sp => .charLit v sp
    | .unitLit sp => .unitLit sp
    | .tuple elems _ sp =>
      match targetTy with
      | .tuple ets =>
        .tuple ((elems.zip ets).map fun (ep, et) => syncTPatWithTy fuel' s ep et) targetTy sp
      | .borrow lt (.tuple ets) =>
        .tuple ((elems.zip ets).map fun (ep, et) =>
          syncTPatWithTy fuel' s ep (setOuterBorrowLtsConst 64 lt (applySubst s (match ep with
            | .wild t _ | .var _ t _ | .tuple _ t _ | .ctor _ _ _ _ t _ | .record _ _ _ _ t _ => t
            | _ => .borrow lt et)))) targetTy sp
      | _ => .tuple elems targetTy sp
    | .ctor cn tn ias args _ sp =>
      let (newIas, ltOpt?) :=
        match targetTy with
        | .con _ _ tArgs => (tArgs, none)
        | .borrow lt (.con _ _ tArgs) => (tArgs, some lt)
        | _ => (ias.map (applySubst s), none)
      let newArgs :=
        match ltOpt? with
        | some lt =>
          args.map fun ap =>
            let apt := applySubst s (match ap with
              | .wild t _ | .var _ t _ | .tuple _ t _ | .ctor _ _ _ _ t _ | .record _ _ _ _ t _ => t
              | _ => .unit)
            syncTPatWithTy fuel' s ap (setOuterBorrowLtsConst 64 lt apt)
        | none => args.map fun ap =>
            let apt := applySubst s (match ap with
              | .wild t _ | .var _ t _ | .tuple _ t _ | .ctor _ _ _ _ t _ | .record _ _ _ _ t _ => t
              | _ => .unit)
            syncTPatWithTy fuel' s ap apt
      .ctor cn tn newIas newArgs targetTy sp
    | .record tn ias fields om _ sp =>
      let (newIas, ltOpt?) :=
        match targetTy with
        | .con _ _ tArgs => (tArgs, none)
        | .borrow lt (.con _ _ tArgs) => (tArgs, some lt)
        | _ => (ias.map (applySubst s), none)
      let newFields :=
        fields.map fun (fn, fi, fp) =>
          let fpt := applySubst s (match fp with
            | .wild t _ | .var _ t _ | .tuple _ t _ | .ctor _ _ _ _ t _ | .record _ _ _ _ t _ => t
            | _ => .unit)
          let fpt' := match ltOpt? with | some lt => setOuterBorrowLtsConst 64 lt fpt | none => fpt
          (fn, fi, syncTPatWithTy fuel' s fp fpt')
      .record tn newIas newFields om targetTy sp

/-- Rewrite intra-SCC recursive `.topRef` calls to supply the generalized `instArgs` and normalized `ty`. -/
private def rewriteSccTopRefs (fuel : Nat) (sccMap : List (String × List InferTy × InferTy)) (e : TExpr) : TExpr :=
  match fuel with
  | 0 => e
  | fuel' + 1 =>
    match e with
    | .intLit v sp => .intLit v sp
    | .int32Lit v sp => .int32Lit v sp
    | .uint32Lit v sp => .uint32Lit v sp
    | .uint64Lit v sp => .uint64Lit v sp
    | .byteLit v sp => .byteLit v sp
    | .floatLit v sp => .floatLit v sp
    | .float32Lit v sp => .float32Lit v sp
    | .boolLit v sp => .boolLit v sp
    | .charLit v sp => .charLit v sp
    | .stringLit v sp => .stringLit v sp
    | .unitLit sp => .unitLit sp
    | .localVar n ty sp => .localVar n ty sp
    | .foreignRef fn sym ty sp => .foreignRef fn sym ty sp
    | .builtinRef op ias ty sp => .builtinRef op ias ty sp
    | .derivedCompareRef tn ias ty sp => .derivedCompareRef tn ias ty sp
    | .derivedDebugRef tn ias ty sp => .derivedDebugRef tn ias ty sp
    | .topRef fnName instArgs ty sp =>
      match sccMap.find? (fun (cn, _, _) => cn == fnName) with
      | some (_, newArgs, newSchemeTy) =>
        if instArgs.isEmpty then
          let newTy :=
            match ty with
            | .fn [] _ _ => .fn [] newSchemeTy
            | _ => newSchemeTy
          .topRef fnName newArgs newTy sp
        else .topRef fnName instArgs ty sp
      | none => .topRef fnName instArgs ty sp
    | .ctorVal cn tn ias args ty sp =>
      .ctorVal cn tn ias (args.map (rewriteSccTopRefs fuel' sccMap)) ty sp
    | .tupleLit elems ty sp =>
      .tupleLit (elems.map (rewriteSccTopRefs fuel' sccMap)) ty sp
    | .arrayLit elems ety ty sp =>
      .arrayLit (elems.map (rewriteSccTopRefs fuel' sccMap)) ety ty sp
    | .recordLit tn ias fields ty sp =>
      .recordLit tn ias (fields.map fun (k, v) => (k, rewriteSccTopRefs fuel' sccMap v)) ty sp
    | .fieldAccess t vb rn ras fn fi ty sp =>
      .fieldAccess (rewriteSccTopRefs fuel' sccMap t) vb rn ras fn fi ty sp
    | .recordUpdate base rn ras updates ty sp =>
      .recordUpdate (rewriteSccTopRefs fuel' sccMap base) rn ras
        (updates.map fun (steps, v) => (steps, rewriteSccTopRefs fuel' sccMap v)) ty sp
    | .borrow target ty sp => .borrow (rewriteSccTopRefs fuel' sccMap target) ty sp
    | .copyExpr target sb ty sp => .copyExpr (rewriteSccTopRefs fuel' sccMap target) sb ty sp
    | .lambda params body ty sp => .lambda params (rewriteSccTopRefs fuel' sccMap body) ty sp
    | .call callee args rty sp =>
      .call (rewriteSccTopRefs fuel' sccMap callee) (args.map (rewriteSccTopRefs fuel' sccMap)) rty sp
    | .unary op arg ty sp => .unary op (rewriteSccTopRefs fuel' sccMap arg) ty sp
    | .binary op lhs rhs oty rty sp =>
      .binary op (rewriteSccTopRefs fuel' sccMap lhs) (rewriteSccTopRefs fuel' sccMap rhs) oty rty sp
    | .letIn binds body ty sp =>
      .letIn (binds.map fun b => { b with rhs := rewriteSccTopRefs fuel' sccMap b.rhs })
        (rewriteSccTopRefs fuel' sccMap body) ty sp
    | .caseOf scrut sty vb arms ty sp =>
      .caseOf (rewriteSccTopRefs fuel' sccMap scrut) sty vb
        (arms.map fun arm =>
          { arm with
            guards := arm.guards.map fun g =>
              { cond := g.cond.map (rewriteSccTopRefs fuel' sccMap)
              , body := rewriteSccTopRefs fuel' sccMap g.body }
            body := arm.body.map (rewriteSccTopRefs fuel' sccMap) })
        ty sp
    | .caseGuards guards ty sp =>
      .caseGuards (guards.map fun g =>
        { cond := g.cond.map (rewriteSccTopRefs fuel' sccMap)
        , body := rewriteSccTopRefs fuel' sccMap g.body }) ty sp

/-! Exact linear-discharge check for inferring `Affine` vs `Linear` principal kinds on unannotated functions. -/

private abbrev LinSlot := String × Nat × Bool × Bool -- `(name, scopeId, isLinear, isMoved)`
private abbrev LinEnv := List LinSlot

/-- The type the checker gave `e`. -/
def TExpr.ty : TExpr -> InferTy
  | .intLit _ _ => .int
  | .int32Lit _ _ => .int32
  | .uint32Lit _ _ => .uint32
  | .uint64Lit _ _ => .uint64
  | .byteLit _ _ => .byte
  | .floatLit _ _ => .float
  | .float32Lit _ _ => .float32
  | .boolLit _ _ => .bool
  | .charLit _ _ => .char
  | .stringLit _ _ => .string
  | .unitLit _ => .unit
  | .localVar _ t _ | .topRef _ _ t _ | .foreignRef _ _ t _ | .builtinRef _ _ t _
  | .derivedCompareRef _ _ t _ | .derivedDebugRef _ _ t _ | .ctorVal _ _ _ _ t _ | .tupleLit _ t _ | .arrayLit _ _ t _
  | .recordLit _ _ _ t _ | .fieldAccess _ _ _ _ _ _ t _ | .recordUpdate _ _ _ _ t _
  | .borrow _ t _ | .copyExpr _ _ t _ | .lambda _ _ t _ | .call _ _ t _ | .unary _ _ t _
  | .binary _ _ _ _ t _ | .letIn _ _ t _ | .caseOf _ _ _ _ t _ | .caseGuards _ t _ => t

private def lookupLinSlot (name : String) : LinEnv -> Option LinSlot
  | [] => none
  | sl :: rest => if sl.1 == name then some sl else lookupLinSlot name rest

private def markLinSlotMoved (name : String) : LinEnv -> LinEnv
  | [] => []
  | (n, sid, isLin, isMv) :: rest =>
    if n == name then (n, sid, isLin, true) :: rest
    else (n, sid, isLin, isMv) :: markLinSlotMoved name rest

private def linScopeDischarged (scopeId : Nat) (env : LinEnv) : Bool :=
  env.all fun (_, sid, isLin, isMv) => !(sid == scopeId && isLin && !isMv)

private def mergeLinBranchEnvs (baseEnv : LinEnv) (branches : List LinEnv) : Option LinEnv := do
  let mut out : LinEnv := []
  for (name, sid, isLin, wasMv) in baseEnv do
    let states := branches.map fun bEnv =>
      match bEnv.find? (fun (n, s, _, _) => n == name && s == sid) with
      | some (_, _, _, mv) => mv
      | none => wasMv
    let anyMv := states.any id
    let allMv := states.all id
    if isLin && anyMv && !allMv then
      none
    out := out ++ [(name, sid, isLin, anyMv)]
  return out

private def bindLinPat (fuel : Nat) (tenv : TypeEnv) (linVars : List Nat) (s : Subst)
    (scopeId : Nat) (inBorrow : Bool) (p : TPat) : Option LinEnv :=
  match fuel with
  | 0 => none
  | fuel' + 1 =>
    match p with
    | .wild ty _ =>
      if !inBorrow && classifyOwnership tenv linVars s ty == .linear then none
      else some []
    | .var name ty _ =>
      let isLin := !inBorrow && classifyOwnership tenv linVars s ty == .linear
      if isLin && name.startsWith "_" then none
      else some [(name, scopeId, isLin, false)]
    | .boolLit _ _ | .intLit _ _ | .fixedIntLit _ _ _ | .charLit _ _ | .unitLit _ => some []
    | .tuple elems _ _ =>
      elems.foldlM (fun acc e => do
        let ps <- bindLinPat fuel' tenv linVars s scopeId inBorrow e
        some (ps ++ acc)) []
    | .ctor _ _ _ args _ _ =>
      args.foldlM (fun acc a => do
        let ps <- bindLinPat fuel' tenv linVars s scopeId inBorrow a
        some (ps ++ acc)) []
    | .record recName instArgs fields omittedIndices _ _ => do
      if !inBorrow then
        if let some rinfo := tenv.findRecord recName then
          let mapping := rinfo.typeParams.zip instArgs
          for idx in omittedIndices do
            if let some (_, rawFty) := rinfo.fields[idx]? then
              let instFty := substVars mapping rawFty
              if classifyOwnership tenv linVars s instFty == .linear then
                none
      fields.foldlM (fun acc (_, _, fp) => do
        let ps <- bindLinPat fuel' tenv linVars s scopeId inBorrow fp
        some (ps ++ acc)) []

private def checkLinExpr (fuel : Nat) (tenv : TypeEnv) (linVars : List Nat) (s : Subst)
    (scopeId : Nat) (env : LinEnv) (e : TExpr) : Option LinEnv :=
  match fuel with
  | 0 => none
  | fuel' + 1 =>
    match e with
    | .intLit _ _ | .int32Lit _ _ | .uint32Lit _ _ | .uint64Lit _ _ | .byteLit _ _
    | .floatLit _ _ | .float32Lit _ _ | .boolLit _ _ | .charLit _ _ | .stringLit _ _ | .unitLit _
    | .topRef _ _ _ _ | .foreignRef _ _ _ _ | .builtinRef _ _ _ _ | .derivedCompareRef _ _ _ _ | .derivedDebugRef _ _ _ _ =>
      some env
    | .localVar name _ _ =>
      match lookupLinSlot name env with
      | some (_, _, true, true) => none
      | some (_, _, true, false) => some (markLinSlotMoved name env)
      | _ => some env
    | .borrow target _ _ =>
      if isTPlaceExprLocal target then some env
      else
        if classifyOwnership tenv linVars s (TExpr.ty target) == .linear then none
        else checkLinExpr fuel' tenv linVars s scopeId env target
    | .copyExpr target srcIsBorrow ty _ =>
      if classifyOwnership tenv linVars s ty == .linear then none
      else if !srcIsBorrow && isTPlaceExprLocal target then some env
      else checkLinExpr fuel' tenv linVars s scopeId env target
    | .fieldAccess target viaBorrow recName recArgs _ fieldIdx ty _ =>
      if viaBorrow then
        checkLinExpr fuel' tenv linVars s scopeId env target
      else do
        let isCopyField := classifyOwnership tenv linVars s ty == .copy
        if !isCopyField || !isTPlaceExprLocal target then
          if let some rinfo := tenv.findRecord recName then
            let mapping := rinfo.typeParams.zip recArgs
            let mut idx : Nat := 0
            for (_, rawFty) in rinfo.fields do
              if idx != fieldIdx then
                let instFty := substVars mapping rawFty
                if classifyOwnership tenv linVars s instFty == .linear then
                  none
              idx := idx + 1
        if isCopyField && isTPlaceExprLocal target then some env
        else checkLinExpr fuel' tenv linVars s scopeId env target
    | .recordUpdate base _ _ updates _ _ => do
      let env1 <- updates.foldlM (fun cur (_, v) =>
        checkLinExpr fuel' tenv linVars s scopeId cur v) env
      checkLinExpr fuel' tenv linVars s scopeId env1 base
    | .ctorVal _ _ _ args _ _ | .tupleLit args _ _ | .arrayLit args _ _ _ =>
      args.foldlM (fun cur a => checkLinExpr fuel' tenv linVars s scopeId cur a) env
    | .recordLit _ _ fields _ _ =>
      fields.foldlM (fun cur (_, v) => checkLinExpr fuel' tenv linVars s scopeId cur v) env
    | .unary _ arg _ _ =>
      checkLinExpr fuel' tenv linVars s scopeId env arg
    | .binary .and lhs rhs _ _ _ | .binary .or lhs rhs _ _ _ => do
      let env1 <- checkLinExpr fuel' tenv linVars s scopeId env lhs
      let env2 <- checkLinExpr fuel' tenv linVars s scopeId env1 rhs
      mergeLinBranchEnvs env1 [env1, env2]
    | .binary .eq lhs rhs _ _ _ | .binary .neq lhs rhs _ _ _ => do
      let env1 <-
        if isTPlaceExprLocal lhs then some env
        else if classifyOwnership tenv linVars s (TExpr.ty lhs) == .linear then none
        else checkLinExpr fuel' tenv linVars s scopeId env lhs
      if isTPlaceExprLocal rhs then some env1
      else if classifyOwnership tenv linVars s (TExpr.ty rhs) == .linear then none
      else checkLinExpr fuel' tenv linVars s scopeId env1 rhs
    | .binary _ lhs rhs _ _ _ => do
      let env1 <- checkLinExpr fuel' tenv linVars s scopeId env lhs
      checkLinExpr fuel' tenv linVars s scopeId env1 rhs
    | .call callee args _ _ => do
      let env0 <- if isTPlaceExprLocal callee then some env else checkLinExpr fuel' tenv linVars s scopeId env callee
      args.foldlM (fun cur a => checkLinExpr fuel' tenv linVars s scopeId cur a) env0
    | .lambda params body _ _ => do
      let pns := params.foldl (fun acc (p, _) => acc ++ collectTPatNames 64 p) []
      let freeOuter := collectTExprFreeVarsLocal 1024 pns body
      for vname in freeOuter do
        match lookupLinSlot vname env with
        | some (_, _, true, _) => none
        | _ => pure ()
      let lamScope := scopeId + 1
      let lamParamEnv <- params.foldlM (fun acc (pp, _) => do
        let ps <- bindLinPat 64 tenv linVars s lamScope false pp
        some (ps ++ acc)) []
      let nonLinOuter := env.filter (fun (_, _, isLin, _) => !isLin)
      let lamEnd <- checkLinExpr fuel' tenv linVars s lamScope (lamParamEnv ++ nonLinOuter) body
      if !linScopeDischarged lamScope lamEnd then none
      else some env
    | .letIn binds body _ _ => do
      let letScope := scopeId + 1
      let mut curEnv := env
      for b in binds do
        let e1 <- checkLinExpr fuel' tenv linVars s letScope curEnv b.rhs
        let ps <- bindLinPat 64 tenv linVars s letScope false b.pat
        curEnv := ps ++ e1
      let endEnv <- checkLinExpr fuel' tenv linVars s letScope curEnv body
      if !linScopeDischarged letScope endEnv then none
      else some (endEnv.filter fun (_, sid, _, _) => sid != letScope)
    | .caseOf scrut scrutTy viaBorrow arms _ _ => do
      let envAfterScrut <-
        if viaBorrow then
          if isTPlaceExprLocal scrut then some env
          else if classifyOwnership tenv linVars s scrutTy == .linear then none
          else checkLinExpr fuel' tenv linVars s scopeId env scrut
        else
          checkLinExpr fuel' tenv linVars s scopeId env scrut
      let armScope := scopeId + 1
      let mut branchEnvs : List LinEnv := []
      for arm in arms do
        let ps <- bindLinPat 64 tenv linVars s armScope viaBorrow arm.pat
        let mut armEnv := ps ++ envAfterScrut
        if !arm.guards.isEmpty then
          for g in arm.guards do
            match g.cond with
            | some c =>
              armEnv <- checkLinExpr fuel' tenv linVars s armScope armEnv c
            | none => pure ()
            let bEnd <- checkLinExpr fuel' tenv linVars s armScope armEnv g.body
            if !linScopeDischarged armScope bEnd then none
            branchEnvs := branchEnvs ++ [bEnd.filter fun (_, sid, _, _) => sid != armScope]
        else if let some ab := arm.body then
          let bEnd <- checkLinExpr fuel' tenv linVars s armScope armEnv ab
          if !linScopeDischarged armScope bEnd then none
          branchEnvs := branchEnvs ++ [bEnd.filter fun (_, sid, _, _) => sid != armScope]
      mergeLinBranchEnvs envAfterScrut branchEnvs
    | .caseGuards guards _ _ => do
      let mut curEnv := env
      let mut branchEnvs : List LinEnv := []
      for g in guards do
        match g.cond with
        | some c =>
          curEnv <- checkLinExpr fuel' tenv linVars s scopeId curEnv c
        | none => pure ()
        let bEnd <- checkLinExpr fuel' tenv linVars s scopeId curEnv g.body
        branchEnvs := branchEnvs ++ [bEnd]
      mergeLinBranchEnvs env branchEnvs

private def canVarsBeLinearInFn (tenv : TypeEnv) (s : Subst) (fn : TFn) (candLinVars : List Nat) : Bool :=
  let fnScope : Nat := 1
  match fn.params.foldlM (fun acc (pp, _) => do
    let ps <- bindLinPat 64 tenv candLinVars s fnScope false pp
    some (ps ++ acc)) [] with
  | none => false
  | some paramEnv =>
    let decOk :=
      match fn.decreases with
      | none => true
      | some d => (checkLinExpr 2048 tenv candLinVars s fnScope paramEnv d).isSome
    if !decOk then false
    else
      match checkLinExpr 2048 tenv candLinVars s fnScope paramEnv fn.body with
      | none => false
      | some endEnv => linScopeDischarged fnScope endEnv

/-- Typecheck a single module given already-checked upstream `ModuleInterface`s.
    Returns `(TModule, ModuleInterface)`. -/
def typeCheckModuleWithImports (file : String) (m : Module) (isEntryModule : Bool)
    (upstreamIfaces : List ModuleInterface) :
    Except TypeError (TModule × ModuleInterface) := do
  let withFile (e : TypeError) : TypeError := { e with file := file }
  let liftErr {α : Type} (r : Except TypeError α) : Except TypeError α :=
    match r with | .ok a => .ok a | .error e => .error (withFile e)

  -- 1. Separate local declarations & check duplicates.
  let mut dataDecls : List DataDecl := []
  let mut recordDecls : List RecordDecl := []
  let mut sigs : List SigDecl := []
  let mut fns : List FnDecl := []
  let mut foreigns : List ForeignDecl := []
  for d in m.decls do
    match d with
    | .dataDecl dd =>
      if dataDecls.any (fun x => x.name == dd.name) || recordDecls.any (fun x => x.name == dd.name) then
        throw { file := file, span := dd.span, message := s!"duplicate type declaration `{dd.name}`" }
      dataDecls := dataDecls ++ [dd]
    | .recordDecl rd =>
      if dataDecls.any (fun x => x.name == rd.name) || recordDecls.any (fun x => x.name == rd.name) then
        throw { file := file, span := rd.span, message := s!"duplicate type declaration `{rd.name}`" }
      recordDecls := recordDecls ++ [rd]
    | .sig s =>
      if sigs.any (fun x => x.name == s.name) then
        throw { file := file, span := s.span, message := s!"duplicate type signature for `{s.name}`" }
      sigs := sigs ++ [s]
    | .fn f =>
      if fns.any (fun x => x.name == f.name) then
        throw { file := file, span := f.span, message := s!"duplicate definition of `{f.name}`" }
      fns := fns ++ [f]
    | .foreignDecl fd =>
      if foreigns.any (fun x => x.name == fd.name) then
        throw { file := file, span := fd.span, message := s!"duplicate foreign declaration `{fd.name}`" }
      foreigns := foreigns ++ [fd]

  -- 2. Resolve imports & build visible imported types/ctors/values.
  let mut impScopes : List ImportScope := []
  let mut importedAdts : List AdtInfo := []
  let mut importedRecs : List RecordInfo := []
  let mut exposedTypeMap : List (String × String × String × String) := [] -- `(surf, canon, modName, exName)`
  let mut exposedValSchemes : List (String × String × Scheme) := []
  let mut exposedValOrigin : List (String × String × String) := [] -- `(canonName, modName, exName)`
  let mut exposedOpenAdts : List (AdtInfo × String × String) := [] -- `(adt, modName, exName)`
  let mut exposedOpenRecs : List (RecordInfo × String × String) := [] -- `(rec, modName, exName)`

  let mut seenExposedOpenCtors : List String := []
  for imp in m.imports do
    if alwaysInScopeNamespaces.contains imp.aliasName && !isPreludeExtension imp.moduleName imp.aliasName then
      throw { file := file, span := imp.span, message := s!"import alias `{imp.aliasName}` cannot shadow built-in module `{imp.aliasName}`" }
    let builtin? := findBuiltinModule? imp.moduleName
    let source? := upstreamIfaces.find? (fun i => i.name == imp.moduleName)
    let iface <-
      match builtin?.map (builtinModuleInterface · imp.span), source? with
      | some b, some lib => pure (b.withLibrary lib)
      | some b, none => pure b
      | none, some i => pure i
      | none, none => throw { file := file, span := imp.span, message := s!"unknown imported module `{imp.moduleName}`" }
    impScopes := impScopes ++ [{ aliasName := imp.aliasName, modName := imp.moduleName, iface := iface
                               , exposingItems := imp.exposingItems, builtin? := builtin? }]

    -- Add all upstream ADTs/records to `tenv` with proper opacity flags
    for adt in iface.adts do
      if !adt.isBuiltin && !importedAdts.any (fun a => a.name == adt.name) then
        let expItem? := iface.exports.find? (fun ex => ex.name == adt.displayName)
        let isOpaque := match expItem? with | some ex => ex.kind != .openType | none => true
        importedAdts := importedAdts ++ [{ adt with isOpaqueExternal := isOpaque }]
    for rinfo in iface.records do
      if !importedRecs.any (fun r => r.name == rinfo.name) then
        let expItem? := iface.exports.find? (fun ex => ex.name == rinfo.displayName)
        let isOpaque := match expItem? with | some ex => ex.kind != .openType | none => true
        importedRecs := importedRecs ++ [{ rinfo with isOpaqueExternal := isOpaque }]

    -- Process `exposing (...)` items (reject duplicate exposed values/types/open ctors across imports!)
    for ex in imp.exposingItems do
      let modEx? := iface.exports.find? (fun me => me.name == ex.name)
      let builtinVal? := if ex.kind == .value then builtin?.bind (fun b => (lookupBuiltin? b.ns ex.name).map (fun (_, sc) => (b.ns, sc))) else none
      match modEx? with
      | none =>
        match builtinVal? with
        | none => throw { file := file, span := ex.span, message := s!"module `{imp.moduleName}` does not export `{ex.name}`" }
        | some (ns, sc) =>
          if exposedValSchemes.any (fun (s, _, _) => s == ex.name) then
            throw { file := file, span := ex.span, message := s!"ambiguous duplicate exposed value `{ex.name}` from multiple imports" }
          let canon := s!"{gatedPrimTypePrefix}{ns}.{ex.name}"
          exposedValSchemes := exposedValSchemes ++ [(ex.name, canon, sc)]
          exposedValOrigin := (canon, imp.moduleName, ex.name) :: exposedValOrigin
      | some modEx =>
        match ex.kind with
        | .value =>
          if modEx.kind != .value then
            throw { file := file, span := ex.span, message := s!"`{ex.name}` in `{imp.moduleName}` is a type, not a value" }
          if exposedValSchemes.any (fun (s, _, _) => s == ex.name) then
            throw { file := file, span := ex.span, message := s!"ambiguous duplicate exposed value `{ex.name}` from multiple imports" }
          match iface.fnSchemes.find? (fun (s, _, _) => s == ex.name) with
          | some (surf, canon, sc) =>
            exposedValSchemes := exposedValSchemes ++ [(surf, canon, sc)]
            exposedValOrigin := (canon, imp.moduleName, ex.name) :: exposedValOrigin
          | none => throw { file := file, span := ex.span, message := s!"exported value `{ex.name}` missing from `{imp.moduleName}`" }
        | .opaqueType =>
          if modEx.kind == .value then
            throw { file := file, span := ex.span, message := s!"`{ex.name}` in `{imp.moduleName}` is a value, not a type" }
          if exposedTypeMap.any (fun (s, _, _, _) => s == ex.name) then
            throw { file := file, span := ex.span, message := s!"ambiguous duplicate exposed type `{ex.name}` from multiple imports" }
          let canon? : Option String :=
            match iface.adts.find? (fun a => a.displayName == ex.name) with
            | some a => some a.name
            | none =>
              match iface.records.find? (fun (r : RecordInfo) => r.displayName == ex.name) with
              | some r => some r.name
              | none => builtin?.bind (fun b => builtinModuleTypeCanon? b ex.name)
          match canon? with
          | some cn =>
            exposedTypeMap := (ex.name, cn, imp.moduleName, ex.name) :: exposedTypeMap
          | none => throw { file := file, span := ex.span, message := s!"type `{ex.name}` missing from `{imp.moduleName}`" }
        | .openType =>
          if modEx.kind != .openType then
            throw { file := file, span := ex.span, message := s!"type `{ex.name}` is exported opaquely by `{imp.moduleName}`; cannot import `{ex.name}(..)`" }
          if exposedTypeMap.any (fun (s, _, _, _) => s == ex.name) then
            throw { file := file, span := ex.span, message := s!"ambiguous duplicate exposed type `{ex.name}` from multiple imports" }
          match iface.adts.find? (fun a => a.displayName == ex.name) with
          | some a =>
            exposedTypeMap := (ex.name, a.name, imp.moduleName, ex.name) :: exposedTypeMap
            exposedOpenAdts := ({ a with isOpaqueExternal := false }, imp.moduleName, ex.name) :: exposedOpenAdts
            for ci in a.ctors do
              if seenExposedOpenCtors.contains ci.name then
                throw { file := file, span := ex.span, message := s!"ambiguous duplicate exposed constructor `{ci.name}` from multiple imports" }
              seenExposedOpenCtors := ci.name :: seenExposedOpenCtors
          | none =>
            match iface.records.find? (fun r => r.displayName == ex.name) with
            | some r =>
              exposedTypeMap := (ex.name, r.name, imp.moduleName, ex.name) :: exposedTypeMap
              exposedOpenRecs := ({ r with isOpaqueExternal := false }, imp.moduleName, ex.name) :: exposedOpenRecs
            | none => throw { file := file, span := ex.span, message := s!"type `{ex.name}` missing from `{imp.moduleName}`" }

  -- 2b. Load transitive upstream structural ADT/record definitions (always marked opaque) so
  -- ownership, borrow, closure, and Scope checks can inspect opaque wrappers (e.g. BTreeSet -> BTreeMap -> Node)
  -- without altering direct import opacity or surface visibility.
  for impScope in impScopes do
    for adt in impScope.iface.transitiveAdts do
      if !adt.isBuiltin && !importedAdts.any (fun a => a.name == adt.name) then
        importedAdts := importedAdts ++ [{ adt with isOpaqueExternal := true }]
    for rinfo in impScope.iface.transitiveRecords do
      if !importedRecs.any (fun r => r.name == rinfo.name) then
        importedRecs := importedRecs ++ [{ rinfo with isOpaqueExternal := true }]

  -- 3. Register local type names (placeholders first for recursive/mutually recursive types).
  let mut localTypeMap : List (String × String) := []
  let mut tenv : TypeEnv := { adts := preludeTypeEnv.adts ++ importedAdts, records := preludeTypeEnv.records ++ importedRecs }

  for dd in dataDecls do
    if alwaysInScopeTypeNames.contains dd.name then
      throw { file := file, span := dd.span, message := s!"cannot redefine built-in type `{dd.name}`" }
    if hasDupList dd.typeParams then
      throw { file := file, span := dd.span, message := s!"duplicate type parameter in `data {dd.name}`" }
    if hasDupList dd.lifetimeParams then
      throw { file := file, span := dd.span, message := s!"duplicate lifetime parameter in `data {dd.name}`" }
    let canon := qualifyName m.name false dd.name
    localTypeMap := (dd.name, canon) :: localTypeMap
    tenv := { tenv with adts := tenv.adts ++ [{
      name := canon, displayName := dd.name, isLinear := dd.isLinear
      lifetimeParams := dd.lifetimeParams, typeParams := List.range dd.typeParams.length
      ctors := [], hasEq := dd.derivings.contains .eq, hasOrd := dd.derivings.contains .ord
      hasHash := dd.derivings.contains .hash, hasDebug := dd.derivings.contains .debug
      isBuiltin := false, isOpaqueExternal := false
    }] }
  for rd in recordDecls do
    if alwaysInScopeTypeNames.contains rd.name then
      throw { file := file, span := rd.span, message := s!"cannot redefine built-in type `{rd.name}`" }
    if hasDupList rd.typeParams then
      throw { file := file, span := rd.span, message := s!"duplicate type parameter in `record {rd.name}`" }
    if hasDupList rd.lifetimeParams then
      throw { file := file, span := rd.span, message := s!"duplicate lifetime parameter in `record {rd.name}`" }
    let canon := qualifyName m.name false rd.name
    localTypeMap := (rd.name, canon) :: localTypeMap
    tenv := { tenv with records := tenv.records ++ [{
      name := canon, displayName := rd.name, isLinear := rd.isLinear
      lifetimeParams := rd.lifetimeParams, typeParams := List.range rd.typeParams.length
      fields := [], hasEq := rd.derivings.contains .eq, hasOrd := rd.derivings.contains .ord
      hasHash := rd.derivings.contains .hash, hasDebug := rd.derivings.contains .debug
      isOpaqueExternal := false
    }] }

  let splitQual (s : String) : Option (String × String) :=
    match s.splitOn "." with
    | [modAlias, member] => some (modAlias, member)
    | _ => none

  let typeLookupWithOrigin (surf : String) : Option (String × Option (String × Option String)) :=
    match splitQual surf with
    | some (modAlias, tname) =>
      match impScopes.find? (fun imp => imp.aliasName == modAlias) with
      | none => none
      | some imp =>
        if !imp.iface.exports.any (fun ex => ex.kind != .value && ex.name == tname) then none
        else
          match imp.iface.adts.find? (fun a => a.displayName == tname) with
          | some a => some (a.name, some (imp.modName, none))
          | none =>
            match imp.iface.records.find? (fun r => r.displayName == tname) with
            | some r => some (r.name, some (imp.modName, none))
            | none =>
              (imp.builtin?.bind (fun b => builtinModuleTypeCanon? b tname)).map (fun c => (c, some (imp.modName, none)))
    | none =>
      match localTypeMap.find? (fun (s, _) => s == surf) with
      | some (_, c) => some (c, none)
      | none =>
        match exposedTypeMap.find? (fun (s, _, _, _) => s == surf) with
        | some (_, c, mn, exn) => some (c, some (mn, some exn))
        | none => none

  let typeLookup (surf : String) : Option String :=
    (typeLookupWithOrigin surf).map Prod.fst

  -- 4. Resolve local ADT constructors & Record fields.
  -- `Ordering`/`Maybe`/`Result` constructors stay reserved: `try`, `compare`, and `deriving` desugar to them by name.
  let mut seenCtors : List String := ["LT", "EQ", "GT", "Nothing", "Just", "Err", "Ok"]
  let mut localAdts : List AdtInfo := []
  for dd in dataDecls do
    let canon := qualifyName m.name false dd.name
    let tvMap := dd.typeParams.zip (List.range dd.typeParams.length)
    let mut ctors : List CtorInfo := []
    let mut tag : Nat := 0
    for cd in dd.ctors do
      if seenCtors.contains cd.name then
        throw { file := file, span := cd.span, message := s!"duplicate constructor name `{cd.name}`" }
      seenCtors := cd.name :: seenCtors
      let mut ftys : List InferTy := []
      for fte in cd.fields do
        let ft <- liftErr (parseTyExprToInfer tenv typeLookup tvMap (some dd.lifetimeParams) none fte)
        ftys := ftys ++ [ft]
      ctors := ctors ++ [{
        name := cd.name, tag := tag, typeName := canon
        lifetimeParams := dd.lifetimeParams, typeParams := List.range dd.typeParams.length
        fieldTys := ftys
      }]
      tag := tag + 1
    localAdts := localAdts ++ [{
      name := canon, displayName := dd.name, isLinear := dd.isLinear
      lifetimeParams := dd.lifetimeParams, typeParams := List.range dd.typeParams.length
      ctors := ctors, hasEq := dd.derivings.contains .eq, hasOrd := dd.derivings.contains .ord
      hasHash := dd.derivings.contains .hash, hasDebug := dd.derivings.contains .debug
      isBuiltin := false, isOpaqueExternal := false
    }]

  let mut localRecords : List RecordInfo := []
  for rd in recordDecls do
    let canon := qualifyName m.name false rd.name
    let tvMap := rd.typeParams.zip (List.range rd.typeParams.length)
    let mut rfields : List (String × InferTy) := []
    for fd in rd.fields do
      if rfields.any (fun (n, _) => n == fd.name) then
        throw { file := file, span := fd.span, message := s!"duplicate field `{fd.name}` in record `{rd.name}`" }
      let fty <- liftErr (parseTyExprToInfer tenv typeLookup tvMap (some rd.lifetimeParams) none fd.ty)
      rfields := rfields ++ [(fd.name, fty)]
    localRecords := localRecords ++ [{
      name := canon, displayName := rd.name, isLinear := rd.isLinear
      lifetimeParams := rd.lifetimeParams, typeParams := List.range rd.typeParams.length
      fields := rfields, hasEq := rd.derivings.contains .eq, hasOrd := rd.derivings.contains .ord
      hasHash := rd.derivings.contains .hash, hasDebug := rd.derivings.contains .debug
      isOpaqueExternal := false
    }]

  tenv := { adts := preludeTypeEnv.adts ++ importedAdts ++ localAdts, records := preludeTypeEnv.records ++ importedRecs ++ localRecords }

  -- 5. Validate strict positivity (direct, indirect via parameterized ADTs/records, & mutual),
  --    `linear` field containment, & `deriving (Eq, Ord)` on local types.
  let dedupStrs (xs : List String) : List String :=
    xs.foldl (fun acc x => if acc.contains x then acc else x :: acc) []
  let rec collectTyCons (fuel : Nat) (t : InferTy) : Option (List String) :=
    match fuel with
    | 0 => none -- fail-closed on deep type nesting
    | fuel' + 1 =>
      match t with
      | .con n _ args =>
        args.foldlM (fun acc a => do
          let ds <- collectTyCons fuel' a
          some (acc ++ ds)) [n]
      | .array e | .slice _ e | .box e | .arena e | .arenaId e | .slotMap e | .slotId e | .compactSlotMap e | .compactSlotId e | .gcArena e | .gcId e
      | .sender e | .receiver e | .reply e | .awaiter e | .borrow _ e => collectTyCons fuel' e
      | .reqSender q r | .reqReceiver q r | .secondaryMap q r | .compactSecondaryMap q r => do
        let dq <- collectTyCons fuel' q
        let dr <- collectTyCons fuel' r
        some (dq ++ dr)
      | .tuple es =>
        es.foldlM (fun acc e => do
          let ds <- collectTyCons fuel' e
          some (acc ++ ds)) []
      | .fn ps r _ => do
        let dr <- collectTyCons fuel' r
        ps.foldlM (fun acc p => do
          let dp <- collectTyCons fuel' p
          some (acc ++ dp)) dr
      | _ => some []
  let tyDirectDeps (n : String) : Option (List String) :=
    match tenv.findAdt n with
    | some adt => do
      let raw <- adt.ctors.foldlM (fun acc ci =>
        ci.fieldTys.foldlM (fun a f => do
          let ds <- collectTyCons 64 f
          some (a ++ ds)) acc) []
      some (dedupStrs raw)
    | none =>
      match tenv.findRecord n with
      | some r => do
        let raw <- r.fields.foldlM (fun acc (_, f) => do
          let ds <- collectTyCons 64 f
          some (acc ++ ds)) []
        some (dedupStrs raw)
      | none => some []
  let canReach (src target : String) : Bool :=
    let rec dfs (fuel : Nat) (visited : List String) (work : List String) : Bool :=
      match fuel with
      | 0 => true -- conservative fail-closed
      | fuel' + 1 =>
        match work with
        | [] => false
        | cur :: rest =>
          if cur == target then true
          else if visited.contains cur then dfs fuel' visited rest
          else
            match tyDirectDeps cur with
            | none => true -- conservative fail-closed
            | some deps =>
              let vis' := cur :: visited
              let freshDeps := deps.filter (fun d => !vis'.contains d && !rest.contains d)
              dfs fuel' vis' (freshDeps ++ rest)
    dfs 256 [] [src]
  let rec mentionsVar (fuel : Nat) (tv : Nat) (t : InferTy) : Bool :=
    match fuel with
    | 0 => true -- conservative fail-closed
    | fuel' + 1 =>
      match t with
      | .tVar id => id == tv
      | .con _ _ args => args.any (mentionsVar fuel' tv)
      | .array e | .slice _ e | .box e | .arena e | .arenaId e | .slotMap e | .slotId e | .compactSlotMap e | .compactSlotId e | .gcArena e | .gcId e
      | .sender e | .receiver e | .reply e | .awaiter e | .borrow _ e => mentionsVar fuel' tv e
      | .reqSender q r | .reqReceiver q r | .secondaryMap q r | .compactSecondaryMap q r => mentionsVar fuel' tv q || mentionsVar fuel' tv r
      | .tuple es => es.any (mentionsVar fuel' tv)
      | .fn ps r _ => ps.any (mentionsVar fuel' tv) || mentionsVar fuel' tv r
      | _ => false
  -- Coinductive strict-positivity check with sound positive-result memoization (`!dep || visited.isEmpty`):
  -- returns `(ok, dependedOnOuterCycle, memo')`.
  let rec isParamStrictlyPos (fuel : Nat) (visited : List (String × Nat))
      (memo : List (String × Nat)) (tyName : String) (paramIdx : Nat) :
      Bool × Bool × List (String × Nat) :=
    match fuel with
    | 0 => (false, false, memo) -- conservative fail-closed
    | fuel' + 1 =>
      if memo.contains (tyName, paramIdx) then (true, false, memo)
      else if visited.contains (tyName, paramIdx) then (true, true, memo)
      else
        let vis' := (tyName, paramIdx) :: visited
        let rec checkVarInTy (cf : Nat) (tv : Nat) (m : List (String × Nat)) (t : InferTy) :
            Bool × Bool × List (String × Nat) :=
          match cf with
          | 0 => (false, false, m) -- conservative fail-closed
          | cf' + 1 =>
            match t with
            | .fn ps r _ =>
              if ps.any (fun p => mentionsVar 64 tv p) then (false, false, m)
              else checkVarInTy cf' tv m r
            | .array e | .slice _ e | .box e | .arena e | .arenaId e | .slotMap e | .slotId e | .compactSlotMap e | .compactSlotId e | .gcArena e | .gcId e
            | .sender e | .receiver e | .reply e | .awaiter e | .borrow _ e => checkVarInTy cf' tv m e
            | .reqSender q r | .reqReceiver q r | .secondaryMap q r | .compactSecondaryMap q r =>
              let (ok1, d1, m1) := checkVarInTy cf' tv m q
              if !ok1 then (false, d1, m1)
              else
                let (ok2, d2, m2) := checkVarInTy cf' tv m1 r
                (ok2, d1 || d2, m2)
            | .tuple es =>
              es.foldl (fun (ok, dep, mc) e =>
                if !ok then (false, dep, mc)
                else
                  let (ok1, dep1, mc1) := checkVarInTy cf' tv mc e
                  (ok1, dep || dep1, mc1)) (true, false, m)
            | .con cn _ args =>
              ((List.range args.length).zip args).foldl (fun (ok, dep, mc) (idx, arg) =>
                if !ok then (false, dep, mc)
                else
                  let (ok1, dep1, mc1) := checkVarInTy cf' tv mc arg
                  if !ok1 then (false, dep || dep1, mc1)
                  else if !mentionsVar 64 tv arg then (true, dep || dep1, mc1)
                  else
                    let (ok2, dep2, mc2) := isParamStrictlyPos fuel' vis' mc1 cn idx
                    (ok2, dep || dep1 || dep2, mc2)) (true, false, m)
            | _ => (true, false, m)
        let fieldTys? : Option (Nat × List InferTy) :=
          match tenv.findAdt tyName with
          | some adt =>
            match adt.typeParams[paramIdx]? with
            | none => none
            | some tv => some (tv, adt.ctors.foldl (fun acc ci => acc ++ ci.fieldTys) [])
          | none =>
            match tenv.findRecord tyName with
            | some r =>
              match r.typeParams[paramIdx]? with
              | none => none
              | some tv => some (tv, r.fields.map Prod.snd)
            | none => none
        match fieldTys? with
        | none => (false, false, memo)
        | some (tv, ftys) =>
          let (ok, dep, mFin) :=
            ftys.foldl (fun (ok0, dep0, m0) fty =>
              if !ok0 then (false, dep0, m0)
              else
                let (ok1, dep1, m1) := checkVarInTy 64 tv m0 fty
                (ok1, dep0 || dep1, m1)) (true, false, memo)
          if ok then
            if !dep || visited.isEmpty then
              (true, false, if mFin.contains (tyName, paramIdx) then mFin else (tyName, paramIdx) :: mFin)
            else
              (true, true, mFin)
          else
            (false, false, mFin)
  let checkStrictPosFor (root : String) (t0 : InferTy) : Bool :=
    let rec mentionsScc (fuel : Nat) (t : InferTy) : Bool :=
      match fuel with
      | 0 => true -- conservative fail-closed
      | fuel' + 1 =>
        match t with
        | .con n _ args => canReach n root || args.any (mentionsScc fuel')
        | .array e | .slice _ e | .box e | .arena e | .arenaId e | .slotMap e | .slotId e | .compactSlotMap e | .compactSlotId e | .gcArena e | .gcId e
        | .sender e | .receiver e | .reply e | .awaiter e | .borrow _ e => mentionsScc fuel' e
        | .reqSender q r | .reqReceiver q r | .secondaryMap q r | .compactSecondaryMap q r => mentionsScc fuel' q || mentionsScc fuel' r
        | .tuple es => es.any (mentionsScc fuel')
        | .fn ps r _ => ps.any (mentionsScc fuel') || mentionsScc fuel' r
        | _ => false
    let rec checkPos (fuel : Nat) (memo : List (String × Nat)) (t : InferTy) :
        Bool × List (String × Nat) :=
      match fuel with
      | 0 => (false, memo) -- conservative fail-closed
      | fuel' + 1 =>
        match t with
        | .fn ps r _ =>
          if ps.any (fun p => mentionsScc 64 p) then (false, memo)
          else checkPos fuel' memo r
        | .array e | .slice _ e | .box e | .arena e | .arenaId e | .slotMap e | .slotId e | .compactSlotMap e | .compactSlotId e | .gcArena e | .gcId e
        | .sender e | .receiver e | .reply e | .awaiter e | .borrow _ e => checkPos fuel' memo e
        | .reqSender q r | .reqReceiver q r | .secondaryMap q r | .compactSecondaryMap q r =>
          let (ok1, m1) := checkPos fuel' memo q
          if !ok1 then (false, m1) else checkPos fuel' m1 r
        | .tuple es =>
          es.foldl (fun (ok, m) e =>
            if !ok then (false, m) else checkPos fuel' m e) (true, memo)
        | .con cn _ args =>
          ((List.range args.length).zip args).foldl (fun (ok, m) (idx, arg) =>
            if !ok then (false, m)
            else
              let (ok1, m1) := checkPos fuel' m arg
              if !ok1 then (false, m1)
              else if !mentionsScc 64 arg then (true, m1)
              else
                let (ok2, _, m2) := isParamStrictlyPos 64 [] m1 cn idx
                (ok2, m2)) (true, memo)
        | _ => (true, memo)
    (checkPos 64 [] t0).1
  -- Stage 5: Unboxed-by-default data layout forbids direct unboxed value cycles (`data`/`record`
  -- self-references must cross `Box`, `Array`, `Arena`, `SlotMap`, `CompactSlotMap`, `SecondaryMap`,
  -- `GcArena`, or a function arrow `->`).
  let rec inlineReaches (fuel : Nat) (visited : List String) (target : String) (t : InferTy) : Bool :=
    match fuel with
    | 0 => true -- conservative fail-closed on deep type nesting
    | fuel' + 1 =>
      match t with
      | .con cn _ args =>
        if cn == target then true
        else if visited.contains cn then false
        else
          match tenv.findAdt cn with
          | some adt =>
            let mapping := adt.typeParams.zip args
            let vis' := cn :: visited
            adt.ctors.any fun ci =>
              ci.fieldTys.any fun fty =>
                inlineReaches fuel' vis' target (substVars mapping fty)
          | none =>
            match tenv.findRecord cn with
            | some r =>
              let mapping := r.typeParams.zip args
              let vis' := cn :: visited
              r.fields.any fun (_, fty) =>
                inlineReaches fuel' vis' target (substVars mapping fty)
            | none => false
      | .tuple es => es.any (inlineReaches fuel' visited target)
      | .borrow _ inner => inlineReaches fuel' visited target inner
      | .box _ | .array _ | .slice _ _ | .strSlice _ | .arena _ | .arenaId _
      | .slotMap _ | .slotId _ | .compactSlotMap _ | .compactSlotId _
      | .secondaryMap _ _ | .compactSecondaryMap _ _ | .gcArena _ | .gcId _
      | .fn _ _ _ | .sender _ | .receiver _ | .reply _ | .awaiter _
      | .reqSender _ _ | .reqReceiver _ _
      | .int | .int32 | .uint32 | .uint64 | .byte | .float | .float32
      | .vec2 | .vec3 | .vec4 | .bool | .char | .string | .unit
      | .console | .file | .scope | .tVar _ => false
  for dd in dataDecls do
    let canon := qualifyName m.name false dd.name
    if let some adt := tenv.findAdt canon then
      for ci in adt.ctors do
        for fty in ci.fieldTys do
          if !checkStrictPosFor canon fty then
            throw { file := file, span := dd.span, message := s!"`data {adt.displayName}` constructor `{ci.name}` violates strict positivity (recursive type cannot appear in function parameter position)" }
          if inlineReaches 64 [] canon fty then
            throw { file := file, span := dd.span, message := s!"recursive type `{adt.displayName}` has infinite unboxed size; wrap recursive self-references in `Box` (or store nodes in an `Arena`/`SlotMap`/`GcArena`)" }
          if !m.layer.allowsLinearIoAndPartial && hasIoCapType tenv [] fty then
            throw { file := file, span := dd.span, message := s!"linear IO types (`Console`/`File`) are only permitted in `shell` modules (found in `data {adt.displayName}`)" }
      if adt.isLinear && (adt.hasEq || adt.hasOrd || adt.hasHash) then
        throw { file := file, span := dd.span, message := s!"linear type `{adt.displayName}` cannot derive `Eq`, `Ord`, or `Hash`" }
      if !adt.isLinear then
        for ci in adt.ctors do
          for fty in ci.fieldTys do
            if classifyOwnership tenv [] [] fty == .linear then
              throw { file := file, span := dd.span, message := s!"`data {adt.displayName}` contains a linear field and must be declared `linear data`" }
      if adt.hasEq then
        for ci in adt.ctors do
          for fty in ci.fieldTys do
            let _ <- liftErr (checkTypeSatisfiesEq tenv dd.span [] true fty)
      if adt.hasOrd then
        for ci in adt.ctors do
          for fty in ci.fieldTys do
            let _ <- liftErr (checkTypeSatisfiesOrd tenv dd.span [] true fty)
      if adt.hasHash then
        for ci in adt.ctors do
          for fty in ci.fieldTys do
            let _ <- liftErr (checkTypeSatisfiesHash tenv dd.span [] true fty)

  for rd in recordDecls do
    let canon := qualifyName m.name false rd.name
    if let some rinfo := tenv.findRecord canon then
      for (fn, fty) in rinfo.fields do
        if !checkStrictPosFor canon fty then
          throw { file := file, span := rd.span, message := s!"`record {rinfo.displayName}` field `{fn}` violates strict positivity (recursive type cannot appear in function parameter position)" }
        if inlineReaches 64 [] canon fty then
          throw { file := file, span := rd.span, message := s!"recursive record `{rinfo.displayName}` has infinite unboxed size; wrap recursive self-references in `Box` (or store nodes in an `Arena`/`SlotMap`/`GcArena`)" }
        if !m.layer.allowsLinearIoAndPartial && hasIoCapType tenv [] fty then
          throw { file := file, span := rd.span, message := s!"linear IO types (`Console`/`File`) are only permitted in `shell` modules (found in `record {rinfo.displayName}` field `{fn}`)" }
      if rinfo.isLinear && (rinfo.hasEq || rinfo.hasOrd || rinfo.hasHash) then
        throw { file := file, span := rd.span, message := s!"linear record `{rinfo.displayName}` cannot derive `Eq`, `Ord`, or `Hash`" }
      if !rinfo.isLinear then
        for (_, fty) in rinfo.fields do
          if classifyOwnership tenv [] [] fty == .linear then
            throw { file := file, span := rd.span, message := s!"`record {rinfo.displayName}` contains a linear field and must be declared `linear record`" }
      if rinfo.hasEq then
        for (_, fty) in rinfo.fields do
          let _ <- liftErr (checkTypeSatisfiesEq tenv rd.span [] true fty)
      if rinfo.hasOrd then
        for (_, fty) in rinfo.fields do
          let _ <- liftErr (checkTypeSatisfiesOrd tenv rd.span [] true fty)
      if rinfo.hasHash then
        for (_, fty) in rinfo.fields do
          let _ <- liftErr (checkTypeSatisfiesHash tenv rd.span [] true fty)

  -- 6. Validate orphan signatures & module exports.
  for s in sigs do
    if !fns.any (fun f => f.name == s.name) then
      throw { file := file, span := s.span, message := s!"type signature for `{s.name}` has no matching definition" }

  let mut exportNames : List String := []
  for ex in m.exports do
    if exportNames.contains ex.name then
      throw { file := file, span := ex.span, message := s!"duplicate export `{ex.name}`" }
    match ex.kind with
    | .value =>
      if !fns.any (fun f => f.name == ex.name) && !foreigns.any (fun fd => fd.name == ex.name) then
        throw { file := file, span := ex.span, message := s!"exported value `{ex.name}` is not defined in module `{m.name}`" }
    | .opaqueType | .openType =>
      if !dataDecls.any (fun d => d.name == ex.name) && !recordDecls.any (fun r => r.name == ex.name) then
        throw { file := file, span := ex.span, message := s!"exported type `{ex.name}` is not defined in module `{m.name}`" }
    exportNames := exportNames ++ [ex.name]

  -- 7. Build top-level scheme environment (local foreigns & functions precede exposed imports!).
  let mut st : TCState :=
    { nextVar := 0, nextBindId := 0, rigidVars := [], linearRigidVars := []
    , subst := [], usedBinds := [], usedImports := [], holes := [], eqChecks := [], affineChecks := [] }
  let mut localTopEnv : List (String × String × Scheme) := []
  let mut checkedForeigns : List TForeignFn := []

  for fd in foreigns do
    let fullTy <- liftErr (parseTyExprToInfer tenv typeLookup [] none none fd.ty)
    let (pTys, rTy) := match fullTy with | .fn ps r _ => (ps, r) | other => ([], other)
    let canon := qualifyName m.name false fd.name
    let sc : Scheme :=
      { quantVars := [], linearVars := [], eqVars := [], ty := fullTy
      , isForeign := true, cSymbol := fd.cSymbol }
    localTopEnv := localTopEnv ++ [(fd.name, canon, sc)]
    checkedForeigns := checkedForeigns ++ [{ name := canon, cSymbol := fd.cSymbol, paramTys := pTys, retTy := rTy, span := fd.span }]

  -- `(decl, canon, qVars, linVars, declEqVars, declOrdVars, declHashVars, tvMap, paramTys, retTy)`
  let mut signedPlan : List (FnDecl × String × List Nat × List Nat × List Nat × List Nat × List Nat × List (String × Nat) × List InferTy × InferTy) := []
  let mut unannotPlan : List (FnDecl × String × List InferTy × InferTy) := []
  for f in fns do
    let sig? := sigs.find? (fun s => s.name == f.name)
    let canon := qualifyName m.name isEntryModule f.name
    match sig? with
    | some sig =>
      let tvInfos := collectTyExprVars sig.ty
      let mut tvMap : List (String × Nat) := []
      let mut qVars : List Nat := []
      let mut linVars : List Nat := []
      for (tvn, isLin) in tvInfos do
        let vid := st.nextVar
        st := { st with nextVar := vid + 1 }
        tvMap := tvMap ++ [(tvn, vid)]
        qVars := qVars ++ [vid]
        if isLin then linVars := linVars ++ [vid]
      -- Validate explicit `Eq`, `Ord`, `Hash` constraints on written signature (SPEC.md Section 3).
      let mut declEqVars : List Nat := []
      for eqTv in sig.eqConstraints do
        match tvMap.find? (fun (n, _) => n == eqTv) with
        | none =>
          throw { file := file, span := sig.span, message := s!"unused `Eq` constraint on `{eqTv}` (type variable does not appear in signature of `{f.name}`)" }
        | some (_, vid) =>
          if linVars.contains vid then
            throw { file := file, span := sig.span, message := s!"type variable `{eqTv}` cannot combine `Eq` and `linear` in `{f.name}` (linear types do not satisfy `Eq`)" }
          if !declEqVars.contains vid then
            declEqVars := declEqVars ++ [vid]
      let mut declOrdVars : List Nat := []
      for ordTv in sig.ordConstraints do
        match tvMap.find? (fun (n, _) => n == ordTv) with
        | none =>
          throw { file := file, span := sig.span, message := s!"unused `Ord` constraint on `{ordTv}` (type variable does not appear in signature of `{f.name}`)" }
        | some (_, vid) =>
          if linVars.contains vid then
            throw { file := file, span := sig.span, message := s!"type variable `{ordTv}` cannot combine `Ord` and `linear` in `{f.name}` (linear types do not satisfy `Ord`)" }
          if !declOrdVars.contains vid then
            declOrdVars := declOrdVars ++ [vid]
      let mut declHashVars : List Nat := []
      for hashTv in sig.hashConstraints do
        match tvMap.find? (fun (n, _) => n == hashTv) with
        | none =>
          throw { file := file, span := sig.span, message := s!"unused `Hash` constraint on `{hashTv}` (type variable does not appear in signature of `{f.name}`)" }
        | some (_, vid) =>
          if linVars.contains vid then
            throw { file := file, span := sig.span, message := s!"type variable `{hashTv}` cannot combine `Hash` and `linear` in `{f.name}` (linear types do not satisfy `Hash`)" }
          if !declHashVars.contains vid then
            declHashVars := declHashVars ++ [vid]
      let fullTy <- liftErr (parseTyExprToInfer tenv typeLookup tvMap none none sig.ty true)
      let (sigParams, sigRet) :=
        match fullTy with
        | .fn ps r _ => (ps, r)
        | other => ([], other)
      if sigParams.length != f.params.length then
        throw { file := file, span := f.span, message := s!"function `{f.name}` has {f.params.length} parameter(s), but its signature has {sigParams.length}" }
      -- Forbid linear IO capability types (`Console`, `File`) in non-`shell` module signatures
      if !m.layer.allowsLinearIoAndPartial && hasIoCapType tenv [] fullTy then
        throw { file := file, span := sig.span, message := s!"linear IO types (`Console`/`File`) are only permitted in `shell` modules (found in `{m.layer.name}` module `{m.name}`)" }
      let schemeTy := if sigParams.isEmpty then sigRet else InferTy.fn sigParams sigRet
      signedPlan := signedPlan ++ [(f, canon, qVars, linVars, declEqVars, declOrdVars, declHashVars, tvMap, sigParams, sigRet)]
      localTopEnv := localTopEnv ++ [(f.name, canon, { quantVars := qVars, linearVars := linVars, eqVars := declEqVars, ordVars := declOrdVars, hashVars := declHashVars, ty := schemeTy })]
    | none =>
      let (pTys, st1) := freshTyVars f.params.length st
      let (rTy, st2) := freshTyVar st1
      st := st2
      let schemeTy := if pTys.isEmpty then rTy else InferTy.fn pTys rTy
      unannotPlan := unannotPlan ++ [(f, canon, pTys, rTy)]
      localTopEnv := localTopEnv ++ [(f.name, canon, { quantVars := [], linearVars := [], eqVars := [], ty := schemeTy })]

  let mut topEnv : List (String × String × Scheme) := localTopEnv ++ exposedValSchemes

  -- Constructor & record lookup respecting local + prelude + explicitly exposed open imported types + qualified `Mod.Item`
  let ctorLookup (cname : String) : Option (AdtInfo × CtorInfo × Option (String × Option String)) :=
    match splitQual cname with
    | some (modAlias, member) =>
      match impScopes.find? (fun imp => imp.aliasName == modAlias) with
      | none =>
        -- `IoError.Eof` names a prelude constructor explicitly, even where a local `Eof` shadows it.
        alwaysInScopeAdts.findSome? fun a =>
          if a.displayName != modAlias then none
          else (a.ctors.find? (fun c => c.name == member)).map (fun ci => (a, ci, none))
      | some imp =>
        imp.iface.adts.findSome? fun a =>
          if !imp.iface.exports.any (fun ex => ex.kind != .value && ex.name == a.displayName) then none
          else
            match a.ctors.find? (fun c => c.name == member) with
            | some ci =>
              let isOpen := imp.iface.exports.any (fun ex => ex.kind == .openType && ex.name == a.displayName)
              some ({ a with isOpaqueExternal := !isOpen }, ci, some (imp.modName, none))
            | none => none
    | none =>
      -- Nearest scope wins: local declarations, then `exposing (T(..))`, then the prelude.
      let findIn (adts : List AdtInfo) : Option (AdtInfo × CtorInfo × Option (String × Option String)) :=
        adts.findSome? fun a => (a.ctors.find? (fun c => c.name == cname)).map (fun ci => (a, ci, none))
      match findIn localAdts with
      | some hit => some hit
      | none =>
        let exposed? := exposedOpenAdts.findSome? fun (a, mn, exn) =>
          (a.ctors.find? (fun c => c.name == cname)).map (fun ci => (a, ci, some (mn, some exn)))
        match exposed? with
        | some hit => some hit
        | none => findIn alwaysInScopeAdts

  let recLookup (rname : String) : Option (RecordInfo × Option (String × Option String)) :=
    match splitQual rname with
    | some (modAlias, member) =>
      match impScopes.find? (fun imp => imp.aliasName == modAlias) with
      | none => none
      | some imp =>
        if !imp.iface.exports.any (fun ex => ex.kind != .value && ex.name == member) then none
        else
          match imp.iface.records.find? (fun r => r.displayName == member) with
          | none => none
          | some r =>
            let isOpen := imp.iface.exports.any (fun ex => ex.kind == .openType && ex.name == r.displayName)
            some ({ r with isOpaqueExternal := !isOpen }, some (imp.modName, none))
    | none =>
      match (preludeTypeEnv.records ++ localRecords).find? (fun r => r.displayName == rname) with
      | some r => some (r, none)
      | none =>
        match exposedOpenRecs.find? (fun (r, _, _) => r.displayName == rname) with
        | some (r, mn, exn) => some (r, some (mn, some exn))
        | none => none

  -- 8a. Typecheck & generalize unannotated top-level functions in callees-first SCC dependency order.
  let unannotNames : List String := unannotPlan.map (fun (f, _, _, _) => f.name)
  let unannotEdges : List (String × List String) :=
    unannotPlan.map fun (f, _, _, _) =>
      let pBound := f.params.foldl (fun acc p => acc ++ collectAstPatNames 64 p) []
      let bodyRefs := collectAstFreeVars 2048 pBound f.body
      let decRefs :=
        match f.decreases with
        | some d => collectAstFreeVars 2048 pBound d
        | none => []
      let deps := dedupStrings ((bodyRefs ++ decRefs).filter (unannotNames.contains ·))
      (f.name, deps)
  let unannotSccs : List (List String) := computeUnannotSccs unannotNames unannotEdges

  let mut checkedFnsUnordered : List TFn := []
  for sccNames in unannotSccs do
    let sccItems := sccNames.filterMap fun nm =>
      unannotPlan.find? (fun (f, _, _, _) => f.name == nm)
    let eqStart := st.eqChecks.length
    let ordStart := st.ordChecks.length
    let hashStart := st.hashChecks.length
    let affStart := st.affineChecks.length
    let mut rawSccFns : List (FnDecl × String × List (TPat × InferTy) × InferTy × Option TExpr × TExpr) := []
    for (f, canon, paramTys, retTy) in sccItems do
      st := { st with rigidVars := [], linearRigidVars := [] }
      let mut paramLocals : List LocalBinding := []
      let mut typedParams : List (TPat × InferTy) := []
      for (pat, pty) in f.params.zip paramTys do
        let ((tp, pBinds), st1) <- liftErr (checkPat 64 tenv ctorLookup recLookup true none pat pty st)
        st := st1
        paramLocals := pBinds ++ paramLocals
        typedParams := typedParams ++ [(tp, pty)]
      liftErr (checkDuplicatePatVars paramLocals)

      let ctx : ResolveCtx :=
        { curLayer := m.layer, curFnName := canon, tenv := tenv, tops := topEnv, imports := impScopes
        , ctorLookup := ctorLookup, recLookup := recLookup, typeLookupWithOrigin := typeLookupWithOrigin
        , exposedValOrigin := exposedValOrigin }
      let tdecreases <-
        match f.decreases with
        | none => pure none
        | some decExpr =>
          let ((tdec, decTy), stDec) <- liftErr (inferExpr 2048 ctx paramLocals decExpr st)
          let sDec <- liftErr (unify stDec.rigidVars decExpr.span .int decTy stDec.subst)
          st := { stDec with subst := sDec }
          pure (some tdec)
      let bodyW <- liftErr (wrapExprTry f.body)
      let ((tbody, bodyTy), st1) <- liftErr (inferExpr 2048 ctx paramLocals bodyW st)
      st := st1
      let s' <- liftErr (unify st.rigidVars f.body.span retTy bodyTy st.subst)
      st := { st with subst := s', rigidVars := [], linearRigidVars := [] }
      liftErr (checkUnused paramLocals st)
      rawSccFns := rawSccFns ++ [(f, canon, typedParams, retTy, tdecreases, tbody)]

    -- Compute SCC `Eq` / `Ord` / `Hash` requirements & `Affine` constraints collected during this SCC.
    let sccEqs := st.eqChecks.take (st.eqChecks.length - eqStart)
    let sccOrds := st.ordChecks.take (st.ordChecks.length - ordStart)
    let sccHashes := st.hashChecks.take (st.hashChecks.length - hashStart)
    let sccAffs := st.affineChecks.take (st.affineChecks.length - affStart)
    let mut sccReqEqVars : List Nat := []
    for eqc in sccEqs do
      let vs <- liftErr (checkTypeSatisfiesEq tenv eqc.span st.subst true eqc.ty)
      for v in vs do
        if !sccReqEqVars.contains v then
          sccReqEqVars := sccReqEqVars ++ [v]
    let mut sccReqOrdVars : List Nat := []
    for ordc in sccOrds do
      let vs <- liftErr (checkTypeSatisfiesOrd tenv ordc.span st.subst true ordc.ty)
      for v in vs do
        if !sccReqOrdVars.contains v then
          sccReqOrdVars := sccReqOrdVars ++ [v]
    let mut sccReqHashVars : List Nat := []
    for hashc in sccHashes do
      let vs <- liftErr (checkTypeSatisfiesHash tenv hashc.span st.subst true hashc.ty)
      for v in vs do
        if !sccReqHashVars.contains v then
          sccReqHashVars := sccReqHashVars ++ [v]
    let mut sccForcedAffineVars : List Nat := sccReqEqVars
    for v in sccReqOrdVars ++ sccReqHashVars do
      if !sccForcedAffineVars.contains v then
        sccForcedAffineVars := sccForcedAffineVars ++ [v]
    for affc in sccAffs do
      let vs := collectFreeTyVars 64 st.subst affc.ty []
      for v in vs do
        if !sccForcedAffineVars.contains v then
          sccForcedAffineVars := sccForcedAffineVars ++ [v]

    -- Normalize borrow lifetimes, enforce explicit-sig rules for higher-ranked & 2+-borrow returns,
    -- and generalize `quantVars` / `eqVars` for each function in the SCC.
    let mut prelimSccFns : List TFn := []
    let mut sccTopRefMap : List (String × List InferTy × InferTy) := []
    for (f, canon, typedParams, retTy, tdecreases, tbody) in rawSccFns do
      let resParamTys := typedParams.map (fun (_, pty) => applySubst st.subst pty)
      let resRetTy := applySubst st.subst retTy
      if resParamTys.any (hasHigherRankedBorrowTy 64 st.subst) || hasHigherRankedBorrowTy 64 st.subst resRetTy then
        throw { file := file, span := f.span, message := s!"explicit type signature required on `{f.name}` (higher-ranked borrow lifetime in function type)" }
      let inBorrows := resParamTys.foldl (fun acc pt => acc ++ collectInferOuterBorrows pt) []
      let retBorrows := collectInferOuterBorrows resRetTy
      if !retBorrows.isEmpty && inBorrows.length >= 2 then
        throw { file := file, span := f.span, message := s!"explicit type signature with named lifetimes (`&'a`) required on `{f.name}` (function has 2+ input borrows and returns a borrow)" }
      let (normParams, normRetTy) : List (TPat × InferTy) × InferTy :=
        if !retBorrows.isEmpty && inBorrows.length == 1 then
          let normFn := setOuterBorrowLtsConst 64 "_elid0"
          let nps := typedParams.map fun (tp, pty) =>
            let npty := normFn (applySubst st.subst pty)
            (syncTPatWithTy 64 st.subst tp npty, npty)
          (nps, normFn resRetTy)
        else if !retBorrows.isEmpty then
          let nps := typedParams.map fun (tp, pty) =>
            let npty := applySubst st.subst pty
            (syncTPatWithTy 64 st.subst tp npty, npty)
          (nps, setOuterBorrowLtsConst 64 "_elid_ret" resRetTy)
        else
          let (nps, _) := typedParams.foldl (fun (acc, idx) (tp, pty) =>
            let rpty := applySubst st.subst pty
            let (npty, idx') := setOuterBorrowLtsFresh 64 idx rpty
            (acc ++ [(syncTPatWithTy 64 st.subst tp npty, npty)], idx')) ([], 0)
          (nps, resRetTy)
      let qvFromParams := normParams.foldl (fun acc (_, pt) => collectFreeTyVars 64 st.subst pt acc) []
      let qVars := collectFreeTyVars 64 st.subst normRetTy qvFromParams
      let eqVars := qVars.filter (sccReqEqVars.contains ·)
      let ordVars := qVars.filter (sccReqOrdVars.contains ·)
      let hashVars := qVars.filter (sccReqHashVars.contains ·)
      let normParamTys := normParams.map Prod.snd
      let schemeTy := if normParamTys.isEmpty then normRetTy else InferTy.fn normParamTys normRetTy
      sccTopRefMap := sccTopRefMap ++ [(canon, qVars.map InferTy.tVar, schemeTy)]
      prelimSccFns := prelimSccFns ++ [{
        name := canon, displayName := f.name, isPartial := f.isPartial
        quantVars := qVars, linearVars := [], eqVars := eqVars, ordVars := ordVars, hashVars := hashVars
        params := normParams, retTy := normRetTy, decreases := tdecreases, body := tbody, span := f.span
      }]

    -- Rewrite intra-SCC recursive `.topRef` calls with generalized `instArgs` and normalized scheme types.
    let rewrittenSccFns : List TFn :=
      prelimSccFns.map fun tf =>
        { tf with
          decreases := tf.decreases.map (rewriteSccTopRefs 2048 sccTopRefMap)
          body := rewriteSccTopRefs 2048 sccTopRefMap tf.body }

    -- Infer principal `linearVars` (`Affine <: Linear`) for each generalized var in the SCC.
    let sccAllQVars : List Nat :=
      rewrittenSccFns.foldl (fun acc tf =>
        tf.quantVars.foldl (fun a v => if a.contains v then a else a ++ [v]) acc) []
    let mut sccValidLinVars : List Nat := []
    for v in sccAllQVars do
      if !sccForcedAffineVars.contains v then
        let allOk := rewrittenSccFns.all fun tf =>
          if tf.quantVars.contains v then canVarsBeLinearInFn tenv st.subst tf [v]
          else true
        if allOk then
          sccValidLinVars := sccValidLinVars ++ [v]

    for tf in rewrittenSccFns do
      let candLin := tf.quantVars.filter (sccValidLinVars.contains ·)
      let finalLin :=
        if candLin.isEmpty || canVarsBeLinearInFn tenv st.subst tf candLin then candLin
        else []
      let finalTf : TFn := { tf with linearVars := finalLin }
      let paramTysF := finalTf.params.map Prod.snd
      let schemeTy := if paramTysF.isEmpty then finalTf.retTy else InferTy.fn paramTysF finalTf.retTy
      let finalScheme : Scheme :=
        { quantVars := finalTf.quantVars, linearVars := finalTf.linearVars
        , eqVars := finalTf.eqVars, ordVars := finalTf.ordVars, hashVars := finalTf.hashVars, ty := schemeTy }
      topEnv := topEnv.map fun (surf, cn, sc) =>
        if cn == finalTf.name then (surf, cn, finalScheme) else (surf, cn, sc)
      checkedFnsUnordered := checkedFnsUnordered ++ [finalTf]

  -- 8b. Typecheck functions with explicit written signatures (strict contract: zero hidden constraints!).
  for (f, canon, qVars, linVars, declEqVars, declOrdVars, declHashVars, tvMap, paramTys, retTy) in signedPlan do
    st := { st with rigidVars := qVars, linearRigidVars := linVars }
    let eqStart := st.eqChecks.length
    let ordStart := st.ordChecks.length
    let hashStart := st.hashChecks.length
    let mut paramLocals : List LocalBinding := []
    let mut typedParams : List (TPat × InferTy) := []
    for (pat, pty) in f.params.zip paramTys do
      let ((tp, pBinds), st1) <- liftErr (checkPat 64 tenv ctorLookup recLookup true none pat pty st)
      st := st1
      paramLocals := pBinds ++ paramLocals
      typedParams := typedParams ++ [(tp, pty)]
    liftErr (checkDuplicatePatVars paramLocals)

    let ctx : ResolveCtx :=
      { curLayer := m.layer, curFnName := canon, tenv := tenv, tops := topEnv, imports := impScopes
      , ctorLookup := ctorLookup, recLookup := recLookup, typeLookupWithOrigin := typeLookupWithOrigin
      , exposedValOrigin := exposedValOrigin }
    let tdecreases <-
      match f.decreases with
      | none => pure none
      | some decExpr =>
        let ((tdec, decTy), stDec) <- liftErr (inferExpr 2048 ctx paramLocals decExpr st)
        let sDec <- liftErr (unify stDec.rigidVars decExpr.span .int decTy stDec.subst)
        st := { stDec with subst := sDec }
        pure (some tdec)
    let bodyW <- liftErr (wrapExprTry f.body)
    let ((tbody, bodyTy), st1) <- liftErr (inferExpr 2048 ctx paramLocals bodyW st)
    st := st1
    let s' <- liftErr (unify st.rigidVars f.body.span retTy bodyTy st.subst)
    st := { st with subst := s', rigidVars := [], linearRigidVars := [] }
    liftErr (checkUnused paramLocals st)

    -- Strict written-signature `Eq` / `Ord` / `Hash` checks: reject any undeclared rigid constraint!
    let fnEqs := st.eqChecks.take (st.eqChecks.length - eqStart)
    for eqc in fnEqs do
      let vs <- liftErr (checkTypeSatisfiesEq tenv eqc.span st.subst true eqc.ty)
      for v in vs do
        if qVars.contains v && !declEqVars.contains v then
          let tvName :=
            match tvMap.find? (fun (_, id) => id == v) with
            | some (n, _) => n
            | none => s!"?t{v}"
          throw { file := file, span := eqc.span
                , message := s!"type variable `{tvName}` requires `Eq` in `{f.name}` (add `Eq {tvName} =>` to its signature)" }
    let fnOrds := st.ordChecks.take (st.ordChecks.length - ordStart)
    for ordc in fnOrds do
      let vs <- liftErr (checkTypeSatisfiesOrd tenv ordc.span st.subst true ordc.ty)
      for v in vs do
        if qVars.contains v && !declOrdVars.contains v then
          let tvName :=
            match tvMap.find? (fun (_, id) => id == v) with
            | some (n, _) => n
            | none => s!"?t{v}"
          throw { file := file, span := ordc.span
                , message := s!"type variable `{tvName}` requires `Ord` in `{f.name}` (add `Ord {tvName} =>` to its signature)" }
    let fnHashes := st.hashChecks.take (st.hashChecks.length - hashStart)
    for hashc in fnHashes do
      let vs <- liftErr (checkTypeSatisfiesHash tenv hashc.span st.subst true hashc.ty)
      for v in vs do
        if qVars.contains v && !declHashVars.contains v then
          let tvName :=
            match tvMap.find? (fun (_, id) => id == v) with
            | some (n, _) => n
            | none => s!"?t{v}"
          throw { file := file, span := hashc.span
                , message := s!"type variable `{tvName}` requires `Hash` in `{f.name}` (add `Hash {tvName} =>` to its signature)" }

    checkedFnsUnordered := checkedFnsUnordered ++ [{
      name := canon, displayName := f.name, isPartial := f.isPartial
      quantVars := qVars, linearVars := linVars, eqVars := declEqVars, ordVars := declOrdVars, hashVars := declHashVars
      params := typedParams, retTy := retTy, decreases := tdecreases, body := tbody, span := f.span
    }]

  -- Generalize lifted helpers with their parents, including calls between nested loops.
  -- They are not in topEnv: neither the source nor a module interface can call them.
  for b in st.loopCopies do
    if classifyOwnership tenv [] st.subst b.ty != .copy then
      throw { file, span := b.span, message := s!"capture `{b.name}` must be Copy, borrowed or an explicit loop binding" }
  let mut lifted : List TFn := []
  for (owner, h) in st.loops.reverse do
    let some parent := checkedFnsUnordered.find? (·.name == owner) |
      throw { file, span := h.span, message := "missing enclosing function for loop" }
    -- A raw result metavariable would be instantiated as an independent generic region
    -- at each call. Publish the solved signature (including lifetime names on captures
    -- and returned borrows) so Ownership.instCallRTy links loans across the call.
    let params := h.params.map fun (pat, ty) =>
      let solved := applySubst st.subst ty
      (syncTPatWithTy 64 st.subst pat solved, solved)
    -- A call in the body can return a view whose type still names the callee's
    -- lifetime (e.g. String.asSlice). As for inferred functions, use the unique
    -- input lifetime when unambiguous. Otherwise keep the distinct provenance.
    let result := applySubst st.subst h.retTy
    let retTy := match params.flatMap (fun p => collectInferOuterBorrows p.2) with
      | [lt] => setOuterBorrowLtsConst 64 lt result
      | _ => result
    lifted := lifted ++ [{ h with
      params, retTy
      displayName := parent.displayName ++ "." ++ h.displayName
      isPartial := parent.isPartial && h.decreases.isNone, quantVars := parent.quantVars
      linearVars := parent.linearVars, eqVars := parent.eqVars
      hashVars := parent.hashVars, ordVars := parent.ordVars }]
  -- Preserve original source declaration order for deterministic IR / HOL / diagnostic output.
  let namedFns := fns.filterMap fun f => checkedFnsUnordered.find? (fun tf => tf.displayName == f.name)
  let checkedFns : List TFn := if lifted.isEmpty then namedFns else
    let refs := (lifted ++ namedFns.filter (fun f => !f.quantVars.isEmpty)).map fun f =>
      let ty := if f.params.isEmpty then f.retTy else InferTy.fn (f.params.map Prod.snd) f.retTy
      (f.name, f.quantVars.map InferTy.tVar, ty)
    (lifted ++ namedFns).map fun f =>
      if !st.loops.any (fun (owner, h) => owner == f.name || h.name == f.name) then f else
      { f with
        body := rewriteSccTopRefs 2048 refs f.body
        decreases := f.decreases.map (rewriteSccTopRefs 2048 refs) }

  -- 8c. Enforce Layer 3 IO confinement on ALL local functions (including unannotated helpers!).
  if !m.layer.allowsLinearIoAndPartial then
    for fn in checkedFns do
      if fn.params.any (fun (_, pty) => hasIoCapType tenv st.subst pty) || hasIoCapType tenv st.subst fn.retTy then
        throw { file := file, span := fn.span, message := s!"linear IO types (`Console`/`File`) are only permitted in `shell` modules (inferred in `{fn.displayName}`)" }

  -- 8d. Validate entry-point `main` signature at compile time (must be a 0-arg printable
  -- scalar/String/Unit value or `Console -> Console`, guaranteeing `eval` / native parity).
  if isEntryModule then
    if let some mf := checkedFns.find? (fun f => f.displayName == "main") then
      if !mf.quantVars.isEmpty then
        throw { file := file, span := mf.span, message := "`main` cannot be polymorphic" }
      let resolvedParams := mf.params.map (fun (_, pty) => applySubst st.subst pty)
      let resolvedRet := applySubst st.subst mf.retTy
      match resolvedParams, resolvedRet with
      | [.console], .console | [.console], .tuple [.console, .int] => pure ()
      | [], .int | [], .int32 | [], .uint32 | [], .uint64 | [], .byte
      | [], .float | [], .float32 | [], .bool | [], .char | [], .string | [], .unit =>
        pure ()
      | [], ret =>
        if classifyOwnership tenv [] st.subst ret == .linear then
          throw { file := file, span := mf.span, message := s!"`main` cannot return a linear type `{ret.render}` (discharge linear resources explicitly or use `main : Console -> Console` in a `shell` module)" }
        else
          throw { file := file, span := mf.span, message := s!"`main` return type `{ret.render}` is not a printable entry-point type (expected `Int`, `Byte`, `Float`, `Bool`, `Char`, `String`, `Unit`, or `Console -> Console`)" }
      | _, _ =>
        throw { file := file, span := mf.span, message := "invalid `main` entry-point signature (expected a 0-argument printable value or `Console -> Console`)" }

  -- 9. Report any compile-time typed holes.
  match st.holes.reverse with
  | h :: _ => throw (withFile (formatHoleError h st.subst))
  | [] => pure ()

  -- 10. Validate unused imports and per-item unused `exposing (...)` items
  --     (recording type references strictly through `typeLookupWithOrigin` so shadowed local types never suppress errors).
  let rec recordTyExprUses (te : TyExpr) (curSt : TCState) : TCState :=
    match te with
    | .con n _ args _ =>
      let st1 :=
        match typeLookupWithOrigin n with
        | some (_, orig?) => recordOriginUse orig? curSt
        | none => curSt
      args.foldl (fun acc a => recordTyExprUses a acc) st1
    | .borrow _ inner _ | .paren inner _ => recordTyExprUses inner curSt
    | .tuple es _ => es.foldl (fun acc e => recordTyExprUses e acc) curSt
    | .arrow a b _ => recordTyExprUses b (recordTyExprUses a curSt)
    | .forallLt _ body _ => recordTyExprUses body curSt
    | .unit _ | .var _ _ _ => curSt
  for d in m.decls do
    match d with
    | .sig s => st := recordTyExprUses s.ty st
    | .dataDecl dd =>
      for c in dd.ctors do
        for fty in c.fields do st := recordTyExprUses fty st
    | .recordDecl rd =>
      for f in rd.fields do st := recordTyExprUses f.ty st
    | .foreignDecl fd => st := recordTyExprUses fd.ty st
    | _ => pure ()
  for imp in m.imports do
    if !st.usedImports.contains imp.moduleName then
      throw { file := file, span := imp.span, message := s!"unused import `{imp.moduleName}`" }
    for ex in imp.exposingItems do
      if !st.usedExposed.contains (imp.moduleName, ex.name) then
        throw { file := file, span := ex.span, message := s!"unused exposed import `{ex.name}` from `{imp.moduleName}`" }

  -- 11. Validate all `Eq` / `Ord` / `Hash` constraints & `Affine` kind constraints!
  let allQuantVars := checkedFns.foldl (fun acc f => acc ++ f.quantVars) []
  let allLinVars := checkedFns.foldl (fun acc f => acc ++ f.linearVars) []
  for eqc in st.eqChecks do
    let reqVars <- liftErr (checkTypeSatisfiesEq tenv eqc.span st.subst true eqc.ty)
    for rv in reqVars do
      if !allQuantVars.contains rv then
        throw { file := file, span := eqc.span, message := s!"ambiguous operand type `?t{rv}` for `==` / `!=`" }
  for ordc in st.ordChecks do
    let reqVars <- liftErr (checkTypeSatisfiesOrd tenv ordc.span st.subst true ordc.ty)
    for rv in reqVars do
      if !allQuantVars.contains rv then
        throw { file := file, span := ordc.span, message := s!"ambiguous operand type `?t{rv}` for `Ord.compare`" }
  for hashc in st.hashChecks do
    let reqVars <- liftErr (checkTypeSatisfiesHash tenv hashc.span st.subst true hashc.ty)
    for rv in reqVars do
      if !allQuantVars.contains rv then
        throw { file := file, span := hashc.span, message := s!"ambiguous operand type `?t{rv}` for `Hash.hash`" }
  for affc in st.affineChecks do
    let resolved := applySubst st.subst affc.ty
    if classifyOwnership tenv allLinVars st.subst resolved == .linear then
      throw { file := file, span := affc.span, message := s!"cannot pass linear type `{resolved.render}` where a non-linear (affine) type is required (use `linear a` kind annotation)" }
  -- Validate Odin/Zig built-in primitive numeric/vector operators (no user-defined overloading, no defaulting!)
  for nc in st.numChecks do
    let resolved := applySubst st.subst nc.ty
    match resolved with
    | .tVar id =>
      let opLbl := match nc.kind with
        | .arith s | .ordered s => s | .intMod => "%" | .signedNeg => "unary `-`"
      throw { file := file, span := nc.span, message := s!"ambiguous numeric type `?t{id}` for `{opLbl}` (annotate a concrete numeric type such as `Int`, `Float32`, or `Vec3`; Xylem never silently defaults numeric types)" }
    | other =>
      let ok :=
        match nc.kind with
        | .arith _ =>
          match other with
          | .int | .int32 | .uint32 | .uint64 | .byte | .float | .float32 | .vec2 | .vec3 | .vec4 => true
          | _ => false
        | .intMod =>
          match other with
          | .int | .int32 | .uint32 | .uint64 | .byte => true
          | _ => false
        | .ordered _ =>
          match other with
          | .int | .int32 | .uint32 | .uint64 | .byte | .float | .float32 => true
          | _ => false
        | .signedNeg =>
          match other with
          | .int | .int32 | .float | .float32 | .vec2 | .vec3 | .vec4 => true
          | _ => false
      if !ok then
        let opLbl := match nc.kind with
          | .arith s | .ordered s => s | .intMod => "%" | .signedNeg => "unary `-`"
        throw { file := file, span := nc.span, message := s!"operator `{opLbl}` is only built in for primitive numeric/vector types, not `{other.render}` (user-defined operator overloading is not supported)" }

  -- 11b. Verify every `Trap.catchPure` callback is statically pure (only `core`/`format` functions & pure ops)!
  let texprSpanLocal : TExpr -> Span
    | .intLit _ sp | .int32Lit _ sp | .uint32Lit _ sp | .uint64Lit _ sp | .byteLit _ sp
    | .floatLit _ sp | .float32Lit _ sp | .boolLit _ sp | .charLit _ sp | .stringLit _ sp | .unitLit sp
    | .localVar _ _ sp | .topRef _ _ _ sp | .foreignRef _ _ _ sp | .builtinRef _ _ _ sp
    | .derivedCompareRef _ _ _ sp | .derivedDebugRef _ _ _ sp
    | .ctorVal _ _ _ _ _ sp | .tupleLit _ _ sp | .arrayLit _ _ _ sp | .recordLit _ _ _ _ sp
    | .fieldAccess _ _ _ _ _ _ _ sp | .recordUpdate _ _ _ _ _ sp
    | .borrow _ _ sp | .copyExpr _ _ _ sp | .lambda _ _ _ sp | .call _ _ _ sp
    | .unary _ _ _ sp | .binary _ _ _ _ _ sp | .letIn _ _ _ sp
    | .caseOf _ _ _ _ _ sp | .caseGuards _ _ sp => sp
  let pureTopNames : List String :=
    upstreamIfaces.foldl (fun acc ui =>
      if ui.layer == .core || ui.layer == .format then
        acc ++ ui.fnSchemes.map (fun (_, canon, _) => canon)
      else acc) []
  let rec checkPureExpr (fuel : Nat) (e : TExpr) : Except TypeError Unit :=
    match fuel with
    | 0 => .error { file := file, span := texprSpanLocal e, message := "`Trap.catchPure` purity check recursion depth exceeded" }
    | fuel' + 1 =>
      match e with
      | .intLit _ _ | .int32Lit _ _ | .uint32Lit _ _ | .uint64Lit _ _ | .byteLit _ _
      | .floatLit _ _ | .float32Lit _ _ | .boolLit _ _ | .charLit _ _ | .stringLit _ _ | .unitLit _
      | .localVar _ _ _ | .derivedCompareRef _ _ _ _ | .derivedDebugRef _ _ _ _ => .ok ()
      | .topRef cname _ _ sp =>
        if pureTopNames.contains cname then .ok ()
        else .error { file := file, span := sp, message := s!"`Trap.catchPure` callback may only call `core` or `format` functions (cannot call `{cname}`)" }
      | .foreignRef fnName _ _ sp =>
        .error { file := file, span := sp, message := s!"`Trap.catchPure` callback cannot call `ffi` foreign function `{fnName}`" }
      | .builtinRef op _ _ sp =>
        if op.requiresShellLayer then
          .error { file := file, span := sp, message := "`Trap.catchPure` callback cannot invoke Layer 3 `shell` IO/concurrency operations" }
        else .ok ()
      | .ctorVal _ _ _ args _ _ | .tupleLit args _ _ =>
        args.forM (checkPureExpr fuel')
      | .arrayLit args _ _ _ =>
        args.forM (checkPureExpr fuel')
      | .recordLit _ _ fields _ _ =>
        fields.forM (fun (_, fe) => checkPureExpr fuel' fe)
      | .recordUpdate base _ _ updates _ _ => do
        checkPureExpr fuel' base
        updates.forM (fun (_, ue) => checkPureExpr fuel' ue)
      | .fieldAccess target _ _ _ _ _ _ _ | .unary _ target _ _ | .borrow target _ _ | .copyExpr target _ _ _ =>
        checkPureExpr fuel' target
      | .binary _ l r _ _ _ => do
        checkPureExpr fuel' l
        checkPureExpr fuel' r
      | .call callee args _ _ => do
        checkPureExpr fuel' callee
        args.forM (checkPureExpr fuel')
      | .lambda _ body _ _ =>
        checkPureExpr fuel' body
      | .letIn binds body _ _ => do
        binds.forM (fun b => checkPureExpr fuel' b.rhs)
        checkPureExpr fuel' body
      | .caseOf scr _ _ arms _ _ => do
        checkPureExpr fuel' scr
        arms.forM (fun a => do
          a.guards.forM (fun g => do
            match g.cond with | some ce => checkPureExpr fuel' ce | none => .ok ()
            checkPureExpr fuel' g.body)
          match a.body with | some be => checkPureExpr fuel' be | none => .ok ())
      | .caseGuards gs _ _ =>
        gs.forM (fun g => do
          match g.cond with | some ce => checkPureExpr fuel' ce | none => .ok ()
          checkPureExpr fuel' g.body)
  let rec checkTrapCatchCalls (fuel : Nat) (e : TExpr) : Except TypeError Unit :=
    match fuel with
    | 0 => .error { file := file, span := texprSpanLocal e, message := "`Trap.catchPure` scan recursion depth exceeded" }
    | fuel' + 1 =>
      match e with
      | .call (.builtinRef .trapCatchPure _ _ sp) args _ _ => do
        match args with
        | [envArg, fnArg] =>
          checkTrapCatchCalls fuel' envArg
          match fnArg with
          | .topRef cname _ _ fsp =>
            if !pureTopNames.contains cname then
              .error { file := file, span := fsp, message := s!"`Trap.catchPure` callback must be a `core`/`format` function or pure lambda (cannot call `{cname}`)" }
            else .ok ()
          | .lambda _ body _ _ =>
            checkPureExpr 512 body
          | _ =>
            .error { file := file, span := texprSpanLocal fnArg, message := "`Trap.catchPure` callback must be a `core`/`format` function or pure lambda literal (arbitrary closure variables may hold `shell` effects)" }
        | _ => .error { file := file, span := sp, message := "arity mismatch for `Trap.catchPure`" }
      | .builtinRef .trapCatchPure _ _ sp =>
        .error { file := file, span := sp, message := "`Trap.catchPure` must be called directly with an environment borrow and a statically pure callback" }
      | .intLit _ _ | .int32Lit _ _ | .uint32Lit _ _ | .uint64Lit _ _ | .byteLit _ _
      | .floatLit _ _ | .float32Lit _ _ | .boolLit _ _ | .charLit _ _ | .stringLit _ _ | .unitLit _
      | .localVar _ _ _ | .topRef _ _ _ _ | .foreignRef _ _ _ _ | .builtinRef _ _ _ _
      | .derivedCompareRef _ _ _ _ | .derivedDebugRef _ _ _ _ => .ok ()
      | .ctorVal _ _ _ args _ _ | .tupleLit args _ _ =>
        args.forM (checkTrapCatchCalls fuel')
      | .arrayLit args _ _ _ =>
        args.forM (checkTrapCatchCalls fuel')
      | .recordLit _ _ fields _ _ =>
        fields.forM (fun (_, fe) => checkTrapCatchCalls fuel' fe)
      | .recordUpdate base _ _ updates _ _ => do
        checkTrapCatchCalls fuel' base
        updates.forM (fun (_, ue) => checkTrapCatchCalls fuel' ue)
      | .fieldAccess target _ _ _ _ _ _ _ | .unary _ target _ _ | .borrow target _ _ | .copyExpr target _ _ _ =>
        checkTrapCatchCalls fuel' target
      | .binary _ l r _ _ _ => do
        checkTrapCatchCalls fuel' l
        checkTrapCatchCalls fuel' r
      | .call callee args _ _ => do
        checkTrapCatchCalls fuel' callee
        args.forM (checkTrapCatchCalls fuel')
      | .lambda _ body _ _ =>
        checkTrapCatchCalls fuel' body
      | .letIn binds body _ _ => do
        binds.forM (fun b => checkTrapCatchCalls fuel' b.rhs)
        checkTrapCatchCalls fuel' body
      | .caseOf scr _ _ arms _ _ => do
        checkTrapCatchCalls fuel' scr
        arms.forM (fun a => do
          a.guards.forM (fun g => do
            match g.cond with | some ce => checkTrapCatchCalls fuel' ce | none => .ok ()
            checkTrapCatchCalls fuel' g.body)
          match a.body with | some be => checkTrapCatchCalls fuel' be | none => .ok ())
      | .caseGuards gs _ _ =>
        gs.forM (fun g => do
          match g.cond with | some ce => checkTrapCatchCalls fuel' ce | none => .ok ()
          checkTrapCatchCalls fuel' g.body)
  for f in checkedFns do
    checkTrapCatchCalls 512 f.body

  let localFnSchemes : List (String × String × Scheme) :=
    topEnv.take localTopEnv.length

  let tmod : TModule :=
    { file := file, layer := m.layer, name := m.name, exports := m.exports
    , adts := tenv.adts, records := tenv.records
    , functions := checkedFns, foreigns := checkedForeigns, subst := st.subst }
  let iface : ModuleInterface :=
    { name := m.name, layer := m.layer, exports := m.exports
    , adts := localAdts, records := localRecords
    , transitiveAdts := importedAdts.map (fun a => { a with isOpaqueExternal := true })
    , transitiveRecords := importedRecs.map (fun r => { r with isOpaqueExternal := true })
    , fnSchemes := localFnSchemes.map fun (surf, cn, sc) => (surf, cn, { sc with ty := applySubst st.subst sc.ty }) }

  return (tmod, iface)

def typeCheckModule (m : Module) : Except TypeError TModule := do
  let (tm, _) <- typeCheckModuleWithImports "<input>" m true []
  return tm

end Xylem.Core
