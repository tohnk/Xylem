import Xylem.Core.Layer
import Xylem.Core.Int64

namespace Xylem.Core

/-!
Monomorphic, explicitly typed ANF Core IR for Xylem v1 (Milestone 3).
- Every polymorphic function, ADT, and record has been monomorphized.
- Lifetimes are erased (`Ty.borrow inner` marks non-owning read-only views so `DropReuse`
  never drops borrowed values while LLVM lowers `Ty.borrow inner` identically to `inner`).
- Every lambda and first-class function reference is closure-converted into explicit
  `makeClosure` / `callClosure` with lifted `CoreClosureFn` definitions.
- Non-linear, non-recursive single-constructor single-field ADTs receive `.unboxedWrapper`
  representation (zero allocation, zero tag overhead).
- Fieldless enums receive `.fieldlessEnum` (bare `i32` tag).
- Supports heap-owning `String`, `Array a`, `Arena a`, Layer 3 linear IO (`Console`, `File`),
  Layer 4 `foreign` C calls, zero-check in-place record/array mutation, explicit `cloneVal`,
  and deterministic `dropVal` / `freeShallow` insertion.
- All passes over Core IR match every constructor exhaustively (no `_ =>` wildcards).
-/

inductive Ty where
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
  | array (elem : Ty)
  | slice (elem : Ty)
  | strSlice
  | box (elem : Ty)
  | arena (elem : Ty)
  | arenaId (elem : Ty)
  | slotMap (elem : Ty)
  | slotId (elem : Ty)
  | compactSlotMap (elem : Ty)
  | compactSlotId (elem : Ty)
  | secondaryMap (keyElem : Ty) (valElem : Ty)
  | gcArena (elem : Ty)
  | gcId (elem : Ty)
  | scope
  | sender (elem : Ty)
  | receiver (elem : Ty)
  | reply (elem : Ty)
  | awaiter (elem : Ty)
  | reqSender (req : Ty) (resp : Ty)
  | reqReceiver (req : Ty) (resp : Ty)
  | borrow (inner : Ty)
  | tuple (elems : List Ty)
  | adt (monoName : String)
  | record (monoName : String)
  | fn (params : List Ty) (ret : Ty)
  deriving Repr

mutual
  def Ty.beqList : List Ty → List Ty → Bool
    | [], [] => true
    | a :: as, b :: bs => Ty.beq a b && Ty.beqList as bs
    | _, _ => false

  def Ty.beq : Ty → Ty → Bool
    | .int, .int | .int32, .int32 | .uint32, .uint32 | .uint64, .uint64
    | .byte, .byte | .float, .float | .float32, .float32
    | .vec2, .vec2 | .vec3, .vec3 | .vec4, .vec4
    | .bool, .bool | .char, .char | .string, .string | .unit, .unit
    | .console, .console | .file, .file | .strSlice, .strSlice | .scope, .scope => true
    | .array x, .array y | .slice x, .slice y | .box x, .box y
    | .arena x, .arena y | .arenaId x, .arenaId y
    | .slotMap x, .slotMap y | .slotId x, .slotId y
    | .compactSlotMap x, .compactSlotMap y | .compactSlotId x, .compactSlotId y
    | .gcArena x, .gcArena y | .gcId x, .gcId y
    | .sender x, .sender y | .receiver x, .receiver y
    | .reply x, .reply y | .awaiter x, .awaiter y | .borrow x, .borrow y => Ty.beq x y
    | .secondaryMap x1 x2, .secondaryMap y1 y2
    | .reqSender x1 x2, .reqSender y1 y2
    | .reqReceiver x1 x2, .reqReceiver y1 y2 => Ty.beq x1 y1 && Ty.beq x2 y2
    | .adt x, .adt y | .record x, .record y => x == y
    | .tuple xs, .tuple ys => Ty.beqList xs ys
    | .fn ps1 r1, .fn ps2 r2 => Ty.beqList ps1 ps2 && Ty.beq r1 r2
    | _, _ => false
end

instance : BEq Ty where
  beq := Ty.beq

def Ty.unborrow : Ty -> Ty
  | .borrow inner => Ty.unborrow inner
  | other => other

def Ty.isBorrow : Ty -> Bool
  | .borrow _ => true
  | _ => false

def Ty.render : Ty -> String :=
  let rec go (fuel : Nat) (t : Ty) : String :=
    match fuel with
    | 0 => "..."
    | fuel' + 1 =>
      match t with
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
      | .array e => s!"Array ({go fuel' e})"
      | .slice e => s!"Slice ({go fuel' e})"
      | .strSlice => "StrSlice"
      | .box e => s!"Box ({go fuel' e})"
      | .arena e => s!"Arena ({go fuel' e})"
      | .arenaId e => s!"ArenaId ({go fuel' e})"
      | .slotMap e => s!"SlotMap ({go fuel' e})"
      | .slotId e => s!"SlotId ({go fuel' e})"
      | .compactSlotMap e => s!"CompactSlotMap ({go fuel' e})"
      | .compactSlotId e => s!"CompactSlotId ({go fuel' e})"
      | .secondaryMap k v => s!"SecondaryMap ({go fuel' k}) ({go fuel' v})"
      | .gcArena e => s!"GcArena ({go fuel' e})"
      | .gcId e => s!"GcId ({go fuel' e})"
      | .scope => "Scope"
      | .sender e => s!"Sender ({go fuel' e})"
      | .receiver e => s!"Receiver ({go fuel' e})"
      | .reply e => s!"Reply ({go fuel' e})"
      | .awaiter e => s!"Awaiter ({go fuel' e})"
      | .reqSender q r => s!"ReqSender ({go fuel' q}) ({go fuel' r})"
      | .reqReceiver q r => s!"ReqReceiver ({go fuel' q}) ({go fuel' r})"
      | .borrow inner => s!"&{go fuel' inner}"
      | .tuple es => "(" ++ String.intercalate ", " (es.map (go fuel')) ++ ")"
      | .adt n => n
      | .record n => n
      | .fn params ret =>
        let ps := params.map (go fuel')
        String.intercalate " -> " (ps ++ [go fuel' ret])
  go 64

/-- Representation strategy chosen for each monomorphic ADT.
    Stage 5: All non-recursive ADTs are unboxed inline by value:
    - `.fieldlessEnum`: bare `i32` tag.
    - `.unboxedWrapper innerTy`: zero-overhead identity to `innerTy` (non-linear 1-ctor 1-field).
    - `.unboxedTagged`: inline `{ f0, ... }` for 1-ctor ADTs or inline `{ i32, [N x carrier] }` for multi-ctor ADTs. -/
inductive AdtRepr where
  | fieldlessEnum
  | unboxedWrapper (innerTy : Ty)
  | unboxedTagged
  deriving Repr, BEq

structure MonoCtor where
  name : String
  tag : Nat
  fields : List Ty
  deriving Repr, BEq

structure MonoAdt where
  monoName : String
  ctors : List MonoCtor
  repr : AdtRepr
  baseName : String := ""
  deriving Repr, BEq

structure MonoRecord where
  monoName : String
  fields : List (String × Ty)
  baseName : String := ""
  deriving Repr, BEq

structure CoreForeignFn where
  cSymbol : String
  paramTys : List Ty
  retTy : Ty
  deriving Repr, BEq

inductive CoreUnOp where
  | neg
  | not
  | assertCond
  | intConst (w : IntWidth) (isMax : Bool)
  | intBitNot (w : IntWidth)
  | intCountOnes (w : IntWidth)
  | intLeadingZeros (w : IntWidth)
  | intTrailingZeros (w : IntWidth)
  | int32Neg
  | int32FromInt
  | int32ToInt
  | int32WrapFromInt
  | int32FromUInt32
  | uint32FromInt
  | uint32ToInt
  | uint32WrapFromInt
  | uint32FromInt32
  | uint64FromInt
  | uint64ToInt
  | uint64WrapFromInt
  | uint64WrapToInt
  | floatNeg
  | floatAbs
  | floatSqrt
  | floatFromInt
  | floatToFloat32
  | floatToInt
  | floatToBits
  | floatFromBits
  | float32Neg
  | float32Abs
  | float32Sqrt
  | float32FromInt
  | float32ToFloat
  | float32ToInt
  | float32ToBits
  | float32FromBits
  | floatMathUn (isF32 : Bool) (op : FloatMathUnOp)
  | vecNeg (dim : Nat)
  | vecLength (dim : Nat)
  | vecProj (dim : Nat) (idx : Nat)
  | byteToInt
  | byteFromInt
  | byteWrapFromInt
  | charToInt
  | charFromInt
  | stringLength
  | stringFromInt
  | stringFromFloat
  | floatParse
  | stringFromUtf8
  | stringFromUtf8Lossy
  | arrayLength
  | boxNew
  | boxUnbox
  | boxGet
  | arenaNew
  | arenaLen
  | arenaIdIndex
  | slotMapNew
  | slotMapLen
  | compactSlotMapNew
  | compactSlotMapLen
  | secMapNew
  | secMapLen
  | secMapClear
  | compactSecMapNew
  | gcArenaNew
  | gcArenaLen
  | gcIdIndex
  | consoleReadLine
  | fileOpenWrite
  | fileOpenAppend
  | fileOpenRead
  | fileReadAll
  | fileReadBytes
  | fileClose
  | fileExists
  | fileRemove
  | fileSync
  | fileSize
  | fileLock
  | fileUnlock
  | dirList
  | dirCreateAll
  | dirRemoveAll
  | processArgs
  | envGet
  | timeNowMs
  | timeMonotonicMs
  | timeMonotonicNs
  | timeSleepMs
  | chanNew
  | chanCloneSender
  | chanCloseSender
  | chanRecv
  | chanTryRecv
  | chanCloseReceiver
  | oneshotNew
  | oneshotRecv
  | reqChanNew
  | reqChanCloneSender
  | reqChanCloseSender
  | reqChanAccept
  | reqChanCloseReceiver
  | cancelNew
  | cancelCloneToken
  | cancelTrigger
  | cancelCloseTrigger
  | cancelIsCancelled
  | cancelCloseToken
  | crashSnapOpen
  | crashSnapClose
  | signalInstallInterrupt
  | signalWasInterrupted
  | signalClearInterrupt
  | osRandomBytes
  | arrayAsSlice
  | sliceLen
  | sliceToArray
  | stringAsSlice
  | stringAsBytes
  | stringToBytes
  | strSliceLen
  | strSliceToString
  | strSliceAsBytes
  | strSliceToBytes
  | hashScalar
  | hashString
  | hashStrSlice
  | debugScalar
  deriving Repr, BEq, DecidableEq

inductive CoreBinOp where
  | add
  | sub
  | mul
  | div
  | mod
  | intQuot
  | intRem
  | intCompare
  | floatAdd
  | floatSub
  | floatMul
  | floatDiv
  | floatLt
  | floatLe
  | floatGt
  | floatGe
  | floatCompare
  | float32Add
  | float32Sub
  | float32Mul
  | float32Div
  | float32Lt
  | float32Le
  | float32Gt
  | float32Ge
  | float32Eq
  | float32Neq
  | float32Compare
  | floatMathBin (isF32 : Bool) (op : FloatMathBinOp)
  | fixedAdd (w : IntWidth)
  | fixedSub (w : IntWidth)
  | fixedMul (w : IntWidth)
  | fixedDiv (w : IntWidth)
  | fixedMod (w : IntWidth)
  | int32Quot
  | int32Rem
  | fixedEq (w : IntWidth)
  | fixedNeq (w : IntWidth)
  | fixedLt (w : IntWidth)
  | fixedLe (w : IntWidth)
  | fixedGt (w : IntWidth)
  | fixedGe (w : IntWidth)
  | fixedCompare (w : IntWidth)
  | intWrapAdd (w : IntWidth)
  | intWrapSub (w : IntWidth)
  | intWrapMul (w : IntWidth)
  | intBitAnd (w : IntWidth)
  | intBitOr (w : IntWidth)
  | intBitXor (w : IntWidth)
  | intShl (w : IntWidth)
  | intLshr (w : IntWidth)
  | intAshr (w : IntWidth)
  | intRotl (w : IntWidth)
  | intRotr (w : IntWidth)
  | vecAdd (dim : Nat)
  | vecSub (dim : Nat)
  | vecMul (dim : Nat)
  | vecDiv (dim : Nat)
  | vecEq (dim : Nat)
  | vecNeq (dim : Nat)
  | vecScale (dim : Nat)
  | vecDot (dim : Nat)
  | vec3Cross
  | byteAdd
  | byteSub
  | byteCompare
  | charCompare
  | boolCompare
  | unitCompare
  | eqInt
  | neqInt
  | eqByte
  | neqByte
  | eqFloat
  | neqFloat
  | eqBool
  | neqBool
  | eqChar
  | neqChar
  | eqString
  | neqString
  | eqUnit
  | neqUnit
  | eqArenaId
  | neqArenaId
  | arenaIdCompare
  | eqSlotId
  | neqSlotId
  | slotIdCompare
  | eqCompactSlotId
  | neqCompactSlotId
  | compactSlotIdCompare
  | eqGcId
  | neqGcId
  | gcIdCompare
  | hashCombine
  | lt
  | le
  | gt
  | ge
  | stringAppend
  | stringAppendSlice
  | stringPushChar
  | stringCompare
  | stringByteAt
  | arrayGet
  | arrayPush
  | arrayAppend
  | arrayAppendSlice
  | arrayReplicate
  | sliceGet
  | strSliceByteAt
  | eqStrSlice
  | neqStrSlice
  | strSliceCompare
  | arenaAlloc
  | arenaGet
  | slotMapInsert
  | compactSlotMapInsert
  | gcArenaAlloc
  | gcArenaGet
  | consolePrint
  | consolePrintRaw
  | consoleEprint
  | consoleEprintRaw
  | fileWrite
  | fileWriteBytes
  | fileRename
  | fileReadChunk
  | fileChmod
  | crashSnapCommit
  | processRun
  | chanSend
  | chanRecvTimeout
  | oneshotSend
  | reqChanCall
  | reqChanAcceptTimeout
  deriving Repr, BEq, DecidableEq

inductive CorePrimOp where
  | arenaTryGet
  | arenaNext
  | slotMapGet
  | slotMapNext
  | slotMapSet
  | slotMapUpdate
  | slotMapRemove
  | slotMapDrain
  | compactSlotMapGet
  | compactSlotMapNext
  | compactSlotMapSet
  | compactSlotMapUpdate
  | compactSlotMapRemove
  | compactSlotMapDrain
  | secMapSet
  | secMapGet
  | secMapRemove
  | compactSecMapSet
  | compactSecMapGet
  | compactSecMapRemove
  | gcArenaTryGet
  | gcArenaSet
  | gcArenaCompact
  | parJoin
  | parMap
  | taskScope
  | taskScopeWith
  | taskSpawn
  | chanSelect2
  | chanSelect2Timeout
  | consoleReadLineCancel
  | processRunCancel
  | processRunBytes
  | processSpawn
  | processWriteStdin
  | processCloseStdin
  | processReadStdout
  | processReadStderr
  | processKill
  | processWaitCancel
  | processClose
  | dirCwd
  | fileIsDir
  | fileStat
  | fileSeek
  | fileTryLock
  | envAll
  | trapCatchPure
  | vecNew (dim : Nat)
  | arrayPop
  | arrayReplace
  | arraySlice
  | arrayTrySlice
  | sliceTryGet
  | sliceSub
  | sliceTrySub
  | stringSlice
  | stringTrySlice
  | strSliceSub
  | strSliceTrySub
  | strSliceCharAt
  deriving Repr, BEq, DecidableEq

/-- Pure atomic scalar/variable values (no heap allocation, no traps). -/
inductive Atom where
  | intLit (val : Int)
  | int32Lit (val : Int)
  | uint32Lit (val : Nat)
  | uint64Lit (val : Nat)
  | byteLit (val : Nat)
  | floatLit (val : Float)
  | float32Lit (val : Float32)
  | boolLit (val : Bool)
  | charLit (val : Char)
  | unitLit
  | var (name : String) (ty : Ty)
  deriving Repr, BEq

def Atom.ty : Atom -> Ty
  | .intLit _ => .int
  | .int32Lit _ => .int32
  | .uint32Lit _ => .uint32
  | .uint64Lit _ => .uint64
  | .byteLit _ => .byte
  | .floatLit _ => .float
  | .float32Lit _ => .float32
  | .boolLit _ => .bool
  | .charLit _ => .char
  | .unitLit => .unit
  | .var _ t => t

/-- Computations in monomorphic ANF Core IR. -/
inductive CoreExpr where
  | atom (a : Atom)
  | stringLit (val : String)
  | unary (op : CoreUnOp) (arg : Atom) (ty : Ty)
  | binary (op : CoreBinOp) (lhs : Atom) (rhs : Atom) (ty : Ty)
  | callDirect (fnName : String) (args : List Atom) (retTy : Ty)
  | callForeign (cSymbol : String) (args : List Atom) (retTy : Ty)
  | primCall (op : CorePrimOp) (args : List Atom) (retTy : Ty)
  | makeClosure (cloFnName : String) (captures : List Atom) (fnTy : Ty)
  | callClosure (callee : Atom) (args : List Atom) (retTy : Ty)
  | makeTuple (elems : List Atom) (ty : Ty)
  | tupleProj (target : Atom) (idx : Nat) (ty : Ty)
  | makeRecord (monoName : String) (fields : List Atom) (ty : Ty)
  | recordProj (target : Atom) (monoName : String) (idx : Nat) (ty : Ty)
  | recordSetInPlace (target : Atom) (monoName : String) (idx : Nat) (val : Atom) (ty : Ty)
  | makeCtor (monoName : String) (tag : Nat) (fields : List Atom) (ty : Ty)
  | ctorTag (target : Atom) (monoName : String)
  | ctorProj (target : Atom) (monoName : String) (tag : Nat) (idx : Nat) (ty : Ty)
  | makeArray (elems : List Atom) (elemTy : Ty)
  | arraySet (arr : Atom) (idx : Atom) (val : Atom) (elemTy : Ty)
  | arraySwap (arr : Atom) (i : Atom) (j : Atom) (elemTy : Ty)
  | borrowVal (target : Atom) (ty : Ty)
  | takeOwned (target : Atom) (ty : Ty)
  | cloneVal (target : Atom) (ty : Ty)
  | dropVal (target : Atom) (ty : Ty)
  | freeShallow (target : Atom)
  | letVal (name : String) (ty : Ty) (rhs : CoreExpr) (body : CoreExpr)
  | caseBool (scrut : Atom) (onTrue : CoreExpr) (onFalse : CoreExpr) (ty : Ty)
  | caseInt (scrut : Atom) (branches : List (Int × CoreExpr)) (defaultBranch : CoreExpr) (ty : Ty)
  | trap (reason : TrapReason) (ty : Ty)
  deriving Repr, BEq

def CoreExpr.ty : CoreExpr -> Ty
  | .atom a => a.ty
  | .stringLit _ => .string
  | .unary _ _ t => t
  | .binary _ _ _ t => t
  | .callDirect _ _ t => t
  | .callForeign _ _ t => t
  | .primCall _ _ t => t
  | .makeClosure _ _ t => t
  | .callClosure _ _ t => t
  | .makeTuple _ t => t
  | .tupleProj _ _ t => t
  | .makeRecord _ _ t => t
  | .recordProj _ _ _ t => t
  | .recordSetInPlace _ _ _ _ t => t
  | .makeCtor _ _ _ t => t
  | .ctorTag _ _ => .int
  | .ctorProj _ _ _ _ t => t
  | .makeArray _ et => .array et
  | .arraySet _ _ _ et => .array et
  | .arraySwap _ _ _ et => .array et
  | .borrowVal _ t => t
  | .takeOwned _ t => t
  | .cloneVal _ t => t
  | .dropVal _ _ => .unit
  | .freeShallow _ => .unit
  | .letVal _ _ _ body => body.ty
  | .caseBool _ _ _ t => t
  | .caseInt _ _ _ t => t
  | .trap _ t => t

/-- `$loop$` is reserved in canonical names. Ignore specialization suffixes: a
    polymorphic source function actually named `loop` has a name like `M$loop$$...`. -/
def isLoopInstance (name : String) : Bool :=
  ((name.splitOn "$$").headD name).contains "$loop$"

structure CoreFn where
  name : String
  params : List (String × Ty)
  retTy : Ty
  body : CoreExpr
  isCompilerGenerated : Bool := false
  deriving Repr, BEq

/-- Lifted closure body function: takes explicit capture fields + regular params. -/
structure CoreClosureFn where
  name : String
  captures : List (String × Ty)
  params : List (String × Ty)
  retTy : Ty
  body : CoreExpr
  deriving Repr, BEq

structure CoreProgram where
  layer : Layer
  moduleName : String
  exports : List String
  adts : List MonoAdt
  records : List MonoRecord
  foreigns : List CoreForeignFn
  functions : List CoreFn
  closures : List CoreClosureFn
  deriving Repr, BEq

/-- Single source of truth for whether a concrete `Ty` owns heap memory that requires deterministic drop.
    Tracks visited ADT names to guard against cycles and fails CLOSED to `true` on fuel exhaustion. -/
def tyNeedsDrop (adts : List MonoAdt) (t : Ty) : Bool :=
  let rec go (fuel : Nat) (visited : List String) (ty : Ty) : Bool :=
    match fuel with
    | 0 => true
    | fuel' + 1 =>
      match ty with
      | .int | .int32 | .uint32 | .uint64 | .byte | .float | .float32 | .vec2 | .vec3 | .vec4
      | .bool | .char | .unit | .console | .file
      | .slice _ | .strSlice
      | .arenaId _ | .slotId _ | .compactSlotId _ | .gcId _
      | .scope | .sender _ | .receiver _ | .reply _ | .awaiter _ | .reqSender _ _ | .reqReceiver _ _
      | .borrow _ => false
      | .string | .array _ | .box _ | .arena _ | .slotMap _ | .compactSlotMap _ | .secondaryMap _ _ | .gcArena _ | .tuple _ | .record _ | .fn _ _ => true
      | .adt monoName =>
        if visited.contains monoName then true
        else
          match adts.find? (fun a => a.monoName == monoName) with
          | some madt =>
            match madt.repr with
            | .fieldlessEnum => false
            | .unboxedWrapper inner => go fuel' (monoName :: visited) inner
            | .unboxedTagged => true
          | none => true
  go 128 [] t

def CoreProgram.needsDrop (prog : CoreProgram) (t : Ty) : Bool :=
  tyNeedsDrop prog.adts t

/-- True when destructuring `t` marks an ownership split via `freeShallow` in Core IR
    (preventing `DropReuse` from double-dropping moved fields; in LLVM codegen, unboxed
    aggregates emit `freeShallow` as a zero-instruction no-op). -/
def tyIsShallowBoxed (adts : List MonoAdt) (t : Ty) : Bool :=
  match t with
  | .tuple _ | .record _ => true
  | .adt monoName =>
    match adts.find? (fun a => a.monoName == monoName) with
    | some madt => madt.repr == .unboxedTagged
    | none => false
  | _ => false

def CoreProgram.isShallowBoxed (prog : CoreProgram) (t : Ty) : Bool :=
  tyIsShallowBoxed prog.adts t

end Xylem.Core
