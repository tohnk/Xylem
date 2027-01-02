import Xylem.Core.Totality
import Xylem.Core.HolNumbers
import Xylem.Core.HolKernel

namespace Xylem.Core

/-!
Layer 1 (`core`) & Layer 2 (`pure`) Fail-Closed HOL Exporter and Automatic Trap-Freedom /
Termination / Precondition Verification Condition (VC) Generator (SPEC.md Sections 1, 5.3, 7).
- Pure, total, proof-friendly Lean 4 (zero `Id.run`, zero `let mut`, zero `partial`).
- **Fail-closed:** Every unsupported pattern form, fuel exhaustion, unbound free variable,
  first-class trapping builtin, first-class `requires`/`decreases` function, or unverified
  external call returns an explicit `.error` rather than silently mistranslating or dropping VCs.
- Completely erases read-only lifetimes (`&'a T` → `T`), `&expr` → `expr`, and `copy expr` → `expr`.
- Expands ADT `case` catch-all wildcards/variables across all remaining constructors into exact
  `.matchCtor` terms; translates flat tuple/record destructuring cleanly into `.matchCtor`.
- Properly shadows and alpha-renames inner binders (`case`, `lambda`, `let` destructuring) against
  all active outer variables so outer substitutions and path hypotheses can NEVER capture inner
  variables.
- Universally quantifies every VC over both function parameters and inner binders (`case`/`lambda`/
  destructured `let`), closing every emitted `ProofObligation`.
-/

structure FnPrecond where
  fnName : String
  /-- Declared with `traps_unless`: breaking the condition stops the program instead of giving a wrong
      answer, so only callers checked for trap-freedom have to prove it. -/
  trapOnly : Bool := false
  params : List (String × HolTy)
  prop : HolTerm
  deriving Repr

/-- `pc.prop` for a call with arguments `args`. A generic function's condition is stated for its declared
    type variables, so they are first replaced by the types this call uses. -/
def FnPrecond.instantiate (pc : FnPrecond) (args : List HolTerm) : Except String HolTerm := do
  if pc.params.length != args.length then .error s!"`requires {pc.fnName}` arity mismatch"
  let env <- (pc.params.zip args).foldlM (fun env ((n, pty), a) =>
    match (holTermTy? 1024 a).bind (matchHolTy 64 env pty) with
    | some env' => .ok env'
    | none => .error s!"`requires {pc.fnName}`: argument for `{n}` does not have type `{pty.render}`") []
  let prop <- substTermTyChecked 1024 env pc.prop
  substManyChecked 1024 ((pc.params.map Prod.fst).zip args) prop

structure ProofObligation where
  name : String
  fnName : String
  kind : String
  span : Span
  goal : HolTerm
  deriving Repr

structure HolModuleExport where
  moduleName : String
  layer : Layer
  theory : HolTheory
  obligations : List ProofObligation
  /-- Names whose recursive equations have no termination certificate. Parse the
      signatures, but never give these equations to a proof or an importer. -/
  opaqueRecursion : List String := []
  deriving Repr

/-- Exhaustive classification of whether a `BuiltinOp` can trap at runtime. -/
def BuiltinOp.canTrap : BuiltinOp -> Bool
  | .assertCond
  | .int32Quot | .int32Rem
  | .intShl _ | .intLshr _ | .intAshr _ | .intRotl _ | .intRotr _
  | .floatAbs | .floatSqrt | .floatFromInt | .floatToFloat32
  | .float32Abs | .float32Sqrt | .float32FromInt | .float32FromFloat | .float32ToFloat
  | .floatMathUn _ _ | .floatMathBin _ _
  | .vecScale _ | .vecDot _ | .vecLength _ | .vec3Cross
  | .intQuot | .intRem
  | .stringByteAt | .stringSlice | .strSliceByteAt | .strSliceSub
  | .arrayGet | .arraySet | .arrayReplace | .arraySwap | .arrayReplicate | .arraySlice
  | .sliceGet | .sliceSub
  | .arenaGet | .secMapSet | .compactSecMapSet | .gcArenaGet | .gcArenaSet | .gcArenaCompact => true
  | .intConst _ _
  | .intWrapAdd _ | .intWrapSub _ | .intWrapMul _
  | .intBitAnd _ | .intBitOr _ | .intBitXor _ | .intBitNot _
  | .intCountOnes _ | .intLeadingZeros _ | .intTrailingZeros _
  | .int32FromInt | .int32ToInt | .int32WrapFromInt | .int32FromUInt32 | .int32Compare
  | .uint32FromInt | .uint32ToInt | .uint32WrapFromInt | .uint32FromInt32 | .uint32Compare
  | .uint64FromInt | .uint64ToInt | .uint64WrapFromInt | .uint64WrapToInt | .uint64Compare
  | .floatCompare | .floatToInt | .floatToBits | .floatFromBits
  | .float32Compare | .float32ToInt | .float32ToBits | .float32FromBits
  | .vecNew _
  | .byteFromInt | .byteToInt | .byteWrapFromInt | .byteCompare
  | .charFromInt | .charToInt | .charCompare
  | .intCompare | .boolCompare | .unitCompare
  | .stringLength | .stringAppend | .stringAppendSlice | .stringPushChar | .stringFromInt | .stringFromFloat | .stringFromBool | .floatParse | .stringCompare | .stringFromUtf8 | .stringFromUtf8Lossy
  | .stringAsSlice | .stringTrySlice | .stringAsBytes | .stringToBytes
  | .strSliceLen | .strSliceCharAt | .strSliceTrySub | .strSliceToString | .strSliceCompare | .strSliceAsBytes | .strSliceToBytes
  | .arrayLength | .arrayPush | .arrayPop | .arrayAppend | .arrayAppendSlice | .arrayAsSlice | .arrayTrySlice
  | .sliceLen | .sliceTryGet | .sliceTrySub | .sliceToArray
  | .boxNew | .boxUnbox | .boxGet
  | .arenaNew | .arenaAlloc | .arenaTryGet | .arenaNext | .arenaLen | .arenaIdIndex | .arenaIdCompare
  | .slotMapNew | .slotMapInsert | .slotMapGet | .slotMapNext | .slotMapSet | .slotMapUpdate | .slotMapRemove | .slotMapLen | .slotMapDrain | .slotIdCompare
  | .compactSlotMapNew | .compactSlotMapInsert | .compactSlotMapGet | .compactSlotMapNext | .compactSlotMapSet | .compactSlotMapUpdate | .compactSlotMapRemove | .compactSlotMapLen | .compactSlotMapDrain | .compactSlotIdCompare
  | .secMapNew | .secMapGet | .secMapRemove | .secMapClear | .secMapLen
  | .compactSecMapNew | .compactSecMapGet | .compactSecMapRemove | .compactSecMapClear | .compactSecMapLen
  | .gcArenaNew | .gcArenaAlloc | .gcArenaTryGet | .gcArenaLen | .gcIdIndex | .gcIdCompare
  | .ordCompare | .hashHash
  | .parJoin | .parMap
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
  | .signalInstallInterrupt | .signalWasInterrupted | .signalClearInterrupt | .osRandomBytes => false

/-- Exhaustive expected argument arity for every `BuiltinOp`. -/
def BuiltinOp.arity : BuiltinOp -> Nat
  | .intConst _ _ => 0
  | .assertCond
  | .intBitNot _
  | .intCountOnes _ | .intLeadingZeros _ | .intTrailingZeros _
  | .int32FromInt | .int32ToInt | .int32WrapFromInt | .int32FromUInt32
  | .uint32FromInt | .uint32ToInt | .uint32WrapFromInt | .uint32FromInt32
  | .uint64FromInt | .uint64ToInt | .uint64WrapFromInt | .uint64WrapToInt
  | .floatAbs | .floatSqrt | .floatFromInt | .floatToFloat32 | .floatToInt | .floatToBits | .floatFromBits
  | .float32Abs | .float32Sqrt | .float32FromInt | .float32FromFloat | .float32ToFloat | .float32ToInt | .float32ToBits | .float32FromBits
  | .floatMathUn _ _
  | .vecLength _
  | .byteFromInt | .byteToInt | .byteWrapFromInt | .charFromInt | .charToInt
  | .stringLength | .stringFromInt | .stringFromFloat | .stringFromBool | .floatParse | .stringFromUtf8 | .stringFromUtf8Lossy | .stringAsSlice | .stringAsBytes | .stringToBytes
  | .strSliceLen | .strSliceToString | .strSliceAsBytes | .strSliceToBytes
  | .arrayLength | .arrayPop | .arrayAsSlice | .sliceLen | .sliceToArray
  | .boxNew | .boxUnbox | .boxGet
  | .arenaNew | .arenaLen | .arenaIdIndex
  | .slotMapNew | .slotMapLen | .compactSlotMapNew | .compactSlotMapLen | .secMapNew | .secMapClear | .secMapLen | .compactSecMapNew | .compactSecMapClear | .compactSecMapLen
  | .gcArenaNew | .gcArenaLen | .gcIdIndex | .hashHash
  | .consoleReadLine
  | .fileOpenWrite | .fileOpenAppend | .fileOpenRead | .fileReadAll | .fileReadBytes | .fileClose
  | .fileExists | .fileRemove | .fileSync | .fileSize | .fileLock | .fileTryLock | .fileUnlock | .fileIsDir | .fileStat | .dirList | .dirCreateAll | .dirRemoveAll | .dirCwd
  | .processArgs | .processCloseStdin | .processKill | .processClose | .envGet | .envAll | .timeNowMs | .timeMonotonicMs | .timeMonotonicNs | .timeSleepMs
  | .taskScope
  | .chanNew | .chanCloneSender | .chanCloseSender | .chanRecv | .chanTryRecv | .chanCloseReceiver
  | .oneshotNew | .oneshotRecv
  | .reqChanNew | .reqChanCloneSender | .reqChanCloseSender | .reqChanAccept | .reqChanCloseReceiver
  | .cancelNew | .cancelCloneToken | .cancelTrigger | .cancelCloseTrigger | .cancelIsCancelled | .cancelCloseToken
  | .crashSnapOpen | .crashSnapClose
  | .signalInstallInterrupt | .signalWasInterrupted | .signalClearInterrupt | .osRandomBytes => 1
  | .intWrapAdd _ | .intWrapSub _ | .intWrapMul _
  | .intBitAnd _ | .intBitOr _ | .intBitXor _
  | .intShl _ | .intLshr _ | .intAshr _ | .intRotl _ | .intRotr _
  | .int32Quot | .int32Rem | .int32Compare
  | .uint32Compare | .uint64Compare
  | .floatCompare
  | .float32Compare
  | .floatMathBin _ _
  | .vecScale _ | .vecDot _ | .vec3Cross
  | .byteCompare | .charCompare
  | .intQuot | .intRem | .intCompare | .boolCompare | .unitCompare
  | .stringAppend | .stringAppendSlice | .stringPushChar | .stringCompare | .stringByteAt
  | .strSliceByteAt | .strSliceCharAt | .strSliceCompare
  | .arrayGet | .arrayPush | .arrayAppend | .arrayAppendSlice | .arrayReplicate
  | .sliceGet | .sliceTryGet
  | .arenaAlloc | .arenaGet | .arenaTryGet | .arenaNext | .arenaIdCompare
  | .slotMapInsert | .slotMapGet | .slotMapNext | .slotMapRemove | .slotIdCompare
  | .compactSlotMapInsert | .compactSlotMapGet | .compactSlotMapNext | .compactSlotMapRemove | .compactSlotIdCompare
  | .secMapGet | .secMapRemove | .compactSecMapGet | .compactSecMapRemove
  | .gcArenaAlloc | .gcArenaGet | .gcArenaTryGet | .gcIdCompare
  | .ordCompare
  | .parJoin | .parMap
  | .consolePrint | .consolePrintRaw | .consoleEprint | .consoleEprintRaw | .fileWrite | .fileWriteBytes | .fileRename | .fileReadChunk | .fileChmod | .fileSeek | .crashSnapCommit | .processRun | .processWriteStdin
  | .chanSend | .chanRecvTimeout | .chanSelect2 | .oneshotSend | .reqChanCall | .reqChanAcceptTimeout | .taskScopeWith | .trapCatchPure => 2
  | .vecNew dim => dim
  | .arraySet | .arrayReplace | .arraySwap | .arraySlice | .arrayTrySlice | .sliceSub | .sliceTrySub
  | .stringSlice | .stringTrySlice | .strSliceSub | .strSliceTrySub
  | .slotMapSet | .slotMapUpdate | .slotMapDrain | .compactSlotMapSet | .compactSlotMapUpdate | .compactSlotMapDrain | .secMapSet | .compactSecMapSet | .gcArenaSet | .taskSpawn | .chanSelect2Timeout | .consoleReadLineCancel | .processWaitCancel => 3
  | .gcArenaCompact | .processRunCancel | .processSpawn | .processReadStdout | .processReadStderr => 4
  | .processRunBytes => 7

def intWidthPrefix : IntWidth -> String
  | .i64 => "Int"
  | .i32 => "Int32"
  | .u32 => "UInt32"
  | .u64 => "UInt64"
  | .u8 => "Byte"

def floatMathUnName : FloatMathUnOp -> String
  | .sin => "sin" | .cos => "cos" | .tan => "tan" | .asin => "asin" | .acos => "acos"
  | .floor => "floor" | .ceil => "ceil" | .round => "round" | .exp => "exp" | .log => "log"

def floatMathBinName : FloatMathBinOp -> String
  | .atan2 => "atan2" | .min => "min" | .max => "max" | .pow => "pow"

def stripCanonPrefix (canon : String) : String :=
  match canon.splitOn "$" with
  | [_, rest] => rest
  | _ => canon

/-- Decode a module prefix up to the first separator, leaving the member
    untouched. An unqualified builtin stays unqualified. -/
def holNameChars : List Char → List Char → List Char
  | [], acc => acc.reverse
  | '$' :: rest, acc => acc.reverse ++ '.' :: rest
  | '_' :: '_' :: rest, acc => holNameChars rest ('_' :: acc)
  | '_' :: 'd' :: rest, acc => holNameChars rest ('.' :: acc)
  | c :: rest, acc => holNameChars rest (c :: acc)

/-- Preserve the defining module all the way into HOL types, including
    opaque names and type arguments. `Left.Flag` is not `Right.Flag` even if
    each module separately has a unique short name and identical labels. -/
def holQualifiedName (canon : String) : String :=
  String.ofList (holNameChars canon.toList [])

/-- Canonical Xylem surface name for every pure `BuiltinOp` (`SEAM-S1-3`: avoids leaking
    Lean `repr` strings and unifies direct calls with first-class builtin references). -/
def BuiltinOp.holName : BuiltinOp -> String
  | .assertCond => "assert"
  | .intConst w isMax => s!"{intWidthPrefix w}.{if isMax then "maxValue" else "minValue"}"
  | .intWrapAdd w => s!"{intWidthPrefix w}.wrappingAdd"
  | .intWrapSub w => s!"{intWidthPrefix w}.wrappingSub"
  | .intWrapMul w => s!"{intWidthPrefix w}.wrappingMul"
  | .intBitAnd w => s!"{intWidthPrefix w}.bitAnd"
  | .intBitOr w => s!"{intWidthPrefix w}.bitOr"
  | .intBitXor w => s!"{intWidthPrefix w}.bitXor"
  | .intBitNot w => s!"{intWidthPrefix w}.bitNot"
  | .intShl w => s!"{intWidthPrefix w}.shl"
  | .intLshr w => s!"{intWidthPrefix w}.lshr"
  | .intAshr w => s!"{intWidthPrefix w}.ashr"
  | .intRotl w => s!"{intWidthPrefix w}.rotl"
  | .intRotr w => s!"{intWidthPrefix w}.rotr"
  | .intCountOnes w => s!"{intWidthPrefix w}.countOnes"
  | .intLeadingZeros w => s!"{intWidthPrefix w}.leadingZeros"
  | .intTrailingZeros w => s!"{intWidthPrefix w}.trailingZeros"
  | .int32FromInt => "Int32.fromInt"
  | .int32ToInt => "Int32.toInt"
  | .int32WrapFromInt => "Int32.wrappingFromInt"
  | .int32FromUInt32 => "Int32.fromUInt32"
  | .int32Quot => "Int32.quot"
  | .int32Rem => "Int32.rem"
  | .int32Compare => "Int32.compare"
  | .uint32FromInt => "UInt32.fromInt"
  | .uint32ToInt => "UInt32.toInt"
  | .uint32WrapFromInt => "UInt32.wrappingFromInt"
  | .uint32FromInt32 => "UInt32.fromInt32"
  | .uint32Compare => "UInt32.compare"
  | .uint64FromInt => "UInt64.fromInt"
  | .uint64ToInt => "UInt64.toInt"
  | .uint64WrapFromInt => "UInt64.wrappingFromInt"
  | .uint64WrapToInt => "UInt64.wrappingToInt"
  | .uint64Compare => "UInt64.compare"
  | .intQuot => "Int.quot"
  | .intRem => "Int.rem"
  | .intCompare => "Int.compare"
  | .boolCompare => "Bool.compare"
  | .unitCompare => "Unit.compare"
  | .byteFromInt => "Byte.fromInt"
  | .byteToInt => "Byte.toInt"
  | .byteWrapFromInt => "Byte.wrappingFromInt"
  | .byteCompare => "Byte.compare"
  | .charFromInt => "Char.fromInt"
  | .charToInt => "Char.toInt"
  | .charCompare => "Char.compare"
  | .floatAbs => "Float.abs"
  | .floatSqrt => "Float.sqrt"
  | .floatFromInt => "Float.fromInt"
  | .floatToFloat32 => "Float.toFloat32"
  | .floatToInt => "Float.toInt"
  | .floatToBits => "Float.toBits"
  | .floatFromBits => "Float.fromBits"
  | .floatCompare => "Float.compare"
  | .float32Abs => "Float32.abs"
  | .float32Sqrt => "Float32.sqrt"
  | .float32Compare => "Float32.compare"
  | .float32FromInt => "Float32.fromInt"
  | .float32FromFloat => "Float32.fromFloat"
  | .float32ToFloat => "Float32.toFloat"
  | .float32ToInt => "Float32.toInt"
  | .float32ToBits => "Float32.toBits"
  | .float32FromBits => "Float32.fromBits"
  | .floatMathUn isF32 mop => s!"{if isF32 then "Float32" else "Float"}.{floatMathUnName mop}"
  | .floatMathBin isF32 mop => s!"{if isF32 then "Float32" else "Float"}.{floatMathBinName mop}"
  | .vecNew dim => s!"Vec{dim}.new"
  | .vecScale dim => s!"Vec{dim}.scale"
  | .vecDot dim => s!"Vec{dim}.dot"
  | .vecLength dim => s!"Vec{dim}.length"
  | .vec3Cross => "Vec3.cross"
  | .stringLength => "String.length"
  | .stringByteAt => "String.byteAt"
  | .stringAppend => "String.append"
  | .stringAppendSlice => "String.appendSlice"
  | .stringPushChar => "String.pushChar"
  | .stringFromInt => "String.fromInt"
  | .stringFromFloat => "String.fromFloat"
  | .stringFromBool => "String.fromBool"
  | .floatParse => "Float.parse"
  | .stringCompare => "String.compare"
  | .stringFromUtf8 => "String.fromUtf8"
  | .stringFromUtf8Lossy => "String.fromUtf8Lossy"
  | .stringAsSlice => "String.asSlice"
  | .stringSlice => "String.slice"
  | .stringTrySlice => "String.trySlice"
  | .stringAsBytes => "String.asBytes"
  | .stringToBytes => "String.toBytes"
  | .strSliceLen => "StrSlice.len"
  | .strSliceByteAt => "StrSlice.byteAt"
  | .strSliceCharAt => "StrSlice.charAt"
  | .strSliceSub => "StrSlice.sub"
  | .strSliceTrySub => "StrSlice.trySub"
  | .strSliceToString => "StrSlice.toString"
  | .strSliceCompare => "StrSlice.compare"
  | .strSliceAsBytes => "StrSlice.asBytes"
  | .strSliceToBytes => "StrSlice.toBytes"
  | .arrayLength => "Array.length"
  | .arrayGet => "Array.get"
  | .arraySet => "Array.set"
  | .arrayPush => "Array.push"
  | .arrayPop => "Array.pop"
  | .arrayReplace => "Array.replace"
  | .arraySwap => "Array.swap"
  | .arrayAppend => "Array.append"
  | .arrayAppendSlice => "Array.appendSlice"
  | .arrayReplicate => "Array.replicate"
  | .arrayAsSlice => "Array.asSlice"
  | .arraySlice => "Array.slice"
  | .arrayTrySlice => "Array.trySlice"
  | .sliceLen => "Slice.len"
  | .sliceGet => "Slice.get"
  | .sliceTryGet => "Slice.tryGet"
  | .sliceSub => "Slice.sub"
  | .sliceTrySub => "Slice.trySub"
  | .sliceToArray => "Slice.toArray"
  | .boxNew => "Box.new"
  | .boxUnbox => "Box.unbox"
  | .boxGet => "Box.get"
  | .arenaNew => "Arena.new"
  | .arenaAlloc => "Arena.alloc"
  | .arenaGet => "Arena.get"
  | .arenaTryGet => "Arena.tryGet"
  | .arenaNext => "Arena.next"
  | .arenaLen => "Arena.len"
  | .arenaIdIndex => "ArenaId.index"
  | .arenaIdCompare => "ArenaId.compare"
  | .slotMapNew => "SlotMap.new"
  | .slotMapInsert => "SlotMap.insert"
  | .slotMapGet => "SlotMap.get"
  | .slotMapNext => "SlotMap.next"
  | .slotMapSet => "SlotMap.set"
  | .slotMapUpdate => "SlotMap.update"
  | .slotMapRemove => "SlotMap.remove"
  | .slotMapLen => "SlotMap.len"
  | .slotMapDrain => "SlotMap.drain"
  | .slotIdCompare => "SlotId.compare"
  | .compactSlotMapNew => "CompactSlotMap.new"
  | .compactSlotMapInsert => "CompactSlotMap.insert"
  | .compactSlotMapGet => "CompactSlotMap.get"
  | .compactSlotMapNext => "CompactSlotMap.next"
  | .compactSlotMapSet => "CompactSlotMap.set"
  | .compactSlotMapUpdate => "CompactSlotMap.update"
  | .compactSlotMapRemove => "CompactSlotMap.remove"
  | .compactSlotMapLen => "CompactSlotMap.len"
  | .compactSlotMapDrain => "CompactSlotMap.drain"
  | .compactSlotIdCompare => "CompactSlotId.compare"
  | .secMapNew => "SecondaryMap.new"
  | .secMapSet => "SecondaryMap.set"
  | .secMapGet => "SecondaryMap.get"
  | .secMapRemove => "SecondaryMap.remove"
  | .secMapClear => "SecondaryMap.clear"
  | .secMapLen => "SecondaryMap.len"
  | .compactSecMapNew => "CompactSecondaryMap.new"
  | .compactSecMapSet => "CompactSecondaryMap.set"
  | .compactSecMapGet => "CompactSecondaryMap.get"
  | .compactSecMapRemove => "CompactSecondaryMap.remove"
  | .compactSecMapClear => "CompactSecondaryMap.clear"
  | .compactSecMapLen => "CompactSecondaryMap.len"
  | .gcArenaNew => "GcArena.new"
  | .gcArenaAlloc => "GcArena.alloc"
  | .gcArenaGet => "GcArena.get"
  | .gcArenaTryGet => "GcArena.tryGet"
  | .gcArenaSet => "GcArena.set"
  | .gcArenaLen => "GcArena.len"
  | .gcIdIndex => "GcId.index"
  | .gcIdCompare => "GcId.compare"
  | .gcArenaCompact => "GcArena.compact"
  | .ordCompare => "Ord.compare"
  | .hashHash => "Hash.hash"
  | .parJoin => "Par.join"
  | .parMap => "Par.map"
  | .consolePrint => "Console.print"
  | .consolePrintRaw => "Console.printRaw"
  | .consoleEprint => "Console.eprint"
  | .consoleEprintRaw => "Console.eprintRaw"
  | .consoleReadLine => "Console.readLine"
  | .consoleReadLineCancel => "Console.readLineCancel"
  | .fileOpenWrite => "File.openWrite"
  | .fileOpenAppend => "File.openAppend"
  | .fileOpenRead => "File.openRead"
  | .fileWrite => "File.write"
  | .fileWriteBytes => "File.writeBytes"
  | .fileReadAll => "File.readAll"
  | .fileReadBytes => "File.readBytes"
  | .fileClose => "File.close"
  | .fileExists => "File.exists"
  | .fileRemove => "File.remove"
  | .fileRename => "File.rename"
  | .fileSync => "File.sync"
  | .fileSize => "File.size"
  | .fileReadChunk => "File.readChunk"
  | .fileChmod => "File.chmod"
  | .fileLock => "File.lock"
  | .fileTryLock => "File.tryLock"
  | .fileUnlock => "File.unlock"
  | .fileIsDir => "File.isDir"
  | .fileStat => "File.stat"
  | .fileSeek => "File.seek"
  | .dirList => "Dir.list"
  | .dirCreateAll => "Dir.createAll"
  | .dirRemoveAll => "Dir.removeAll"
  | .dirCwd => "Dir.cwd"
  | .processArgs => "Process.args"
  | .processRun => "Process.run"
  | .processRunCancel => "Process.runCancel"
  | .processRunBytes => "Process.runBytes"
  | .processSpawn => "Process.spawn"
  | .processWriteStdin => "Process.writeStdin"
  | .processCloseStdin => "Process.closeStdin"
  | .processReadStdout => "Process.readStdout"
  | .processReadStderr => "Process.readStderr"
  | .processKill => "Process.kill"
  | .processWaitCancel => "Process.waitCancel"
  | .processClose => "Process.close"
  | .envGet => "Env.get"
  | .envAll => "Env.all"
  | .timeNowMs => "Time.nowMs"
  | .timeMonotonicMs => "Time.monotonicMs"
  | .timeMonotonicNs => "Time.monotonicNs"
  | .timeSleepMs => "Time.sleepMs"
  | .taskScope => "Task.scope"
  | .taskScopeWith => "Task.scopeWith"
  | .taskSpawn => "Task.spawn"
  | .chanNew => "Channel.new"
  | .chanCloneSender => "Channel.cloneSender"
  | .chanSend => "Channel.send"
  | .chanCloseSender => "Channel.closeSender"
  | .chanRecv => "Channel.recv"
  | .chanTryRecv => "Channel.tryRecv"
  | .chanRecvTimeout => "Channel.recvTimeout"
  | .chanSelect2 => "Channel.select2"
  | .chanSelect2Timeout => "Channel.select2Timeout"
  | .chanCloseReceiver => "Channel.closeReceiver"
  | .oneshotNew => "Oneshot.new"
  | .oneshotSend => "Oneshot.send"
  | .oneshotRecv => "Oneshot.recv"
  | .reqChanNew => "ReqChannel.new"
  | .reqChanCloneSender => "ReqChannel.cloneSender"
  | .reqChanCall => "ReqChannel.call"
  | .reqChanCloseSender => "ReqChannel.closeSender"
  | .reqChanAccept => "ReqChannel.accept"
  | .reqChanAcceptTimeout => "ReqChannel.acceptTimeout"
  | .reqChanCloseReceiver => "ReqChannel.closeReceiver"
  | .cancelNew => "Cancel.new"
  | .cancelCloneToken => "Cancel.cloneToken"
  | .cancelTrigger => "Cancel.trigger"
  | .cancelCloseTrigger => "Cancel.closeTrigger"
  | .cancelIsCancelled => "Cancel.isCancelled"
  | .cancelCloseToken => "Cancel.closeToken"
  | .trapCatchPure => "Trap.catchPure"
  | .crashSnapOpen => "CrashSnapshot.open"
  | .crashSnapCommit => "CrashSnapshot.commit"
  | .crashSnapClose => "CrashSnapshot.close"
  | .signalInstallInterrupt => "Signal.installInterrupt"
  | .signalWasInterrupted => "Signal.wasInterrupted"
  | .signalClearInterrupt => "Signal.clearInterrupt"
  | .osRandomBytes => "Os.randomBytes"

/-- Fail-closed type-parameter substitution in `HolExport` (`C3-S1-7`). -/
def substHolTyExport (fuel : Nat) (env : List (String × HolTy)) (t : HolTy) : Except String HolTy :=
  substHolTyChecked fuel env t

/-- Translate an `InferTy` to a lifetime-erased `HolTy` (fail-closed on fuel exhaustion). -/
def inferTyToHol (fuel : Nat) (s : Subst) (t : InferTy) : Except String HolTy :=
  match fuel with
  | 0 => .error "HOL export: type translation depth exceeded"
  | fuel' + 1 =>
    match applySubst s t with
    | .int => .ok .int
    | .int32 => .ok (.adt "Int32" [])
    | .uint32 => .ok (.adt "UInt32" [])
    | .uint64 => .ok (.adt "UInt64" [])
    | .byte => .ok .byte
    | .float => .ok .float
    | .float32 => .ok (.adt "Float32" [])
    | .vec2 => .ok (.adt "Vec2" [])
    | .vec3 => .ok (.adt "Vec3" [])
    | .vec4 => .ok (.adt "Vec4" [])
    | .bool => .ok .bool
    | .char => .ok .char
    | .string => .ok .string
    | .unit => .ok .unit
    | .console => .ok (.adt "Console" [])
    | .file => .ok (.adt "File" [])
    | .scope => .ok (.adt "Scope" [])
    | .array e | .slice _ e => do .ok (.array (<- inferTyToHol fuel' s e))
    | .strSlice _ => .ok .string
    | .box e => inferTyToHol fuel' s e -- Box is pure heap layout indirection; transparent in HOL!
    | .arena e => do .ok (.arena (<- inferTyToHol fuel' s e))
    | .arenaId e => do .ok (.adt "ArenaId" [<- inferTyToHol fuel' s e])
    | .slotMap e => do .ok (.adt "SlotMap" [<- inferTyToHol fuel' s e])
    | .slotId e => do .ok (.adt "SlotId" [<- inferTyToHol fuel' s e])
    | .compactSlotMap e => do .ok (.adt "CompactSlotMap" [<- inferTyToHol fuel' s e])
    | .compactSlotId e => do .ok (.adt "CompactSlotId" [<- inferTyToHol fuel' s e])
    | .secondaryMap k v => do .ok (.adt "SecondaryMap" [<- inferTyToHol fuel' s k, <- inferTyToHol fuel' s v])
    | .compactSecondaryMap k v => do .ok (.adt "CompactSecondaryMap" [<- inferTyToHol fuel' s k, <- inferTyToHol fuel' s v])
    | .gcArena e => do .ok (.adt "GcArena" [<- inferTyToHol fuel' s e])
    | .gcId e => do .ok (.adt "GcId" [<- inferTyToHol fuel' s e])
    | .sender e => do .ok (.adt "Sender" [<- inferTyToHol fuel' s e])
    | .receiver e => do .ok (.adt "Receiver" [<- inferTyToHol fuel' s e])
    | .reply e => do .ok (.adt "Reply" [<- inferTyToHol fuel' s e])
    | .awaiter e => do .ok (.adt "Awaiter" [<- inferTyToHol fuel' s e])
    | .reqSender q r => do .ok (.adt "ReqSender" [<- inferTyToHol fuel' s q, <- inferTyToHol fuel' s r])
    | .reqReceiver q r => do .ok (.adt "ReqReceiver" [<- inferTyToHol fuel' s q, <- inferTyToHol fuel' s r])
    | .borrow _ inner => inferTyToHol fuel' s inner -- Lifetimes erased completely!
    | .tuple es => do
      let hes <- es.mapM (inferTyToHol fuel' s)
      .ok (.tuple hes)
    | .con name _ args => do
      let hargs <- args.mapM (inferTyToHol fuel' s)
      .ok (.adt (holQualifiedName name) hargs)
    | .fn ps ret _ => do
      let r <- inferTyToHol fuel' s ret
      let hps <- ps.mapM (inferTyToHol fuel' s)
      .ok (hps.foldr (fun p acc => .arrow p acc) r)
    | .tVar id => .ok (.tvar s!"a{id}")

/-! `freeVarNamesChecked` is imported directly from `Xylem.Core.HolKernel` (fail-closed + scoped typing). -/

private def adtInfoToHol (adt : AdtInfo) : Except String HolAdtDef := do
  let tvNames := adt.typeParams.map (fun id => s!"a{id}")
  let ctors <- adt.ctors.mapM fun ci => do
    let fts <- ci.fieldTys.mapM (inferTyToHol 64 [])
    .ok ({ name := ci.name, fieldTys := fts } : HolCtorDef)
  .ok { name := holQualifiedName adt.name, typeParams := tvNames, ctors := ctors }

private def recordInfoToHol (r : RecordInfo) : Except String HolAdtDef := do
  let tvNames := r.typeParams.map (fun id => s!"a{id}")
  let fts <- r.fields.mapM (fun (_, fty) => inferTyToHol 64 [] fty)
  let ctor : HolCtorDef := { name := r.displayName, fieldTys := fts }
  .ok { name := holQualifiedName r.name, typeParams := tvNames, ctors := [ctor], recordFields := r.fields.map Prod.fst }

def dropShadowed (names : List String) (env : List (String × HolTerm)) : List (String × HolTerm) :=
  env.filter (fun (k, _) => !names.contains k)

def freshBinder (base : String) (used : List String) : String :=
  let rec go (fuel : Nat) (idx : Nat) : String :=
    match fuel with
    | 0 => s!"{base}_{idx}"
    | fuel' + 1 =>
      let cand := if idx == 0 then base else s!"{base}_{idx}"
      if used.contains cand then go fuel' (idx + 1) else cand
  go (used.length + 4) 0

def paramTypeHypsFor (ps : List (String × HolTy)) : List HolTerm :=
  ps.flatMap fun (pn, pt) =>
    match pt with
    | .int => [HolTerm.inI64 (.var pn .int)]
    | .float => [HolTerm.isFinite (.var pn .float)]
    | .byte => [HolTerm.inByte (.var pn .byte)]
    | _ => numberParamHyps (.var pn pt) pt

/-- Entry-parameter length bounds (`0 <= len <= i64Max`) for runtime-existing `Array`/`String`
    function & lambda parameters ONLY (NOT applied to `case` destructuring so unbounded mathematical
    `Array.push` axioms stay 100% consistent and cannot derive `False` when `Array.length xs = i64Max`). -/
def entryParamTypeHypsFor (ps : List (String × HolTy)) : List HolTerm :=
  ps.flatMap fun (pn, pt) =>
    match pt with
    | .int => [HolTerm.inI64 (.var pn .int)]
    | .float => [HolTerm.isFinite (.var pn .float)]
    | .byte => [HolTerm.inByte (.var pn .byte)]
    | .array ety =>
      let lenT := HolTerm.arrLen ety (.var pn (.array ety))
      [HolTerm.and (.le (.intLit 0) lenT) (.le lenT (.intLit i64Max))]
    | .string =>
      let lenT := HolTerm.app (.const "String.length" (.arrow .string .int)) (.var pn .string)
      [HolTerm.and (.le (.intLit 0) lenT) (.le lenT (.intLit i64Max))]
    | _ => numberParamHyps (.var pn pt) pt

/-- Resolve the HOL constant name for a function `canonName`:
    - Local functions use `f.displayName`; a lifted loop is `function.label` (lowercase first,
      unlike module-qualified imports).
    - Imported functions preserve their injective module qualification (`$ → .`, e.g. `ModA.foo`),
      so imported functions NEVER collide with same-named local or sibling-module functions (`C3-S1-2`)! -/
private def findFnDisplay (tm : TModule) (canonName : String) : String :=
  match tm.functions.find? (fun f => f.name == canonName) with
  | some f => f.displayName
  | none => holQualifiedName canonName

private def findAdtByHolName (tm : TModule) (name : String) : Option AdtInfo :=
  tm.adts.find? (fun a => !a.isOpaqueExternal && holQualifiedName a.name == name)

private def findVisibleRecord (tm : TModule) (name : String) : Option RecordInfo :=
  tm.records.find? (fun r => !r.isOpaqueExternal && r.name == name)

private def collectConNamesInTy (fuel : Nat) (s : Subst) (t : InferTy) (acc : List String) : List String :=
  match fuel with
  | 0 => acc
  | fuel' + 1 =>
    match applySubst s t with
    | .con n _ args =>
      let acc1 := if acc.contains n then acc else acc ++ [n]
      args.foldl (fun a arg => collectConNamesInTy fuel' s arg a) acc1
    | .borrow _ inner | .slice _ inner | .array inner | .box inner | .arena inner | .arenaId inner
    | .slotMap inner | .slotId inner | .compactSlotMap inner | .compactSlotId inner
    | .gcArena inner | .gcId inner | .sender inner | .receiver inner | .reply inner | .awaiter inner =>
      collectConNamesInTy fuel' s inner acc
    | .reqSender q r | .reqReceiver q r | .secondaryMap q r | .compactSecondaryMap q r =>
      collectConNamesInTy fuel' s r (collectConNamesInTy fuel' s q acc)
    | .tuple es => es.foldl (fun a e => collectConNamesInTy fuel' s e a) acc
    | .fn ps r _ =>
      let acc1 := ps.foldl (fun a p => collectConNamesInTy fuel' s p a) acc
      collectConNamesInTy fuel' s r acc1
    | _ => acc

private def collectConNamesInTExpr (fuel : Nat) (s : Subst) (e : TExpr) (acc : List String) : List String :=
  match fuel with
  | 0 => acc
  | fuel' + 1 =>
    match e with
    | .localVar _ ty _ | .topRef _ _ ty _ | .foreignRef _ _ ty _ | .builtinRef _ _ ty _
    | .derivedCompareRef _ _ ty _ | .derivedDebugRef _ _ ty _ =>
      collectConNamesInTy 64 s ty acc
    | .ctorVal _ _ _ args ty _ | .tupleLit args ty _ =>
      let acc1 := collectConNamesInTy 64 s ty acc
      args.foldl (fun a x => collectConNamesInTExpr fuel' s x a) acc1
    | .arrayLit args elemTy ty _ =>
      let acc1 := collectConNamesInTy 64 s ty (collectConNamesInTy 64 s elemTy acc)
      args.foldl (fun a x => collectConNamesInTExpr fuel' s x a) acc1
    | .recordLit _ _ fs ty _ =>
      let acc1 := collectConNamesInTy 64 s ty acc
      fs.foldl (fun a (_, x) => collectConNamesInTExpr fuel' s x a) acc1
    | .fieldAccess t _ _ _ _ _ ty _ | .borrow t ty _ | .copyExpr t _ ty _ | .unary _ t ty _ =>
      collectConNamesInTExpr fuel' s t (collectConNamesInTy 64 s ty acc)
    | .recordUpdate b _ _ us ty _ =>
      let acc1 := collectConNamesInTExpr fuel' s b (collectConNamesInTy 64 s ty acc)
      us.foldl (fun a (_, x) => collectConNamesInTExpr fuel' s x a) acc1
    | .lambda ps body ty _ =>
      let acc1 := ps.foldl (fun a (_, pty) => collectConNamesInTy 64 s pty a) (collectConNamesInTy 64 s ty acc)
      collectConNamesInTExpr fuel' s body acc1
    | .call callee args retTy _ =>
      let acc1 := collectConNamesInTExpr fuel' s callee (collectConNamesInTy 64 s retTy acc)
      args.foldl (fun a x => collectConNamesInTExpr fuel' s x a) acc1
    | .binary _ l r opTy resTy _ =>
      let acc1 := collectConNamesInTy 64 s resTy (collectConNamesInTy 64 s opTy acc)
      collectConNamesInTExpr fuel' s r (collectConNamesInTExpr fuel' s l acc1)
    | .letIn bs body ty _ =>
      let acc1 := bs.foldl (fun a b => collectConNamesInTExpr fuel' s b.rhs (collectConNamesInTy 64 s b.patTy a)) (collectConNamesInTy 64 s ty acc)
      collectConNamesInTExpr fuel' s body acc1
    | .caseOf scrut sTy _ arms ty _ =>
      let acc1 := collectConNamesInTExpr fuel' s scrut (collectConNamesInTy 64 s ty (collectConNamesInTy 64 s sTy acc))
      arms.foldl (fun a arm =>
        match arm.body with
        | some b => collectConNamesInTExpr fuel' s b a
        | none =>
          arm.guards.foldl (fun ag g =>
            let ag1 := match g.cond with | some c => collectConNamesInTExpr fuel' s c ag | none => ag
            collectConNamesInTExpr fuel' s g.body ag1) a) acc1
    | .caseGuards gs ty _ =>
      let acc1 := collectConNamesInTy 64 s ty acc
      gs.foldl (fun a g =>
        let a1 := match g.cond with | some c => collectConNamesInTExpr fuel' s c a | none => a
        collectConNamesInTExpr fuel' s g.body a1) acc1
    | _ => acc

private def collectReferencedConNames (tm : TModule) (visibleAdts : List AdtInfo) (visibleRecs : List RecordInfo) : List String :=
  let acc0 := visibleAdts.foldl (fun acc a =>
    a.ctors.foldl (fun accC c => c.fieldTys.foldl (fun accF ft => collectConNamesInTy 64 [] ft accF) accC) acc) []
  let acc1 := visibleRecs.foldl (fun acc r =>
    r.fields.foldl (fun accF (_, ft) => collectConNamesInTy 64 [] ft accF) acc) acc0
  tm.functions.foldl (fun acc f =>
    let a1 := f.params.foldl (fun a (_, pty) => collectConNamesInTy 64 tm.subst pty a) acc
    let a2 := collectConNamesInTy 64 tm.subst f.retTy a1
    let a3 := match f.decreases with | some d => collectConNamesInTExpr 256 tm.subst d a2 | none => a2
    collectConNamesInTExpr 256 tm.subst f.body a3) acc1

private def hasDupStrings (xs : List String) : Bool :=
  let rec go (seen : List String) : List String -> Bool
    | [] => false
    | x :: rest => if seen.contains x then true else go (x :: seen) rest
  go [] xs

private def tpatTy : TPat -> InferTy
  | .wild ty _ | .var _ ty _ | .tuple _ ty _ | .ctor _ _ _ _ ty _ | .record _ _ _ _ ty _ => ty
  | .boolLit _ _ => .bool
  | .intLit _ _ => .int
  | .fixedIntLit .i64 _ _ => .int
  | .fixedIntLit .i32 _ _ => .int32
  | .fixedIntLit .u32 _ _ => .uint32
  | .fixedIntLit .u64 _ _ => .uint64
  | .fixedIntLit .u8 _ _ => .byte
  | .charLit _ _ => .char
  | .unitLit _ => .unit

/-- Collect all variable names bound anywhere in an irrefutable pattern (for initial `used` sets). -/
private def collectFlatPatVarNames (p : TPat) : List String :=
  let rec go (fuel : Nat) (pat : TPat) : List String :=
    match fuel with
    | 0 => []
    | fuel' + 1 =>
      match pat with
      | .var vn _ _ => [vn]
      | .tuple subPats _ _ =>
        subPats.foldl (fun acc sp => acc ++ go fuel' sp) []
      | .record _ _ fieldPats _ _ _ =>
        fieldPats.foldl (fun acc (_, _, sp) => acc ++ go fuel' sp) []
      | _ => []
  go 32 p

private def extractTupleSubPats (s : Subst) (subPats : List TPat) :
    Except String (List (TPat × HolTy)) :=
  subPats.mapM fun sp => do
    let hty <- inferTyToHol 64 s (tpatTy sp)
    .ok (sp, hty)

/-- `$Vec3`, the target of `v.x`, as a record of its components. -/
private def vectorRecordInfo? (recName : String) : Option RecordInfo :=
  (vecDim? recName).map fun dim =>
    { name := s!"Vec{dim}", displayName := s!"Vec{dim}", isLinear := false, lifetimeParams := [], typeParams := []
    , fields := (vecComponentNames dim).map (·, .float32), hasEq := true, hasOrd := false }

private def instantiateRecordFieldsHol (tm : TModule) (recName : String) (recArgs : List InferTy) :
    Except String (RecordInfo × List (String × HolTy)) := do
  let rinfo <-
    match (vectorRecordInfo? recName).orElse fun _ => findVisibleRecord tm recName with
    | some r => .ok r
    | none => .error s!"HOL export: unknown record `{stripCanonPrefix recName}`"
  if recArgs.length != rinfo.typeParams.length then
    .error s!"HOL export: record `{rinfo.displayName}` type-argument arity mismatch"
  else do
    let hRecArgs <- recArgs.mapM (inferTyToHol 64 tm.subst)
    let tyMap := (rinfo.typeParams.map (fun id => s!"a{id}")).zip hRecArgs
    let fields <- rinfo.fields.mapM fun (fname, fty) => do
      let rawTy <- inferTyToHol 64 [] fty
      let instTy <- substHolTyExport 64 tyMap rawTy
      .ok (fname, instTy)
    .ok (rinfo, fields)

private def allocFreshFieldBinders (fields : List (String × HolTy)) (used : List String) :
    List (String × HolTy) × List String :=
  ((List.range fields.length).zip fields).foldl
    (fun (acc : List (String × HolTy) × List String) (idx, (_, fty)) =>
      let (bs, curUsed) := acc
      let bn := freshBinder s!"_rf{idx}" curUsed
      (bs ++ [(bn, fty)], bn :: curUsed))
    ([], used)

private def applyRecordUpdateStepsHol (tm : TModule) (acc : HolTerm) (accTy : HolTy)
    (steps : List ResolvedFieldStep) (vH : HolTerm) (used : List String) : Except String HolTerm :=
  match steps with
  | [] => .ok vH
  | step :: rest => do
    let (rinfo, instFields) <- instantiateRecordFieldsHol tm step.recName step.recArgs
    let (binders, nextUsed) := allocFreshFieldBinders instFields used
    match binders[step.fieldIdx]? with
    | none => .error s!"HOL export: field index {step.fieldIdx} out of bounds for record `{rinfo.displayName}`"
    | some (selName, selTy) => do
      let updatedField <- applyRecordUpdateStepsHol tm (.var selName selTy) selTy rest vH nextUsed
      let ctorArgs :=
        ((List.range binders.length).zip binders).map fun (idx, (bn, fty)) =>
          if idx == step.fieldIdx then updatedField else .var bn fty
      .ok (.matchCtor acc (holQualifiedName rinfo.name)
        [(rinfo.displayName, binders, .ctorApp (holQualifiedName rinfo.name) rinfo.displayName ctorArgs accTy)]
        accTy)

private def extractRecordSubPats (tm : TModule) (tname : String) (recArgs : List InferTy)
    (fieldPats : List (String × Nat × TPat)) :
    Except String (RecordInfo × List (TPat × HolTy)) := do
  let rinfo <-
    match findVisibleRecord tm tname with
    | some r => .ok r
    | none => .error s!"HOL export: unknown record `{stripCanonPrefix tname}` in pattern"
  if recArgs.length != rinfo.typeParams.length then
    .error s!"HOL export: record `{rinfo.displayName}` type-argument arity mismatch"
  else do
    let hRecArgs <- recArgs.mapM (inferTyToHol 64 tm.subst)
    let tyMap := (rinfo.typeParams.map (fun id => s!"a{id}")).zip hRecArgs
    let entries <- rinfo.fields.mapM fun (fname, fty) => do
      let rawTy <- inferTyToHol 64 [] fty
      let instTy <- substHolTyExport 64 tyMap rawTy
      match fieldPats.find? (fun (fn, _, _) => fn == fname) with
      | none => .ok (.wild fty (Span.point { offset := 0, line := 1, col := 1 }), instTy)
      | some (_, _, sp) => .ok (sp, instTy)
    .ok (rinfo, entries)

/-- Recursively bind irrefutable sub-patterns (`.var`, `.wild`, `.unitLit`, `.tuple`, `.record`)
    for HOL term export, emitting nested `.matchCtor` wrappers for nested tuple/record destructuring
    and failing closed on nested refutable ADT/literal patterns. -/
private def bindIrrefSubPatsHol (fuel : Nat) (tm : TModule) (entries : List (TPat × HolTy))
    (resTy : HolTy) (env : List (String × HolTerm)) (used : List String) :
    Except String (List (String × HolTy) × (HolTerm -> HolTerm) × List (String × HolTerm) × List String) :=
  match fuel with
  | 0 => .error "HOL export: nested irrefutable pattern depth exceeded"
  | fuel' + 1 =>
    entries.foldlM
      (fun (acc : List (String × HolTy) × (HolTerm -> HolTerm) × List (String × HolTerm) × List String) (sp, hty) => do
        let (ps, wrapAcc, curEnv, curUsed) := acc
        match sp with
        | .var vn _ _ =>
          let hn := freshBinder vn curUsed
          let nextEnv := (vn, .var hn hty) :: dropShadowed [vn] curEnv
          .ok (ps ++ [(hn, hty)], wrapAcc, nextEnv, hn :: curUsed)
        | .wild _ _ | .unitLit _ =>
          let hn := freshBinder "_w" curUsed
          .ok (ps ++ [(hn, hty)], wrapAcc, curEnv, hn :: curUsed)
        | .tuple subPats _ _ => do
          let subEntries <-
            match hty with
            | .tuple ets =>
              if ets.length == subPats.length then .ok (subPats.zip ets)
              else extractTupleSubPats tm.subst subPats
            | _ => extractTupleSubPats tm.subst subPats
          let pn := freshBinder "_t" curUsed
          let (innerPs, innerWrap, nextEnv, nextUsed) <-
            bindIrrefSubPatsHol fuel' tm subEntries resTy curEnv (pn :: curUsed)
          let nextWrap : HolTerm -> HolTerm := fun inner =>
            let bodyTy := match holTermTy? 1024 inner with | some t => t | none => resTy
            wrapAcc (.matchCtor (.var pn hty) "_Tuple" [("_Tuple", innerPs, innerWrap inner)] bodyTy)
          .ok (ps ++ [(pn, hty)], nextWrap, nextEnv, nextUsed)
        | .record tname rargs fieldPats _ _ _ => do
          let (rinfo, subEntries) <- extractRecordSubPats tm tname rargs fieldPats
          let pn := freshBinder "_r" curUsed
          let (innerPs, innerWrap, nextEnv, nextUsed) <-
            bindIrrefSubPatsHol fuel' tm subEntries resTy curEnv (pn :: curUsed)
          let nextWrap : HolTerm -> HolTerm := fun inner =>
            let bodyTy := match holTermTy? 1024 inner with | some t => t | none => resTy
            wrapAcc (.matchCtor (.var pn hty) (holQualifiedName rinfo.name) [(rinfo.displayName, innerPs, innerWrap inner)] bodyTy)
          .ok (ps ++ [(pn, hty)], nextWrap, nextEnv, nextUsed)
        | _ => .error "HOL export: nested sub-patterns are not supported in verified HOL export")
      ([], id, env, used)

/-- Recursively bind irrefutable sub-patterns for VC generation, recording nested binders and
    equality/type hypotheses while failing closed on nested refutable ADT/literal patterns. -/
private def bindIrrefSubPatsVC (logical : Bool) (fuel : Nat) (tm : TModule) (entries : List (TPat × HolTy))
    (env : List (String × HolTerm)) (used : List String) :
    Except String (List (String × HolTy) × List (String × HolTy) × List HolTerm × List (String × HolTerm) × List String) :=
  match fuel with
  | 0 => .error "HOL VC generation: nested irrefutable pattern depth exceeded"
  | fuel' + 1 =>
    entries.foldlM
      (fun (acc : List (String × HolTy) × List (String × HolTy) × List HolTerm × List (String × HolTerm) × List String) (sp, hty) => do
        let (ps, extraAcc, hypsAcc, curEnv, curUsed) := acc
        match sp with
        | .var vn _ _ =>
          let hn := freshBinder vn curUsed
          let nextEnv := (vn, .var hn hty) :: dropShadowed [vn] curEnv
          .ok (ps ++ [(hn, hty)], extraAcc, hypsAcc, nextEnv, hn :: curUsed)
        | .wild _ _ | .unitLit _ =>
          let hn := freshBinder "_w" curUsed
          .ok (ps ++ [(hn, hty)], extraAcc, hypsAcc, curEnv, hn :: curUsed)
        | .tuple subPats _ _ => do
          let subEntries <-
            match hty with
            | .tuple ets =>
              if ets.length == subPats.length then .ok (subPats.zip ets)
              else extractTupleSubPats tm.subst subPats
            | _ => extractTupleSubPats tm.subst subPats
          let pn := freshBinder "_t" curUsed
          let (innerPs, innerExtra, innerHyps, nextEnv, nextUsed) <-
            bindIrrefSubPatsVC logical fuel' tm subEntries curEnv (pn :: curUsed)
          let eqHyp := HolTerm.eq (.var pn hty) (.ctorApp "_Tuple" "_Tuple" (innerPs.map (fun (n, t) => .var n t)) hty)
          .ok (ps ++ [(pn, hty)], extraAcc ++ innerPs ++ innerExtra,
            hypsAcc ++ (if logical then [] else paramTypeHypsFor innerPs) ++ [eqHyp] ++ innerHyps, nextEnv, nextUsed)
        | .record tname rargs fieldPats _ _ _ => do
          let (rinfo, subEntries) <- extractRecordSubPats tm tname rargs fieldPats
          let pn := freshBinder "_r" curUsed
          let (innerPs, innerExtra, innerHyps, nextEnv, nextUsed) <-
            bindIrrefSubPatsVC logical fuel' tm subEntries curEnv (pn :: curUsed)
          let eqHyp := HolTerm.eq (.var pn hty) (.ctorApp (holQualifiedName rinfo.name) rinfo.displayName (innerPs.map (fun (n, t) => .var n t)) hty)
          .ok (ps ++ [(pn, hty)], extraAcc ++ innerPs ++ innerExtra,
            hypsAcc ++ (if logical then [] else paramTypeHypsFor innerPs) ++ [eqHyp] ++ innerHyps, nextEnv, nextUsed)
        | _ => .error "HOL export: nested sub-patterns are not supported in verified HOL export")
      ([], [], [], env, used)

/-- Allocate non-colliding HOL binder pairs `(holName, holTy)` and updated `env` for a flat
    pattern list `(Option surfaceName × HolTy)`, shadowing all bound surface names out of `env`
    and alpha-renaming any binder that collides with `avoid`. -/
private def allocFlatBinders (entries : List (Option String × HolTy))
    (env : List (String × HolTerm)) (avoid : List String) :
    List (String × HolTy) × List (String × HolTerm) × List String :=
  entries.foldl
    (fun (acc : List (String × HolTy) × List (String × HolTerm) × List String) entry =>
      let (ps, curEnv, used) := acc
      match entry with
      | (some vn, hty) =>
        let hn := freshBinder vn used
        let nextEnv := (vn, .var hn hty) :: dropShadowed [vn] curEnv
        (ps ++ [(hn, hty)], nextEnv, hn :: used)
      | (none, hty) =>
        let hn := freshBinder "_w" used
        (ps ++ [(hn, hty)], curEnv, hn :: used))
    ([], env, avoid)

/-- Validate that a guard list ends in `otherwise` (`cond = none`) and has no earlier `otherwise`. -/
def checkGuardsExhaustive (gs : List TGuardBranch) : Except String Unit :=
  match gs.reverse with
  | [] => .error "HOL export: empty guard block"
  | last :: earlier =>
    match last.cond with
    | some _ => .error "HOL export: guard block must terminate with `otherwise`"
    | none =>
      if earlier.any (fun g => g.cond.isNone) then
        .error "HOL export: `otherwise` guard may only appear as the final guard"
      else .ok ()

/-- True iff `p` is an irrefutable pattern (`.var`, `.wild`, `.unitLit`, or nested `.tuple`/`.record`). -/
private def isIrrefPat (fuel : Nat) (p : TPat) : Bool :=
  match fuel with
  | 0 => false
  | fuel' + 1 =>
    match p with
    | .var _ _ _ | .wild _ _ | .unitLit _ => true
    | .tuple ps _ _ => ps.all (isIrrefPat fuel')
    | .record _ _ fs _ _ _ => fs.all (fun (_, _, sp) => isIrrefPat fuel' sp)
    | _ => false

/-- Group ADT `case` arms by outer constructor name (preserving order within each constructor
    for nested refutable sub-patterns like `Err EmptyLine -> ...; Err _ -> ...`), plus an optional
    trailing `.wild`/`.var` catch-all arm. Rejects misplaced non-ctor arms. -/
private def groupAdtCaseArms (adtName : String) (arms : List TCaseArm) :
    Except String (List (String × List (List TPat × TCaseArm)) × Option TCaseArm) :=
  let addCtorArm (cname : String) (subPats : List TPat) (arm : TCaseArm)
      (acc : List (String × List (List TPat × TCaseArm))) :
      List (String × List (List TPat × TCaseArm)) :=
    if acc.any (fun (cn, _) => cn == cname) then
      acc.map fun (cn, grp) => if cn == cname then (cn, grp ++ [(subPats, arm)]) else (cn, grp)
    else
      acc ++ [(cname, [(subPats, arm)])]
  let rec go (rem : List TCaseArm) (ctorsAcc : List (String × List (List TPat × TCaseArm))) :
      Except String (List (String × List (List TPat × TCaseArm)) × Option TCaseArm) :=
    match rem with
    | [] => .ok (ctorsAcc, none)
    | [last] =>
      match last.pat with
      | .ctor cname _ _ subPats _ _ => .ok (addCtorArm cname subPats last ctorsAcc, none)
      | .wild _ _ | .var _ _ _ => .ok (ctorsAcc, some last)
      | _ => .error s!"HOL export: unsupported pattern in ADT `case` on `{adtName}`"
    | arm :: rest =>
      match arm.pat with
      | .ctor cname _ _ subPats _ _ => go rest (addCtorArm cname subPats arm ctorsAcc)
      | _ =>
        .error s!"HOL export: non-constructor pattern before final arm in ADT `case` on `{adtName}`"
  go arms []

/-- Build a synthesized inner `TExpr.caseOf` for a constructor arm group that contains a single
    refutable sub-pattern column (`Err EmptyLine -> ...; Err _ -> ...`, `Just (Just x) -> ...; _ -> ...`).
    Fails closed on duplicate irrefutable arms or multi-column refutable patterns. -/
private def buildNestedSingleColCase (cdefName : String) (instFieldTys : List HolTy)
    (ctorGroup : List (List TPat × TCaseArm)) (catchAll? : Option TCaseArm)
    (hps : List (String × HolTy)) (resTy : InferTy) (sp : Span) :
    Except String TExpr := do
  let k := instFieldTys.length
  if ctorGroup.any (fun (ps, _) => ps.length != k) then
    .error s!"HOL export: arity mismatch on constructor `{cdefName}`"
  else
    let refCols := (List.range k).filter fun idx =>
      ctorGroup.any fun (ps, _) =>
        match ps[idx]? with
        | some p => !isIrrefPat 32 p
        | none => false
    match refCols with
    | [] => .error s!"HOL export: duplicate constructor arm `{cdefName}` in `case`"
    | [refIdx] =>
      match hps[refIdx]?, ctorGroup.head? with
      | some (refVar, _), some (firstPats, _) =>
        match firstPats[refIdx]? with
        | none => .error s!"HOL export: internal column index out of bounds on `{cdefName}`"
        | some firstRefPat =>
          let refInferTy := tpatTy firstRefPat
          let innerArms0 <- ctorGroup.mapM fun (subPats, arm) =>
            match subPats[refIdx]? with
            | none => .error s!"HOL export: internal column index out of bounds on `{cdefName}`"
            | some refPat =>
              let otherBinds : List TLetBind :=
                ((List.range k).zip (subPats.zip hps)).filterMap fun (idx, (p, (hn, _))) =>
                  if idx == refIdx then none
                  else
                    match p with
                    | .wild _ _ | .unitLit _ => none
                    | _ =>
                      let pt := tpatTy p
                      some { pat := p, patTy := pt, rhs := .localVar hn pt sp }
              let wrappedArm : TCaseArm :=
                if otherBinds.isEmpty then { arm with pat := refPat }
                else
                  let innerBody :=
                    match arm.body with
                    | some b => b
                    | none => .caseGuards arm.guards resTy sp
                  { pat := refPat, guards := [], body := some (.letIn otherBinds innerBody resTy sp) }
              .ok wrappedArm
          let lastIsCatchAll :=
            match innerArms0.reverse with
            | last :: _ =>
              match last.pat with
              | .wild _ _ | .var _ _ _ => true
              | _ => false
            | [] => false
          let innerArms :=
            if lastIsCatchAll then innerArms0
            else
              match catchAll? with
              | some defArm => innerArms0 ++ [{ defArm with pat := .wild refInferTy sp }]
              | none => innerArms0
          .ok (.caseOf (.localVar refVar refInferTy sp) refInferTy false innerArms resTy sp)
      | _, _ => .error s!"HOL export: empty constructor arm group for `{cdefName}`"
    | _ => .error "HOL export: multi-column nested refutable sub-patterns are not supported in verified HOL export"

/-- Every variable name bound anywhere in a pattern, including below constructors. -/
private def allPatVarNames (fuel : Nat) (p : TPat) : List String :=
  match fuel with
  | 0 => []
  | fuel' + 1 =>
    match p with
    | .var vn _ _ => [vn]
    | .tuple ps _ _ | .ctor _ _ _ ps _ _ => ps.flatMap (allPatVarNames fuel')
    | .record _ _ fs _ _ _ => fs.flatMap (fun (_, _, sp) => allPatVarNames fuel' sp)
    | .wild _ _ | .boolLit _ _ | .intLit _ _ | .fixedIntLit _ _ _ | .charLit _ _ | .unitLit _ => []

/-- One arm of a multi-arm tuple `case` while it is being compiled column by column: the patterns
    still to test, the bindings already decided, and the original arm. -/
private structure TupleRow where
  pats : List TPat
  binds : List TLetBind := []
  arm : TCaseArm

/-- A value being matched: the synthesized variable holding it and its type. -/
private abbrev TupleCol := String × InferTy

private def stripOuterBorrows (fuel : Nat) (t : InferTy) : InferTy :=
  match fuel, t with
  | fuel' + 1, .borrow _ inner => stripOuterBorrows fuel' inner
  | _, _ => t

private def sameLitPat (a b : TPat) : Bool :=
  match a, b with
  | .boolLit x _, .boolLit y _ => x == y
  | .intLit x _, .intLit y _ => x == y
  | .fixedIntLit w x _, .fixedIntLit w' y _ => w == w' && x == y
  | .charLit x _, .charLit y _ => x == y
  | _, _ => false

/-- Compile rows of patterns over `cols` into nested single-column `case` expressions with
    first-match semantics. Every emitted `case` tests one variable against flat patterns, which
    `texprToHol` and `collectExprVCs` translate directly; missing constructors or literals are
    therefore still rejected there. `avoid` holds every name a synthesized variable must not reuse. -/
private def compileTupleRows (fuel : Nat) (cols : List TupleCol) (rows : List TupleRow)
    (avoid : List String) (resTy : InferTy) (sp : Span) : Except String TExpr :=
  match fuel with
  | 0 => .error "HOL export: tuple `case` pattern depth exceeded"
  | fuel' + 1 =>
    match rows with
    | [] => .error "HOL export: non-exhaustive tuple `case`"
    | first :: _ =>
      let colVar (c : TupleCol) : TExpr := .localVar c.1 c.2 sp
      let bindTo (c : TupleCol) (p : TPat) : List TLetBind :=
        match p with
        | .wild _ _ | .unitLit _ => []
        | _ => [{ pat := p, patTy := c.2, rhs := colVar c }]
      match (List.range cols.length).find? (fun i => first.pats[i]?.any (fun p => !isIrrefPat 32 p)) with
      | none =>
        -- The first remaining arm matches unconditionally: bind its variables and use its body.
        let body := match first.arm.body with | some b => b | none => .caseGuards first.arm.guards resTy sp
        let binds := first.binds ++ (cols.zip first.pats).flatMap (fun (c, p) => bindTo c p)
        .ok (if binds.isEmpty then body else .letIn binds body resTy sp)
      | some i =>
        match cols[i]?, first.pats[i]? with
        | some col, some headPat =>
          let restCols := cols.eraseIdx i
          let isCatchAll (p : TPat) : Bool := match p with | .wild _ _ | .var _ _ _ => true | _ => false
          -- Rows that can still match once column `i` is known: `expand` gives the sub-patterns of a
          -- row testing the same head, and catch-all rows stay, binding the whole column.
          let specialize (arity : Nat) (tys : List InferTy) (expand : TPat -> Option (List TPat)) : List TupleRow :=
            rows.filterMap fun row =>
              match row.pats[i]? with
              | none => none
              | some p =>
                let others := row.pats.eraseIdx i
                if isCatchAll p then
                  some { row with pats := (tys.take arity).map (fun t => .wild t sp) ++ others, binds := row.binds ++ bindTo col p }
                else (expand p).map (fun subs => { row with pats := subs ++ others })
          let freshCols (tys : List InferTy) : List TupleCol × List String :=
            tys.foldl (fun (acc : List TupleCol × List String) t =>
              let n := freshBinder "_tc" acc.2
              (acc.1 ++ [(n, t)], n :: acc.2)) ([], avoid)
          let defaultRows := specialize 0 [] (fun _ => none)
          let mkArm (p : TPat) (b : TExpr) : TCaseArm := { pat := p, guards := [], body := some b }
          let defaultArm : Except String (List TCaseArm) :=
            if defaultRows.isEmpty then .ok []
            else do .ok [mkArm (.wild col.2 sp) (<- compileTupleRows fuel' restCols defaultRows avoid resTy sp)]
          let mkCase (arms : List TCaseArm) : TExpr := .caseOf (colVar col) col.2 false arms resTy sp
          match headPat with
          | .tuple subPats ty _ => do
            let tys := subPats.map tpatTy
            let (newCols, avoid') := freshCols tys
            let inner := specialize tys.length tys (fun p => match p with | .tuple ps _ _ => some ps | _ => none)
            let b <- compileTupleRows fuel' (newCols ++ restCols) inner avoid' resTy sp
            .ok (mkCase [mkArm (.tuple (newCols.map (fun (n, t) => .var n t sp)) ty sp) b])
          | .ctor _ _ _ _ _ _ => do
            -- One representative pattern per constructor tested in this column, in source order.
            let heads := rows.foldl (fun (acc : List (String × TPat)) row =>
              match row.pats[i]? with
              | some p =>
                match p with
                | .ctor cn _ _ _ _ _ => if acc.any (fun (n, _) => n == cn) then acc else acc ++ [(cn, p)]
                | _ => acc
              | none => acc) []
            let arms <- heads.mapM fun (cname, p) =>
              match p with
              | .ctor _ tyName tyArgs subPats ty _ => do
                let tys := subPats.map tpatTy
                let (newCols, avoid') := freshCols tys
                let inner := specialize tys.length tys
                  (fun q => match q with | .ctor cn _ _ ps _ _ => if cn == cname then some ps else none | _ => none)
                let b <- compileTupleRows fuel' (newCols ++ restCols) inner avoid' resTy sp
                .ok (mkArm (.ctor cname tyName tyArgs (newCols.map (fun (n, t) => .var n t sp)) ty sp) b)
              | _ => .error "HOL export: internal tuple `case` constructor mismatch"
            .ok (mkCase (arms ++ (<- defaultArm)))
          | .boolLit _ _ | .intLit _ _ | .fixedIntLit _ _ _ | .charLit _ _ => do
            let heads := rows.foldl (fun (acc : List TPat) row =>
              match row.pats[i]? with
              | some p => if isCatchAll p || acc.any (sameLitPat p) then acc else acc ++ [p]
              | none => acc) []
            let arms <- heads.mapM fun p => do
              let inner := specialize 0 [] (fun q => if sameLitPat p q then some [] else none)
              .ok (mkArm p (<- compileTupleRows fuel' restCols inner avoid resTy sp))
            let coversBool := match headPat with | .boolLit _ _ => heads.length == 2 | _ => false
            if coversBool then .ok (mkCase arms)
            else do .ok (mkCase (arms ++ (<- defaultArm)))
          | _ => .error "HOL export: refutable record patterns inside a tuple `case` are not supported in verified HOL export"
        | _, _ => .error "HOL export: tuple `case` pattern arity mismatch"

/-- Rewrite a multi-arm `case` on a tuple (`case (x, y) | (Just a, Just b) -> ... | _ -> ...`) into one
    irrefutable tuple destructuring around nested single-column cases. Returns `none` for any other
    `case`. Definition export and VC generation both translate the result, so they cannot disagree. -/
private def desugarTupleCase? (s : Subst) (inScope : List String) (scrut : TExpr) (scrutTy : InferTy)
    (arms : List TCaseArm) (resTy : InferTy) (sp : Span) : Except String (Option TExpr) :=
  match arms with
  | [] | [_] => .ok none
  | _ =>
    match stripOuterBorrows 32 (applySubst s scrutTy) with
    | .tuple elemTys => do
      let avoid0 := inScope ++ arms.flatMap (fun a => allPatVarNames 64 a.pat)
      let (cols, avoid) := elemTys.foldl (fun (acc : List TupleCol × List String) t =>
        let n := freshBinder "_tc" acc.2
        (acc.1 ++ [(n, t)], n :: acc.2)) ([], avoid0)
      let whole : TExpr := .tupleLit (cols.map (fun (n, t) => .localVar n t sp)) (.tuple elemTys) sp
      let wilds := elemTys.map (fun t => TPat.wild t sp)
      let rows <- arms.mapM fun arm =>
        match arm.pat with
        | .tuple ps _ _ =>
          if ps.length == elemTys.length then .ok ({ pats := ps, arm := arm } : TupleRow)
          else .error "HOL export: tuple `case` pattern arity mismatch"
        | .wild _ _ => .ok { pats := wilds, arm := arm }
        | .var _ _ _ => .ok { pats := wilds, binds := [{ pat := arm.pat, patTy := .tuple elemTys, rhs := whole }], arm := arm }
        | _ => .error "HOL export: unsupported pattern in tuple `case`"
      let body <- compileTupleRows 64 cols rows avoid resTy sp
      let outer : TCaseArm :=
        { pat := .tuple (cols.map (fun (n, t) => .var n t sp)) (.tuple elemTys) sp, guards := [], body := some body }
      .ok (some (.caseOf scrut scrutTy false [outer] resTy sp))
    | _ => .ok none

/-- Verify that a scalar `case` (`Bool`, `Int`, `Char`, `Unit`) is exhaustive on its own,
    so `texprToHol` and `collectExprVCs` are fail-closed even standalone. -/
private def fixedIntHolLit (w : IntWidth) (n : Int) : HolTerm :=
  let fixedLit (ty : HolTy) : HolTerm :=
    match holFixedInt? ty with
    | some f => .fixedOfInt f ty (.intLit n)
    | none => .intLit n
  match w with
  | .i64 => .intLit n
  | .i32 => fixedLit (.adt "Int32" [])
  | .u32 => fixedLit (.adt "UInt32" [])
  | .u64 => fixedLit (.adt "UInt64" [])
  | .u8 => fixedLit .byte

private def isFixedWidthScalarAdt (adtName : String) : Bool :=
  adtName == "Int32" || adtName == "UInt32" || adtName == "UInt64"

private def checkScalarCaseExhaustive (hScrutTy : HolTy) (arms : List TCaseArm) :
    Except String Unit :=
  match arms.reverse with
  | [] => .error "HOL export: empty scalar `case`"
  | last :: _ =>
    match last.pat with
    | .wild _ _ | .var _ _ _ => .ok ()
    | .unitLit _ =>
      if hScrutTy == .unit then .ok ()
      else .error "HOL export: unit pattern on non-Unit scrutinee"
    | .boolLit _ _ =>
      if hScrutTy == .bool then
        let hasT := arms.any (fun a => match a.pat with | .boolLit true _ => true | _ => false)
        let hasF := arms.any (fun a => match a.pat with | .boolLit false _ => true | _ => false)
        if hasT && hasF then .ok ()
        else .error "HOL export: non-exhaustive `Bool` `case` expression"
      else .error "HOL export: Bool literal pattern on non-Bool scrutinee"
    | _ =>
      .error "HOL export: scalar `case` must terminate with a wildcard or variable arm (or cover both `True`/`False`)"

/-! ### Container identity

At run time every new container gets its own hidden ID, which its handles carry, so two calls of
`mk () = Arena.new ()` give containers that reject each other's handles. HOL functions are
mathematical: `mk () = mk ()` is true by reflexivity, and "proves" that the handles match.

So a function that creates containers (a *maker*) takes a hidden first parameter `$id`, and each call
to a maker passes an identity built from its own source position. Terms for two different creations are
then different terms, about whose equality nothing is known. A container bound once and used twice
keeps one identity.

A maker used as a function value (or a lambda containing one) has no HOL counterpart: applying it twice
to the same argument is one HOL term but two containers. Passed straight to a call, it makes the result
of that call an unknown value; anywhere else, the export refuses it. If that result could itself hold a
function, one unknown value is not enough either, so the export refuses that too. -/

def identityTy : HolTy := .adt "$Identity" []

def identityParam : String := "$id"

/-- Compiler-implemented functions whose result carries a freshly minted container ID. -/
def BuiltinOp.createsContainer : BuiltinOp -> Bool
  | .arenaNew | .slotMapNew | .compactSlotMapNew | .gcArenaNew | .gcArenaCompact => true
  | _ => false

/-- Can two equal calls of `op` give different results? Besides new containers, that covers everything
    that looks outside the program: clocks, files, random bytes, channels. -/
def BuiltinOp.variesPerCall (op : BuiltinOp) : Bool := op.createsContainer || op.requiresShellLayer

/-- Position of a mention of a function. No two mentions start at the same place. -/
def Span.refLabel (sp : Span) : String := s!"{sp.startPos.line}_{sp.startPos.col}"

/-- Position of a call. Nested calls can share a start but not an end as well. -/
def Span.callLabel (sp : Span) : String :=
  s!"call{sp.refLabel}_{sp.endPos.line}_{sp.endPos.col}"

/-- Can a value of type `t` hold a function, directly or inside a record, constructor, or container?
    `varAnswer` decides for a type variable of the function being checked. Unknown types count as
    holding one. `visited` lists types being expanded. -/
def TModule.mayHoldFunction (tm : TModule) (varAnswer : Bool) (fuel : Nat) (visited : List String) (t : InferTy) : Bool :=
  match fuel with
  | 0 => true
  | fuel' + 1 =>
    let go := tm.mayHoldFunction varAnswer fuel' visited
    match applySubst tm.subst t with
    | .fn _ _ _ => true
    -- Inside a type definition, a variable stands for an argument, which is checked where it is given.
    | .tVar _ => visited.isEmpty && varAnswer
    | .array e | .slice _ e | .box e | .arena e | .slotMap e | .compactSlotMap e | .gcArena e | .borrow _ e
    | .sender e | .receiver e | .reply e | .awaiter e => go e
    | .secondaryMap k v | .compactSecondaryMap k v | .reqSender k v | .reqReceiver k v => go k || go v
    | .tuple es => es.any go
    | .con name _ args =>
      args.any go ||
        (!visited.contains name &&
          let fields? : Option (List InferTy) :=
            match tm.adts.find? (fun a => a.name == name) with
            | some a => some (a.ctors.flatMap (·.fieldTys))
            | none => (tm.records.find? (fun r => r.name == name)).map (fun r => r.fields.map Prod.snd)
          match fields? with
          | some tys => tys.any (tm.mayHoldFunction varAnswer fuel' (name :: visited))
          | none => true)
    | _ => false

/-- If `e` is a function value that creates containers: its position and type. `sites` finds the
    creations in a lambda body. -/
def TExpr.makerValueWith? (tm : TModule) (sites : TExpr -> List String) : TExpr -> Option (Span × InferTy)
  | .borrow t _ _ => t.makerValueWith? tm sites
  | .topRef fnName _ ty sp => if tm.containerMakers.contains fnName then some (sp, ty) else none
  | .builtinRef op _ ty sp => if op.variesPerCall then some (sp, ty) else none
  | .lambda _ body ty sp => if (sites body).isEmpty then none else some (sp, ty)
  | _ => none

/-- Label for a call whose result is unknown because of the functions involved: it is given one that
    creates containers, or, under `unknownCallbacks`, it runs or passes on a function that came from
    outside. A type variable never hides such a function, since generic code cannot call it. -/
def TModule.unknownCallWith? (tm : TModule) (sites : TExpr -> List String) (callee : TExpr) (args : List TExpr)
    (sp : Span) : Option String :=
  match args.findSome? (·.makerValueWith? tm sites) with
  | some (argSp, _) => some s!"given{argSp.refLabel}"
  | none =>
    if !tm.unknownCallbacks then none
    else
      let knownCallee := match callee with | .topRef .. | .builtinRef .. | .lambda .. => true | _ => false
      let rec knownArg : TExpr -> Bool
        | .borrow t _ _ => knownArg t
        | .topRef .. | .builtinRef .. | .lambda .. => true -- the ones that create containers were found above
        | a => !tm.mayHoldFunction false 64 [] a.ty
      if knownCallee && args.all knownArg then none else some sp.callLabel

/-- Labels of the places in `e` that create a container, look outside the program, or give an unknown result. Running out of fuel
    reports one label twice, which every caller treats as a failure. -/
def TExpr.makerSites (tm : TModule) : Nat -> TExpr -> List String
  | 0, _ => ["?", "?"]
  | fuel' + 1, e =>
    let go := TExpr.makerSites tm fuel'
    match e with
    | .topRef fnName _ _ sp => if tm.containerMakers.contains fnName then [sp.refLabel] else []
    | .builtinRef op _ _ sp => if op.variesPerCall then [sp.refLabel] else []
    | .foreignRef _ _ _ sp => [sp.refLabel]
    | .ctorVal _ _ _ args _ _ | .tupleLit args _ _ | .arrayLit args _ _ _ => args.flatMap go
    | .recordLit _ _ fs _ _ => fs.flatMap (fun (_, v) => go v)
    | .fieldAccess t _ _ _ _ _ _ _ | .borrow t _ _ | .copyExpr t _ _ _ | .unary _ t _ _
    | .lambda _ t _ _ => go t
    | .recordUpdate b _ _ us _ _ => go b ++ us.flatMap (fun (_, v) => go v)
    | .call callee args _ sp => (tm.unknownCallWith? go callee args sp).toList ++ go callee ++ args.flatMap go
    | .binary _ l r _ _ _ => go l ++ go r
    | .letIn bs body _ _ => bs.flatMap (fun b => go b.rhs) ++ go body
    | .caseOf s _ _ arms _ _ =>
      go s ++ arms.flatMap fun a =>
        (a.body.map go).getD [] ++ a.guards.flatMap (fun g => (g.cond.map go).getD [] ++ go g.body)
    | .caseGuards gs _ _ => gs.flatMap (fun g => (g.cond.map go).getD [] ++ go g.body)
    | _ => []

def TExpr.makerValue? (tm : TModule) (e : TExpr) : Option (Span × InferTy) :=
  e.makerValueWith? tm (·.makerSites tm 512)

def TModule.unknownCall? (tm : TModule) (callee : TExpr) (args : List TExpr) (sp : Span) : Option String :=
  tm.unknownCallWith? (·.makerSites tm 512) callee args sp

/-- Record which functions create containers (or, in `shell`, look outside the program), directly or
    through a call. `upstream` lists imported ones. -/
def TModule.withContainerMakers (tm : TModule) (upstream : List String) : TModule :=
  let step (known : List String) : List String :=
    tm.functions.foldl (fun acc f =>
      if acc.contains f.name || (f.body.makerSites { tm with containerMakers := acc } 512).isEmpty then acc
      else f.name :: acc) known
  let rec grow : Nat -> List String -> List String
    | 0, known => known
    | n + 1, known =>
      let next := step known
      if next.length == known.length then known else grow n next
  { tm with containerMakers := grow (tm.functions.length + 1) upstream }

/-- The container makers defined in `tm` itself. -/
def TModule.ownContainerMakers (tm : TModule) (upstream : List String) : List String :=
  ((tm.withContainerMakers upstream).containerMakers).filter (fun n => !upstream.contains n)

/-- Identity of the container created by the maker mentioned at `sp`. -/
def siteIdentity (sp : Span) : HolTerm :=
  .app (.const s!"$at{sp.refLabel}" (.arrow identityTy identityTy)) (.var identityParam identityTy)

/-- `t`, a term for a new container (or a tuple holding one), marked with its identity. -/
def withIdentity (sp : Span) (ty : HolTy) (t : HolTerm) : HolTerm :=
  .app (.app (.const "$fresh" (.arrow identityTy (.arrow ty ty))) (siteIdentity sp)) t

/-- Does this definition take the hidden identity parameter? -/
def HolFnDef.isContainerMaker (d : HolFnDef) : Bool :=
  d.params.head?.any (fun (n, _) => n == identityParam)

/-- First function value in `e` that creates containers, unless it is passed straight to a
    compiler-implemented function (`Task.scope`, `Par.map`) or to one that `accepts` says copes with it. -/
def TExpr.findMakerValue (tm : TModule) (accepts : String -> Bool) (fnSpan : Span) : Nat -> TExpr -> Option Span
  | 0, _ => some fnSpan
  | fuel' + 1, e =>
    let go := TExpr.findMakerValue tm accepts fnSpan fuel'
    match e with
    | .topRef .. | .builtinRef .. | .lambda .. => (e.makerValue? tm).map Prod.fst
    | .ctorVal _ _ _ args _ _ | .tupleLit args _ _ | .arrayLit args _ _ _ => args.findSome? go
    | .recordLit _ _ fs _ _ => fs.findSome? (fun (_, v) => go v)
    | .fieldAccess t _ _ _ _ _ _ _ | .borrow t _ _ | .copyExpr t _ _ _ | .unary _ t _ _ => go t
    | .recordUpdate b _ _ us _ _ => (go b).orElse fun _ => us.findSome? (fun (_, v) => go v)
    | .call callee args _ _ =>
      let goCallee : Option Span := match callee with | .topRef .. | .builtinRef .. => none | _ => go callee
      let copes : Bool := match callee with | .builtinRef .. => true | .topRef fnName .. => accepts fnName | _ => false
      let rec goArg : TExpr -> Option Span
        | .borrow t _ _ => goArg t
        | .topRef .. | .builtinRef .. => none
        | .lambda _ body _ _ => go body
        | a => go a
      goCallee.orElse fun _ => args.findSome? (if copes then goArg else go)
    | .binary _ l r _ _ _ => (go l).orElse fun _ => go r
    | .letIn bs body _ _ => (bs.findSome? (fun b => go b.rhs)).orElse fun _ => go body
    | .caseOf s _ _ arms _ _ =>
      (go s).orElse fun _ => arms.findSome? fun a =>
        (a.body.bind go).orElse fun _ => a.guards.findSome? fun g => (g.cond.bind go).orElse fun _ => go g.body
    | .caseGuards gs _ _ => gs.findSome? fun g => (g.cond.bind go).orElse fun _ => go g.body
    | _ => none

/-- For code outside `core`: the first place in `e` that hands one of the `fragile` functions something
    not known to give the same result every time, or lets one escape as a value. -/
def TExpr.unsteadyHandoff (tm : TModule) (fragile : List String) (fnSpan : Span) : Nat -> TExpr -> Option Span
  | 0, _ => some fnSpan
  | fuel' + 1, e =>
    let go := TExpr.unsteadyHandoff tm fragile fnSpan fuel'
    let rec steady : TExpr -> Bool
      | .borrow t _ _ => steady t
      | a =>
        match a with
        | .topRef .. | .builtinRef .. | .lambda .. => (a.makerValue? tm).isNone
        | _ => !tm.mayHoldFunction false 64 [] a.ty
    match e with
    | .topRef fnName _ _ sp => if fragile.contains fnName then some sp else none
    | .call callee args _ sp =>
      let here : Option Span :=
        match callee with
        | .topRef fnName .. => if fragile.contains fnName && !args.all steady then some sp else none
        | _ => go callee
      here.orElse fun _ => args.findSome? go
    | .ctorVal _ _ _ args _ _ | .tupleLit args _ _ | .arrayLit args _ _ _ => args.findSome? go
    | .recordLit _ _ fs _ _ => fs.findSome? (fun (_, v) => go v)
    | .fieldAccess t _ _ _ _ _ _ _ | .borrow t _ _ | .copyExpr t _ _ _ | .unary _ t _ _ | .lambda _ t _ _ => go t
    | .recordUpdate b _ _ us _ _ => (go b).orElse fun _ => us.findSome? (fun (_, v) => go v)
    | .binary _ l r _ _ _ => (go l).orElse fun _ => go r
    | .letIn bs body _ _ => (bs.findSome? (fun b => go b.rhs)).orElse fun _ => go body
    | .caseOf s _ _ arms _ _ =>
      (go s).orElse fun _ => arms.findSome? fun a =>
        (a.body.bind go).orElse fun _ => a.guards.findSome? fun g => (g.cond.bind go).orElse fun _ => go g.body
    | .caseGuards gs _ _ => gs.findSome? fun g => (g.cond.bind go).orElse fun _ => go g.body
    | _ => none

/-- `tm` needs its `containerMakers` filled in. -/
def TModule.findMakerValue (tm : TModule) (accepts : String -> Bool) : Option Span :=
  tm.functions.findSome? (fun f => f.body.findMakerValue tm accepts f.span 512)

/-- The result of the call labelled `label`: nothing is known of it. -/
def unknownResult (label : String) (ty : HolTy) : HolTerm :=
  .app (.const s!"$unknown{label}" (.arrow identityTy ty)) (.var identityParam identityTy)

/-- Stands for a function that has no HOL counterpart. Under `unknownCallbacks` every use of a function
    held in a variable gives an unknown result, so nothing can be concluded from this constant. -/
def unknownFunction (sp : Span) (ty : HolTy) : HolTerm := .const s!"$function{sp.refLabel}" ty

def makerValueMessage : String :=
  "a function that creates a new container can only be verified when it is passed straight to a call, because each use of it makes a different container"

def makerResultMessage : String :=
  "the result of this call can hold a function, and the call is given one that creates a new container, so using the result could create a different container each time; `xylem verify` cannot follow that (create the container first and pass it in)"

def strictMakerValueMessage : String :=
  "`no_traps_in_core` does not allow handing over a function that can return something different on each call (it creates a container, or looks outside the program) when the receiving code was only proved free of traps for functions that always return the same result (do that work first and pass the result in)"

/-- The last (unconditional) body is the default of the nested conditionals.
    Keep this fold separate from recursion into subexpressions: all siblings
    use the same fuel, environment and binder names. -/
def translateGuardBlock (term : TExpr → Except String HolTerm) (gs : List TGuardBranch) : Except String HolTerm := do
  checkGuardsExhaustive gs
  match gs.reverse with
  | [] => .error "HOL export: empty guard block"
  | last :: earlier =>
    let lastH ← term last.body
    earlier.foldlM (fun acc g => do
      let bH ← term g.body
      match g.cond with
      | some c => return .ite (← term c) bH acc
      | none => return bH) lastH

/-- Translate a `TExpr` into a pure functional, lifetime-erased `HolTerm` (fail-closed!).
    `used` tracks all active outer binder names so every newly introduced inner binder
    is alpha-renamed fresh and can NEVER capture free variables inside `env`. -/
def texprToHol (fuel : Nat) (tm : TModule) (env : List (String × HolTerm))
    (used : List String) (e : TExpr) : Except String HolTerm :=
  match fuel with
  | 0 => .error "HOL export: expression translation depth exceeded"
  | fuel' + 1 =>
    let translateGuards (gEnv : List (String × HolTerm)) (gUsed : List String) :=
      translateGuardBlock (texprToHol fuel' tm gEnv gUsed)
    let translateArmBody (armEnv : List (String × HolTerm)) (armUsed : List String)
        (arm : TCaseArm) : Except String HolTerm :=
      match arm.body with
      | some b => texprToHol fuel' tm armEnv armUsed b
      | none => translateGuards armEnv armUsed arm.guards
    match e with
    | .intLit n _ => .ok (.intLit n)
    | .int32Lit n _ => .ok (fixedIntHolLit .i32 n)
    | .uint32Lit n _ => .ok (fixedIntHolLit .u32 (Int.ofNat n))
    | .uint64Lit n _ => .ok (fixedIntHolLit .u64 (Int.ofNat n))
    | .byteLit n _ => .ok (fixedIntHolLit .u8 (Int.ofNat n))
    | .floatLit f _ => .ok (.floatLit (toString f) f)
    | .float32Lit f _ =>
      .ok (.float32Lit (toString f.toFloat) f.toFloat)
    | .boolLit b _ => .ok (.boolLit b)
    | .charLit c _ => .ok (.charLit c)
    | .stringLit str _ => .ok (.strLit str)
    | .unitLit _ => .ok (.const "()" .unit)
    | .localVar name ty _ =>
      match env.find? (fun (k, _) => k == name) with
      | some (_, repl) => .ok repl
      | none => do
        let hty <- inferTyToHol 64 tm.subst ty
        .ok (.var name hty)
    | .topRef fnName _ ty refSp => do
      let hty <- inferTyToHol 64 tm.subst ty
      if !tm.containerMakers.contains fnName then .ok (.const (findFnDisplay tm fnName) hty)
      else if tm.unknownCallbacks then .ok (unknownFunction refSp hty)
      else .error s!"HOL export: {makerValueMessage}"
    | .foreignRef fnName _ _ _ =>
      .error s!"HOL export: foreign function `{stripCanonPrefix fnName}` cannot appear in HOL export"
    | .builtinRef (.intConst .i64 false) _ _ _ => .ok (.intLit i64Min)
    | .builtinRef (.intConst .i64 true) _ _ _ => .ok (.intLit i64Max)
    | .builtinRef (.intConst w isMax) _ ty _ => do
      let hty <- inferTyToHol 64 tm.subst ty
      match holFixedInt? hty with
      | some f => .ok (fixedIntHolLit w (if isMax then f.hi else f.lo))
      | none => .ok (.const (BuiltinOp.intConst w isMax).holName hty)
    | .builtinRef op _ ty opSp => do
      if op.requiresShellLayer then
        .error s!"HOL export: shell IO builtin `{repr op}` cannot appear in HOL export"
      else if op.createsContainer && !tm.unknownCallbacks then
        .error s!"HOL export: {makerValueMessage}"
      else do
        let hty <- inferTyToHol 64 tm.subst ty
        .ok (if op.createsContainer then unknownFunction opSp hty else .const op.holName hty)
    -- A module `M.T` may also declare a function named `compare` or `debug`.
    | .derivedCompareRef tname _ ty _ => do
      let hty <- inferTyToHol 64 tm.subst ty
      .ok (.const s!"$derived.{holQualifiedName tname}.compare" hty)
    | .derivedDebugRef tname _ ty _ => do
      let hty <- inferTyToHol 64 tm.subst ty
      .ok (.const s!"$derived.{holQualifiedName tname}.debug" hty)
    | .borrow target _ _ => texprToHol fuel' tm env used target
    | .copyExpr target _ _ _ => texprToHol fuel' tm env used target
    | .ctorVal cname tname _ args ty _ => do
      let hargs <- args.mapM (texprToHol fuel' tm env used)
      let hty <- inferTyToHol 64 tm.subst ty
      .ok (.ctorApp (holQualifiedName tname) cname hargs hty)
    | .tupleLit elems ty _ => do
      let helems <- elems.mapM (texprToHol fuel' tm env used)
      let hty <- inferTyToHol 64 tm.subst ty
      .ok (.ctorApp "_Tuple" "_Tuple" helems hty)
    | .arrayLit elems elemTy _ _ => do
      let helems <- elems.mapM (texprToHol fuel' tm env used)
      let ety <- inferTyToHol 64 tm.subst elemTy
      .ok (.ctorApp "_Array" "_Array" helems (.array ety))
    | .recordLit tname _ fields ty _ => do
      let dn := stripCanonPrefix tname
      let hfs <- fields.mapM (fun (_, fe) => texprToHol fuel' tm env used fe)
      let hty <- inferTyToHol 64 tm.subst ty
      .ok (.ctorApp (holQualifiedName tname) dn hfs hty)
    | .fieldAccess target _ recName recArgs fieldName fieldIdx ty _ => do
      let tH <- texprToHol fuel' tm env used target
      let fty <- inferTyToHol 64 tm.subst ty
      let (rinfo, instFields) <- instantiateRecordFieldsHol tm recName recArgs
      let (binders, _) := allocFreshFieldBinders instFields (used ++ freeVarNames 1024 tH)
      match binders[fieldIdx]? with
      | none => .error s!"HOL export: field index {fieldIdx} out of bounds for record `{rinfo.displayName}`"
      | some (selName, selTy) =>
        if selTy != fty then
          .error s!"HOL export: field `{rinfo.displayName}.{fieldName}` type mismatch in projection"
        else
          .ok (.matchCtor tH (holQualifiedName rinfo.name) [(rinfo.displayName, binders, .var selName selTy)] selTy)
    | .recordUpdate base _ _ updates ty _ => do
      let bH <- texprToHol fuel' tm env used base
      let rty <- inferTyToHol 64 tm.subst ty
      updates.foldlM (fun acc (steps, ve) => do
        if steps.isEmpty then
          .error "HOL export: empty field path in record update"
        else do
          let vH <- texprToHol fuel' tm env used ve
          let usedAvoid := used ++ freeVarNames 1024 acc ++ freeVarNames 1024 vH
          applyRecordUpdateStepsHol tm acc rty steps vH usedAvoid) bH
    | .lambda params body ty lamSp => do
      if !(body.makerSites tm 512).isEmpty then
        if tm.unknownCallbacks then return unknownFunction lamSp (<- inferTyToHol 64 tm.subst ty)
        .error s!"HOL export: {makerValueMessage}"
      -- Capture-avoiding parameter translation via foldlM + wrapper list (structural recursion on fuel).
      let lamTy <- inferTyToHol 64 tm.subst ty
      let bodyTy :=
        let rec peel (n : Nat) (t : HolTy) : HolTy :=
          match n, t with
          | 0, _ => t
          | n' + 1, .arrow _ r => peel n' r
          | _, _ => t
        peel params.length lamTy
      let (wrapsRev, finalEnv, finalUsed) <-
        ((List.range params.length).zip params).foldlM
          (fun (acc : List (HolTerm -> HolTerm) × List (String × HolTerm) × List String) (idx, (p, pty)) => do
            let (ws, curEnv, curUsed) := acc
            let hty <- inferTyToHol 64 tm.subst pty
            match p with
            | .var vn _ _ =>
              let hn := freshBinder vn curUsed
              let nextEnv := (vn, .var hn hty) :: dropShadowed [vn] curEnv
              let w : HolTerm -> HolTerm := fun inner => .lam hn hty inner
              .ok (w :: ws, nextEnv, hn :: curUsed)
            | .wild _ _ | .unitLit _ =>
              let pn := freshBinder s!"_p{idx}" curUsed
              let w : HolTerm -> HolTerm := fun inner => .lam pn hty inner
              .ok (w :: ws, curEnv, pn :: curUsed)
            | .tuple subPats _ _ => do
              let entries <- extractTupleSubPats tm.subst subPats
              let pn := freshBinder s!"_p{idx}" curUsed
              let (hps, innerWrap, nextEnv, nextUsed) <- bindIrrefSubPatsHol 32 tm entries bodyTy curEnv (pn :: curUsed)
              let w : HolTerm -> HolTerm := fun inner =>
                let innerTy := match holTermTy? 1024 inner with | some t => t | none => bodyTy
                .lam pn hty (.matchCtor (.var pn hty) "_Tuple" [("_Tuple", hps, innerWrap inner)] innerTy)
              .ok (w :: ws, nextEnv, nextUsed)
            | .record tname rargs fieldPats _ _ _ => do
              let (rinfo, entries) <- extractRecordSubPats tm tname rargs fieldPats
              let pn := freshBinder s!"_p{idx}" curUsed
              let (hps, innerWrap, nextEnv, nextUsed) <- bindIrrefSubPatsHol 32 tm entries bodyTy curEnv (pn :: curUsed)
              let w : HolTerm -> HolTerm := fun inner =>
                let innerTy := match holTermTy? 1024 inner with | some t => t | none => bodyTy
                .lam pn hty (.matchCtor (.var pn hty) (holQualifiedName rinfo.name) [(rinfo.displayName, hps, innerWrap inner)] innerTy)
              .ok (w :: ws, nextEnv, nextUsed)
            | _ => .error "HOL export: unsupported nested/literal lambda parameter pattern")
          ([], env, used)
      let bodyH <- texprToHol fuel' tm finalEnv finalUsed body
      .ok (wrapsRev.foldl (fun acc w => w acc) bodyH)
    | .unary op arg ty _ => do
      let aH <- texprToHol fuel' tm env used arg
      match op with
      | .not => .ok (.not aH)
      | .neg => do
        match holNumNeg? (<- inferTyToHol 64 tm.subst ty) aH with
        | some t => .ok t
        | none => .error "HOL export: unary `-` on unsupported type"
    | .binary op lhs rhs opTy _ _ => do
      let lH <- texprToHol fuel' tm env used lhs
      let rH <- texprToHol fuel' tm env used rhs
      let hty <- inferTyToHol 64 tm.subst opTy
      let supported : Option HolTerm -> Except String HolTerm
        | some t => .ok t
        | none => .error s!"HOL export: `{repr op}` on unsupported type `{hty.render}`"
      match op with
      | .eq => .ok (holNumEq hty lH rH)
      | .neq => .ok (.not (holNumEq hty lH rH))
      | .and => .ok (.and lH rH)
      | .or => .ok (.or lH rH)
      | .pipe => .error "HOL export: unexpected undesugared `|>` operator"
      | .add => supported (holNumBin? .add hty lH rH)
      | .sub => supported (holNumBin? .sub hty lH rH)
      | .mul => supported (holNumBin? .mul hty lH rH)
      | .div => supported (holNumBin? .div hty lH rH)
      | .mod => supported (holNumBin? .mod hty lH rH)
      | .lt => supported (holNumLess? false hty lH rH)
      | .le => supported (holNumLess? true hty lH rH)
      | .gt => supported (holNumLess? false hty rH lH)
      | .ge => supported (holNumLess? true hty rH lH)
    | .call callee args retTy callSp => do
      let hCallTy <- inferTyToHol 64 tm.subst retTy
      if let some label := tm.unknownCall? callee args callSp then
        if !tm.unknownCallbacks && tm.mayHoldFunction true 64 [] retTy then .error s!"HOL export: {makerResultMessage}"
        return unknownResult label hCallTy
      let argHs <- args.mapM (texprToHol fuel' tm env used)
      match callee with
      | .builtinRef op _ opTy opSp =>
        if op.requiresShellLayer then
          .error s!"HOL export: shell IO builtin `{repr op}` cannot appear in HOL export"
        else if args.length != op.arity then
          .error s!"HOL export: arity mismatch calling builtin `{repr op}`"
        else
          match op, argHs with
          | .floatAbs, [a] => .ok (.floatAbs a)
          | .floatSqrt, [a] => .ok (.floatSqrt a)
          | .floatFromInt, [a] => .ok (.floatFromInt a)
          | .intQuot, [a, b] => .ok (.app (.app (.const "Int.quot" (.arrow .int (.arrow .int .int))) a) b)
          | .intRem, [a, b] => .ok (.app (.app (.const "Int.rem" (.arrow .int (.arrow .int .int))) a) b)
          | .byteToInt, [a] => .ok (.byteToInt a)
          | .stringLength, [a] | .strSliceLen, [a] => .ok (.strLen a)
          | .stringByteAt, [a, b] | .strSliceByteAt, [a, b] => .ok (.strByte a b)
          | .stringAppend, [a, b] | .stringAppendSlice, [a, b] => .ok (.strAppend a b)
          | .stringSlice, [s, i, j] | .strSliceSub, [s, i, j] => .ok (.strPart s i j)
          | .stringAsSlice, [x] | .strSliceToString, [x]
          | .arrayAsSlice, [x] | .sliceToArray, [x] => .ok x
          | .arrayLength, [a] | .sliceLen, [a] =>
            match holTermTy? 1024 a with
            | some (.array e) => .ok (.arrLen e a)
            | _ => .error "HOL export: `Array.length`/`Slice.len` argument must have Array/Slice type"
          | .arrayGet, [a, i] | .sliceGet, [a, i] =>
            match holTermTy? 1024 a with
            | some (.array e) => .ok (.app (.app (.const "Array.get" (.arrow (.array e) (.arrow .int e))) a) i)
            | _ => .error "HOL export: `Array.get`/`Slice.get` argument must have Array/Slice type"
          | .arrayReplace, [a, i, x] =>
            -- One destructive operation at runtime; two observations of the
            -- same pre-state in HOL. The index VC is still required below.
            match holTermTy? 1024 a with
            | some (.array e) =>
              .ok (.ctorApp "_Tuple" "_Tuple" [.arrSet e a i x, .arrGet e a i] hCallTy)
            | _ => .error "HOL export: `Array.replace` expects an Array"
          | .boxNew, [x] | .boxUnbox, [x] | .boxGet, [x] => .ok x
          | .arenaLen, [a] =>
            match holTermTy? 1024 a with
            | some (.arena e) => .ok (.arnLen e a)
            | _ => .error "HOL export: `Arena.len` argument must have Arena type"
          | .arenaGet, [a, i] =>
            match holTermTy? 1024 a with
            | some (.arena e) => .ok (.app (.app (.const "Arena.get" (.arrow (.arena e) (.arrow (.adt "ArenaId" [e]) e))) a) i)
            | _ => .error "HOL export: `Arena.get` argument must have Arena type"
          | .parJoin, [f, g] => do
            let hRetTy <- inferTyToHol 64 tm.subst retTy
            .ok (.ctorApp "_Tuple" "_Tuple" [.app f (.const "()" .unit), .app g (.const "()" .unit)] hRetTy)
          | _, _ => do
            if let some t := numberCall? op.holName argHs then return t
            let hOpTy <- inferTyToHol 64 tm.subst opTy
            let t := HolTerm.mkAppChain (.const op.holName hOpTy) argHs
            .ok (if op.createsContainer then withIdentity opSp hCallTy t else t)
      | .topRef fnName _ fnTy fnSp => do
        let hFnTy <- inferTyToHol 64 tm.subst fnTy
        let name := findFnDisplay tm fnName
        if tm.containerMakers.contains fnName then
          .ok (HolTerm.mkAppChain (.const name (.arrow identityTy hFnTy)) (siteIdentity fnSp :: argHs))
        else
          .ok (HolTerm.mkAppChain (.const name hFnTy) argHs)
      | _ => do
        let cH <- texprToHol fuel' tm env used callee
        .ok (HolTerm.mkAppChain cH argHs)
    | .letIn binds body ty _ => do
      let bodyTy <- inferTyToHol 64 tm.subst ty
      let (wrapsRev, finalEnv, finalUsed) <-
        binds.foldlM
          (fun (acc : List (HolTerm -> HolTerm) × List (String × HolTerm) × List String) b => do
            let (ws, curEnv, curUsed) := acc
            let rH <- texprToHol fuel' tm curEnv curUsed b.rhs
            match b.pat with
            | .var vn _ _ =>
              .ok (ws, (vn, rH) :: dropShadowed [vn] curEnv, curUsed)
            | .wild _ _ | .unitLit _ =>
              .ok (ws, curEnv, curUsed)
            | .tuple subPats _ _ => do
              let entries <- extractTupleSubPats tm.subst subPats
              let (hps, innerWrap, nextEnv, nextUsed) <- bindIrrefSubPatsHol 32 tm entries bodyTy curEnv curUsed
              let w : HolTerm -> HolTerm := fun inner =>
                .matchCtor rH "_Tuple" [("_Tuple", hps, innerWrap inner)] bodyTy
              .ok (w :: ws, nextEnv, nextUsed)
            | .record tname rargs fieldPats _ _ _ => do
              let (rinfo, entries) <- extractRecordSubPats tm tname rargs fieldPats
              let (hps, innerWrap, nextEnv, nextUsed) <- bindIrrefSubPatsHol 32 tm entries bodyTy curEnv curUsed
              let w : HolTerm -> HolTerm := fun inner =>
                .matchCtor rH (holQualifiedName rinfo.name) [(rinfo.displayName, hps, innerWrap inner)] bodyTy
              .ok (w :: ws, nextEnv, nextUsed)
            | _ => .error "HOL export: unsupported destructuring pattern in `let` binding")
          ([], env, used)
      let bodyH <- texprToHol fuel' tm finalEnv finalUsed body
      .ok (wrapsRev.foldl (fun acc w => w acc) bodyH)
    | .caseGuards guards _ _ => translateGuards env used guards
    | .caseOf scrut scrutTy _ arms resTy caseSp => do
      if arms.isEmpty then
        .error "HOL export: empty `case` expression"
      else match <- desugarTupleCase? tm.subst (env.map Prod.fst ++ used) scrut scrutTy arms resTy caseSp with
      | some nested => texprToHol fuel' tm env used nested
      | none => do
        let sH <- texprToHol fuel' tm env used scrut
        let hScrutTy <- inferTyToHol 64 tm.subst scrutTy
        let hResTy <- inferTyToHol 64 tm.subst resTy
        -- Case 1: Single-arm irrefutable tuple or record destructuring `case`
        match arms with
        | [singleArm] =>
          match singleArm.pat with
          | .tuple subPats _ _ => do
            let entries <- extractTupleSubPats tm.subst subPats
            let (hps, innerWrap, armEnv, armUsed) <- bindIrrefSubPatsHol 32 tm entries hResTy env used
            let bH <- translateArmBody armEnv armUsed singleArm
            return .matchCtor sH "_Tuple" [("_Tuple", hps, innerWrap bH)] hResTy
          | .record tname rargs fieldPats _ _ _ => do
            let (rinfo, entries) <- extractRecordSubPats tm tname rargs fieldPats
            let (hps, innerWrap, armEnv, armUsed) <- bindIrrefSubPatsHol 32 tm entries hResTy env used
            let bH <- translateArmBody armEnv armUsed singleArm
            return .matchCtor sH (holQualifiedName rinfo.name) [(rinfo.displayName, hps, innerWrap bH)] hResTy
          | _ => pure ()
        | _ => pure ()
        -- Case 2: ADT constructor match (with optional trailing wildcard/variable catch-all expanded over remaining ctors!)
        match hScrutTy with
        | .adt adtName adtArgs =>
          if isFixedWidthScalarAdt adtName then
            checkScalarCaseExhaustive hScrutTy arms
            match arms.reverse with
            | [] => .error "HOL export: empty scalar `case`"
            | last :: earlier => do
              let lastEnv <-
                match last.pat with
                | .var vn _ _ => .ok ((vn, sH) :: dropShadowed [vn] env)
                | .wild _ _ | .unitLit _ | .boolLit _ _ => .ok env
                | _ => .error "HOL export: unsupported pattern in final arm of scalar `case`"
              let lastH <- translateArmBody lastEnv used last
              earlier.foldlM (fun acc arm => do
                let bH <- translateArmBody env used arm
                match arm.pat with
                | .fixedIntLit w n _ => .ok (.ite (holNumEq hScrutTy sH (fixedIntHolLit w n)) bH acc)
                | _ => .error "HOL export: unsupported pattern before final arm in scalar `case`") lastH
          else
          let isCtorOrCatchAll :=
            arms.any (fun a => match a.pat with | .ctor _ _ _ _ _ _ => true | _ => false)
          if isCtorOrCatchAll then
            let adtInfo <-
              match findAdtByHolName tm adtName with
              | some info => .ok info
              | none => .error s!"HOL export: unknown ADT `{adtName}` in `case` expression"
            if adtArgs.length != adtInfo.typeParams.length then
              .error s!"HOL export: ADT `{adtName}` type-argument arity mismatch"
            else do
              let (ctorGroups, catchAll?) <- groupAdtCaseArms adtName arms
              let tyMap := (adtInfo.typeParams.map (fun id => s!"a{id}")).zip adtArgs
              let hArms <- adtInfo.ctors.mapM fun cdef => do
                let rawFieldTys <- cdef.fieldTys.mapM (inferTyToHol 64 [])
                let instFieldTys <- rawFieldTys.mapM (substHolTyExport 64 tyMap)
                match ctorGroups.find? (fun (cn, _) => cn == cdef.name) with
                | some (_, [(subPats, arm)]) =>
                  if subPats.length != instFieldTys.length then
                    .error s!"HOL export: arity mismatch on constructor `{cdef.name}`"
                  else if subPats.all (isIrrefPat 32) then do
                    let (hps, innerWrap, armEnv, armUsed) <- bindIrrefSubPatsHol 32 tm (subPats.zip instFieldTys) hResTy env used
                    let bH <- translateArmBody armEnv armUsed arm
                    .ok (cdef.name, hps, innerWrap bH)
                  else do
                    let dummyEntries := instFieldTys.map (fun it => (none, it))
                    let (hps, _, armUsed) := allocFlatBinders dummyEntries env used
                    let ctorTerm := HolTerm.ctorApp adtName cdef.name (hps.map (fun (n, t) => .var n t)) hScrutTy
                    let baseEnv :=
                      match catchAll? with
                      | some defArm =>
                        match defArm.pat with
                        | .var vn _ _ => (vn, ctorTerm) :: dropShadowed [vn] env
                        | _ => env
                      | none => env
                    let innerEnv := (hps.map fun (n, t) => (n, HolTerm.var n t)) ++ baseEnv
                    let innerCase <- buildNestedSingleColCase cdef.name instFieldTys [(subPats, arm)] catchAll? hps resTy (Span.point { offset := 0, line := 1, col := 1 })
                    let bH <- texprToHol fuel' tm innerEnv armUsed innerCase
                    .ok (cdef.name, hps, bH)
                | some (_, ctorGroup) => do
                  let dummyEntries := instFieldTys.map (fun it => (none, it))
                  let (hps, _, armUsed) := allocFlatBinders dummyEntries env used
                  let ctorTerm := HolTerm.ctorApp adtName cdef.name (hps.map (fun (n, t) => .var n t)) hScrutTy
                  let baseEnv :=
                    match catchAll? with
                    | some defArm =>
                      match defArm.pat with
                      | .var vn _ _ => (vn, ctorTerm) :: dropShadowed [vn] env
                      | _ => env
                    | none => env
                  let innerEnv := (hps.map fun (n, t) => (n, HolTerm.var n t)) ++ baseEnv
                  let innerCase <- buildNestedSingleColCase cdef.name instFieldTys ctorGroup catchAll? hps resTy (Span.point { offset := 0, line := 1, col := 1 })
                  let bH <- texprToHol fuel' tm innerEnv armUsed innerCase
                  .ok (cdef.name, hps, bH)
                | none =>
                  match catchAll? with
                  | none =>
                    .error s!"HOL export: non-exhaustive ADT `case` on `{adtName}` (missing `{cdef.name}`)"
                  | some defArm =>
                    let dummyEntries := instFieldTys.map (fun it => (none, it))
                    let (hps, _, armUsed) := allocFlatBinders dummyEntries env used
                    let ctorTerm := HolTerm.ctorApp adtName cdef.name (hps.map (fun (n, t) => .var n t)) hScrutTy
                    let defEnv :=
                      match defArm.pat with
                      | .var vn _ _ => (vn, ctorTerm) :: dropShadowed [vn] env
                      | _ => env
                    let bH <- translateArmBody defEnv armUsed defArm
                    .ok (cdef.name, hps, bH)
              return .matchCtor sH adtName hArms hResTy
          else
            match arms with
            | [single] =>
              match single.pat with
              | .wild _ _ => translateArmBody env used single
              | .var vn _ _ => translateArmBody ((vn, sH) :: dropShadowed [vn] env) used single
              | _ => .error s!"HOL export: unsupported pattern on ADT `{adtName}`"
            | _ => .error s!"HOL export: unsupported multi-arm non-constructor pattern on ADT `{adtName}`"
        | _ =>
          -- Case 3: Scalar `Bool`/`Int`/`Char`/`Unit` `case` (fail-closed exhaustiveness, ZERO silent fallback!)
          checkScalarCaseExhaustive hScrutTy arms
          match arms.reverse with
          | [] => .error "HOL export: empty scalar `case`"
          | last :: earlier => do
            let lastEnv <-
              match last.pat with
              | .var vn _ _ => .ok ((vn, sH) :: dropShadowed [vn] env)
              | .wild _ _ | .unitLit _ | .boolLit _ _ => .ok env
              | _ => .error "HOL export: unsupported pattern in final arm of scalar `case`"
            let lastH <- translateArmBody lastEnv used last
            earlier.foldlM (fun acc arm => do
              let bH <- translateArmBody env used arm
              match arm.pat with
              | .boolLit true _ => .ok (.ite sH bH acc)
              | .boolLit false _ => .ok (.ite (.not sH) bH acc)
              | .intLit n _ => .ok (.ite (.eq sH (.intLit n)) bH acc)
              | .fixedIntLit w n _ => .ok (.ite (holNumEq hScrutTy sH (fixedIntHolLit w n)) bH acc)
              | .charLit c _ => .ok (.ite (.eq sH (.charLit c)) bH acc)
              | _ => .error "HOL export: unsupported pattern before final arm in scalar `case`") lastH

/-- Read only the *declared* shape of a visible record.
    The occurrence in a VC is a hint about which field to look at, not evidence
    about the field's type. In particular never traverse arbitrary constructors. -/
def entryFields? (adts : List HolAdtDef) (ty : HolTy) : Option (String × List HolTy) := do
  let .adt name args := ty | none
  let r ← adts.find? (·.name == name)
  let [ctor] := r.ctors | none
  guard (!r.recordFields.isEmpty && r.recordFields.length == ctor.fieldTys.length &&
    ctor.name == holTypeLabel name && r.typeParams.length == args.length)
  let fields ← (ctor.fieldTys.mapM (substHolTyChecked 64 (r.typeParams.zip args))).toOption
  return (name, fields)

/-- Reconstruct just the paths requested by an obligation, never a recursive
    expansion of a type. A path must start at a runtime parameter. The only
    subsequent operation is selecting a named field in declaration order. -/
def entryProjection? (adts : List HolAdtDef) (roots : List (String × HolTy)) :
    HolTerm → Option (HolTerm × HolTy)
  | .var n _ => do
    let ty ← roots.lookup n
    return (.var n ty, ty)
  | .matchCtor base _ [(_, bs, .var selected _)] _ => do
    let (t, ty) ← entryProjection? adts roots base
    let (name, fields) ← entryFields? adts ty
    let names := bs.map Prod.fst
    guard (names.length == fields.length && !hasDupStrings names)
    let i ← names.idxOf? selected
    let ft ← fields[i]?
    return (.matchCtor t name [(holTypeLabel name, names.zip fields, .var selected ft)] ft, ft)
  | _ => none

/-- Only scalar runtime facts. Don't assert an upper bound on the length of
    a mathematical array, or the representability of a computed result. -/
def entryFieldFact? (t : HolTerm) : HolTy → Option HolTerm
  | .int => some (.inI64 t)
  | .byte => some (.inByte t)
  | .float => some (.isFinite t)
  | .adt "Float32" [] => some (.isFinite32 t)
  | _ => none

def entryFieldHyps (adts : List HolAdtDef) (roots : List (String × HolTy))
    (terms : List HolTerm) : List HolTerm :=
  if !roots.any (fun (_, ty) => (entryFields? adts ty).isSome) then []
  else (terms.foldl (fun acc t => collectSubterms 64 t acc) []).filterMap fun hint => do
    let .matchCtor .. := hint | none
    let (t, ty) ← entryProjection? adts roots hint
    entryFieldFact? t ty

structure RawVC where
  kind : String
  span : Span
  extraBinders : List (String × HolTy)
  hyps : List HolTerm
  prop : HolTerm
  deriving Repr

/-- Prepend, so the branch-specific context remains next to the goal. -/
def RawVC.withEntryFields (adts : List HolAdtDef) (roots : List (String × HolTy)) (vc : RawVC) : RawVC :=
  { vc with hyps := entryFieldHyps adts roots (vc.prop :: vc.hyps) ++ vc.hyps }

/-- Options controlling Stage 8 modular HOL export & opt-in trap VCs (`no_traps_in_core`). -/
structure HolExportOpts where
  emitTrapVcs : Bool := true
  emitDecreasesVcs : Bool := true
  upstreamPreconds : List (String × FnPrecond) := [] -- keyed by canonical `Mod$fn`
  upstreamVerifiedFns : List String := []            -- canonical `Mod$fn` names from verified upstream modules
  upstreamMakers : List String := []                 -- canonical `Mod$fn` names of imported container makers
  unknownCallbacks : Bool := false                   -- see `TModule.unknownCallbacks`
  deriving Repr

/-- The recursion graph belongs to the module, not the caller-supplied export options. -/
structure VCContext extends HolExportOpts where
  entryAdts : List HolAdtDef := []
  /-- Recursive HOL equations range over mathematical values, not just
      representable machine inputs (including fields and inner binders). -/
  logical : Bool := false
  recursive : String -> String -> Except TotalityError Bool

/-- Opposite direction to `translateGuardBlock`: a condition is evaluated
    before it may be assumed true in the body or false in the remaining arms. -/
def guardVCStep (term : TExpr → Except String HolTerm)
    (walk : List HolTerm → TExpr → Except String (List RawVC))
    (acc : List RawVC × List HolTerm) (g : TGuardBranch) :
    Except String (List RawVC × List HolTerm) := do
  let (vcs, path) := acc
  match g.cond with
  | none => return (vcs ++ (← walk path g.body), path)
  | some c =>
    let cH ← term c
    let cVCs ← walk path c
    let bVCs ← walk (path ++ [cH]) g.body
    return (vcs ++ cVCs ++ bVCs, path ++ [.not cH])

def guardBlockVCs (term : TExpr → Except String HolTerm)
    (walk : List HolTerm → TExpr → Except String (List RawVC))
    (path : List HolTerm) (gs : List TGuardBranch) : Except String (List RawVC) := do
  checkGuardsExhaustive gs
  let (vcs, _) ← gs.foldlM (guardVCStep term walk) ([], path)
  return vcs

/-- Collect VCs across a `TExpr` under `HolExportOpts`:
    - When `opts.emitTrapVcs = true`: emits all trap-freedom, `decreases`, and local/upstream `requires` VCs.
    - When `opts.emitTrapVcs = false`: skips automatic trap VCs (default `no_traps_in_core = false`) while
      still enforcing local & upstream `requires` call-site preconditions! -/
def collectExprVCsAux (opts : VCContext) (fuel : Nat) (tm : TModule) (caller : TFn)
    (callerDecH : Option HolTerm) (preconds : List FnPrecond) (env : List (String × HolTerm))
    (allBinders : List (String × HolTy)) (extraBinders : List (String × HolTy))
    (pathHyps : List HolTerm) (e : TExpr) : Except String (List RawVC) :=
  match fuel with
  | 0 => .error "HOL VC generation: expression depth exceeded"
  | fuel' + 1 =>
    let usedNames := allBinders.map Prod.fst
    let toH (sub : TExpr) : Except String HolTerm := texprToHol 128 tm env usedNames sub
    let mk (kind : String) (sp : Span) (prop : HolTerm) : RawVC :=
      { kind := kind, span := sp, extraBinders := extraBinders, hyps := pathHyps, prop := prop }
    let walkList (xs : List TExpr) : Except String (List RawVC) :=
      xs.foldlM (fun acc x => do
        let vs <- collectExprVCsAux opts fuel' tm caller callerDecH preconds env allBinders extraBinders pathHyps x
        .ok (acc ++ vs)) []
    let walkGuards (gEnv : List (String × HolTerm)) (gAll : List (String × HolTy))
        (gExtra : List (String × HolTy)) (gHyps : List HolTerm) (gs : List TGuardBranch) :=
      guardBlockVCs (texprToHol 128 tm gEnv (gAll.map Prod.fst))
        (collectExprVCsAux opts fuel' tm caller callerDecH preconds gEnv gAll gExtra) gHyps gs
    let walkArm (aEnv : List (String × HolTerm)) (aAll : List (String × HolTy))
        (aExtra : List (String × HolTy)) (aHyps : List HolTerm) (arm : TCaseArm) :
        Except String (List RawVC) :=
      match arm.body with
      | some b => collectExprVCsAux opts fuel' tm caller callerDecH preconds aEnv aAll aExtra aHyps b
      | none => walkGuards aEnv aAll aExtra aHyps arm.guards
    match e with
    | .intLit _ _ | .int32Lit _ _ | .uint32Lit _ _ | .uint64Lit _ _ | .byteLit _ _
    | .floatLit _ _ | .float32Lit _ _ | .boolLit _ _ | .charLit _ _ | .stringLit _ _ | .unitLit _
    | .localVar _ _ _ | .derivedCompareRef _ _ _ _ | .derivedDebugRef _ _ _ _ => .ok []
    | .foreignRef fnName _ _ _ =>
      .error s!"HOL VC generation: foreign function `{stripCanonPrefix fnName}` is forbidden in Layer 1 `core`"
    | .builtinRef op _ _ _ =>
      if op.requiresShellLayer then
        .error s!"HOL VC generation: shell IO builtin `{repr op}` is forbidden in Layer 1 `core`"
      else if opts.emitTrapVcs && op.canTrap then
        .error s!"HOL VC generation: trapping builtin `{repr op}` cannot be used as a first-class value in Layer 1 `core` (call it directly so its trap VC is checked)"
      else .ok []
    | .topRef fnName _ _ _ =>
      match tm.functions.find? (fun f => f.name == fnName) with
      | none =>
        match opts.upstreamPreconds.find? (fun (cn, _) => cn == fnName) with
        | some (_, pc) =>
          .error s!"HOL VC generation: imported function `{pc.fnName}` has a `requires` precondition and cannot be used as a first-class value in Layer 1 `core` (call it directly)"
        | none =>
          if !opts.emitTrapVcs && opts.upstreamVerifiedFns.contains fnName then .ok []
          else
            .error s!"HOL VC generation: first-class reference to imported function `{stripCanonPrefix fnName}` is not supported in Layer 1 `core`"
      | some f =>
        if preconds.any (fun p => p.fnName == f.displayName) then
          .error s!"HOL VC generation: function `{f.displayName}` has a `requires` precondition and cannot be used as a first-class value in Layer 1 `core` (call it directly)"
        else if opts.emitDecreasesVcs && f.decreases.isSome then
          .error s!"HOL VC generation: function `{f.displayName}` has a `decreases` measure and cannot be used as a first-class value in Layer 1 `core` (call it directly)"
        else .ok []
    | .ctorVal _ _ _ args _ _ | .tupleLit args _ _ | .arrayLit args _ _ _ => walkList args
    | .recordLit _ _ fs _ _ => walkList (fs.map Prod.snd)
    | .fieldAccess t _ _ _ _ _ _ _ | .borrow t _ _ | .copyExpr t _ _ _ =>
      collectExprVCsAux opts fuel' tm caller callerDecH preconds env allBinders extraBinders pathHyps t
    | .recordUpdate b _ _ us _ _ => do
      let bVCs <- collectExprVCsAux opts fuel' tm caller callerDecH preconds env allBinders extraBinders pathHyps b
      let uVCs <- walkList (us.map Prod.snd)
      .ok (bVCs ++ uVCs)
    | .lambda params body _ _ => do
      let (lEnv, lAll, lExtra, lHyps) <-
        params.foldlM
          (fun (acc : List (String × HolTerm) × List (String × HolTy) × List (String × HolTy) × List HolTerm) (p, pty) => do
            let (curEnv, curAll, curExtra, curHyps) := acc
            let hty <- inferTyToHol 64 tm.subst pty
            let used := curAll.map Prod.fst
            match p with
            | .var vn _ _ =>
              let hn := freshBinder vn used
              let nextEnv := (vn, .var hn hty) :: dropShadowed [vn] curEnv
              .ok (nextEnv, curAll ++ [(hn, hty)], curExtra ++ [(hn, hty)], curHyps ++ (if opts.logical then [] else entryParamTypeHypsFor [(hn, hty)]))
            | .wild _ _ | .unitLit _ =>
              .ok (curEnv, curAll, curExtra, curHyps)
            | .tuple subPats _ _ => do
              let entries <- extractTupleSubPats tm.subst subPats
              let (hps, nestedExtra, nestedHyps, nextEnv, _) <- bindIrrefSubPatsVC opts.logical 32 tm entries curEnv used
              let allNew := hps ++ nestedExtra
              .ok (nextEnv, curAll ++ allNew, curExtra ++ allNew, curHyps ++ (if opts.logical then [] else entryParamTypeHypsFor hps) ++ nestedHyps)
            | .record tname rargs fieldPats _ _ _ => do
              let (_, entries) <- extractRecordSubPats tm tname rargs fieldPats
              let (hps, nestedExtra, nestedHyps, nextEnv, _) <- bindIrrefSubPatsVC opts.logical 32 tm entries curEnv used
              let allNew := hps ++ nestedExtra
              .ok (nextEnv, curAll ++ allNew, curExtra ++ allNew, curHyps ++ (if opts.logical then [] else entryParamTypeHypsFor hps) ++ nestedHyps)
            | _ => .error "HOL VC generation: unsupported lambda parameter pattern")
          (env, allBinders, extraBinders, pathHyps)
      let vcs ← collectExprVCsAux opts fuel' tm caller callerDecH preconds lEnv lAll lExtra lHyps body
      return vcs.map (RawVC.withEntryFields opts.entryAdts (lAll.drop allBinders.length))
    | .unary op arg ty sp => do
      let subVCs <- collectExprVCsAux opts fuel' tm caller callerDecH preconds env allBinders extraBinders pathHyps arg
      if !opts.emitTrapVcs then .ok subVCs
      else
        match op with
        | .neg => do
          match holNegSafe? (<- inferTyToHol 64 tm.subst ty) (<- toH arg) with
          | some (kind, safe) => .ok (subVCs ++ [mk kind sp safe])
          | none => .error "HOL VC generation: unary `-` on unsupported type"
        | .not => .ok subVCs
    | .binary .and l r _ _ _ => do
      let lVCs <- collectExprVCsAux opts fuel' tm caller callerDecH preconds env allBinders extraBinders pathHyps l
      let lH <- toH l
      let rVCs <- collectExprVCsAux opts fuel' tm caller callerDecH preconds env allBinders extraBinders (pathHyps ++ [lH]) r
      .ok (lVCs ++ rVCs)
    | .binary .or l r _ _ _ => do
      let lVCs <- collectExprVCsAux opts fuel' tm caller callerDecH preconds env allBinders extraBinders pathHyps l
      let lH <- toH l
      let rVCs <- collectExprVCsAux opts fuel' tm caller callerDecH preconds env allBinders extraBinders (pathHyps ++ [.not lH]) r
      .ok (lVCs ++ rVCs)
    | .binary op l r opTy _ sp => do
      let lVCs <- collectExprVCsAux opts fuel' tm caller callerDecH preconds env allBinders extraBinders pathHyps l
      let rVCs <- collectExprVCsAux opts fuel' tm caller callerDecH preconds env allBinders extraBinders pathHyps r
      if !opts.emitTrapVcs then .ok (lVCs ++ rVCs)
      else do
        let lH <- toH l
        let rH <- toH r
        let numOp? : Option HolNumOp <-
          match op with
          | .eq | .neq | .lt | .le | .gt | .ge | .and | .or => .ok none
          | .pipe => .error "HOL VC generation: unexpected undesugared `|>` operator"
          | .add => .ok (some .add)
          | .sub => .ok (some .sub)
          | .mul => .ok (some .mul)
          | .div => .ok (some .div)
          | .mod => .ok (some .mod)
        let here <-
          match numOp? with
          | none => .ok []
          | some numOp => do
            let hty <- inferTyToHol 64 tm.subst opTy
            match holNumSafe? numOp hty lH rH with
            | some (kind, safe) => .ok [mk kind sp safe]
            | none => .error s!"HOL VC generation: `{numOp.name}` on unsupported type `{hty.render}`"
        .ok (lVCs ++ rVCs ++ here)
    | .call callee args _ sp => do
      let argVCs <- walkList args
      -- A function that creates containers has no HOL term, so no condition may depend on it.
      let argHs <- args.mapM fun a =>
        match a.makerValue? tm with
        | some (sp, ty) => do .ok (unknownFunction sp (<- inferTyToHol 64 tm.subst ty))
        | none => toH a
      let conditionFor (pc : FnPrecond) : Except String HolTerm := do
        let used <- freeVarNamesChecked 1024 pc.prop
        let opaqueArg (a : TExpr) : Bool :=
          (a.makerValue? tm).isSome || (tm.unknownCallbacks && tm.mayHoldFunction false 64 [] a.ty)
        if (pc.params.zip args).any (fun ((n, _), a) => used.contains n && opaqueArg a) then
          .error s!"HOL VC generation: the condition on `{pc.fnName}` depends on a function that can return something different on each call"
        pc.instantiate argHs
      let callVCs <-
        match callee with
        | .builtinRef op _ _ _ =>
          if op.requiresShellLayer then
            .error s!"HOL VC generation: shell IO builtin `{repr op}` is forbidden in Layer 1 `core`"
          else if args.length != op.arity then
            .error s!"HOL VC generation: arity mismatch calling builtin `{repr op}`"
          else if !opts.emitTrapVcs then .ok []
          else
            match op, argHs with
            | .assertCond, [condH] =>
              .ok [mk "assertion" sp condH]
            | .int32Quot, [a, b] | .int32Rem, [a, b] => .ok [mk "div_by_zero" sp (int32QuotSafe a b)]
            | .floatToFloat32, [a] | .float32FromFloat, [a] =>
              .ok [mk "float_finite" sp (.isFinite32 (.app (.const op.holName (.arrow .float holFloat32)) a))]
            | .float32Abs, [a] => .ok [mk "float_finite" sp (.isFinite32 (.float32Un "abs" a))]
            | .float32Sqrt, [a] =>
              .ok [mk "float_finite" sp (.and (.float32Le (.float32Lit "0.0" 0.0) a) (.isFinite32 (.float32Un "sqrt" a)))]
            | .float32ToFloat, [a] =>
              .ok [mk "float_finite" sp (.isFinite (.app (.const op.holName (.arrow holFloat32 .float)) a))]
            | .float32FromInt, [a] =>
              .ok [mk "float_finite" sp (.isFinite32 (.app (.const op.holName (.arrow .int holFloat32)) a))]
            | .floatMathUn false mop, [a] =>
              .ok [mk "float_finite" sp (.isFinite (.app (.const s!"Float.{floatMathUnName mop}" (.arrow .float .float)) a))]
            | .floatMathUn true mop, [a] => .ok [mk "float_finite" sp (.isFinite32 (.float32Un (floatMathUnName mop) a))]
            | .floatMathBin f32 .min, [a, b] | .floatMathBin f32 .max, [a, b] =>
              -- Both operands are evaluated. Either can be selected; don't
              -- drop the obligations for expressions producing them.
              let finite := if f32 then HolTerm.isFinite32 else HolTerm.isFinite
              .ok [mk "float_finite" sp (.and (finite a) (finite b))]
            | .floatMathBin false mop, [a, b] =>
              .ok [mk "float_finite" sp (.isFinite (.app (.app (.const s!"Float.{floatMathBinName mop}" (.arrow .float (.arrow .float .float))) a) b))]
            | .floatMathBin true mop, [a, b] => .ok [mk "float_finite" sp (.isFinite32 (.float32Bin (floatMathBinName mop) a b))]
            | .vecScale dim, [v, s] => .ok [mk "float_finite" sp (vecScaleSafe dim v s)]
            | .vecDot dim, [a, b] => .ok [mk "float_finite" sp (vecDotSafe dim a b)]
            | .vecLength dim, [v] => .ok [mk "float_finite" sp (vecLengthSafe dim v)]
            | .vec3Cross, [a, b] => .ok [mk "float_finite" sp (vec3CrossSafe a b)]
            | .intQuot, [a, b] | .intRem, [a, b] =>
              .ok [mk "div_by_zero" sp
                (.and (.neq b (.intLit 0))
                  (.not (.and (.eq a (.intLit i64Min)) (.eq b (.intLit (-1))))))]
            | .intShl w, [_, n] | .intLshr w, [_, n] | .intAshr w, [_, n]
            | .intRotl w, [_, n] | .intRotr w, [_, n] =>
              .ok [mk "invalid_shift" sp (.and (.le (.intLit 0) n) (.lt n (.intLit (Int.ofNat w.bitWidth))))]
            | .floatAbs, [a] => .ok [mk "float_finite" sp (.isFinite (.floatAbs a))]
            | .floatSqrt, [a] =>
              .ok [mk "float_finite" sp (.and (.floatLe (.floatLit "0.0" 0.0) a) (.isFinite (.floatSqrt a)))]
            | .floatFromInt, [a] => .ok [mk "float_finite" sp (.isFinite (.floatFromInt a))]
            | .arrayGet, [arr, idx] | .arraySet, [arr, idx, _] =>
              match holTermTy? 1024 arr with
              | some (.array ety) => .ok [mk "index_bounds" sp (.and (.le (.intLit 0) idx) (.lt idx (.arrLen ety arr)))]
              | _ => .error "HOL VC generation: `Array` operation argument must have Array type"
            | .arraySwap, [arr, i, j] =>
              match holTermTy? 1024 arr with
              | some (.array ety) =>
                .ok [mk "index_bounds" sp
                  (.and (.and (.le (.intLit 0) i) (.lt i (.arrLen ety arr)))
                        (.and (.le (.intLit 0) j) (.lt j (.arrLen ety arr))))]
              | _ => .error "HOL VC generation: `Array.swap` argument must have Array type"
            | .arenaGet, [arn, idH] =>
              match holTermTy? 1024 arn with
              | some (.arena ety) =>
                .ok [mk "handle_valid" sp
                  (.app (.app (.const "Arena.valid" (.arrow (.arena ety) (.arrow (.adt "ArenaId" [ety]) .bool))) arn) idH)]
              | _ => .error "HOL VC generation: `Arena.get` argument must have Arena type"
            | .gcArenaGet, [arn, idH] | .gcArenaSet, [arn, idH, _] =>
              match holTermTy? 1024 arn with
              | some (.adt "GcArena" [ety]) =>
                .ok [mk "handle_valid" sp
                  (.app (.app (.const "GcArena.valid" (.arrow (.adt "GcArena" [ety]) (.arrow (.adt "GcId" [ety]) .bool))) arn) idH)]
              | _ => .error "HOL VC generation: `GcArena` argument must have GcArena type"
            | .gcArenaCompact, [arn, rootsH, _, _] =>
              match holTermTy? 1024 arn with
              | some (.adt "GcArena" [ety]) =>
                .ok [mk "handle_valid" sp
                  (.app (.app (.const "GcArena.rootsValid" (.arrow (.adt "GcArena" [ety]) (.arrow (.array (.adt "GcId" [ety])) .bool))) arn) rootsH)]
              | _ => .error "HOL VC generation: `GcArena.compact` argument must have GcArena type"
            | .stringByteAt, [str, idx] | .strSliceByteAt, [str, idx] =>
              .ok [mk "index_bounds" sp (.and (.le (.intLit 0) idx) (.lt idx (.strLen str)))]
            | .stringSlice, [str, s, e] | .strSliceSub, [str, s, e] =>
              let isBnd (off : HolTerm) : HolTerm :=
                .app (.app (.const "String.isBoundary" (.arrow .string (.arrow .int .bool))) str) off
              .ok [mk "slice_bounds" sp
                (.and (.le (.intLit 0) s)
                  (.and (.le s e)
                    (.and (.le e (.strLen str))
                      (.and (isBnd s) (isBnd e)))))]
            | .sliceGet, [sl, idx] =>
              match holTermTy? 1024 sl with
              | some (.array ety) =>
                .ok [mk "index_bounds" sp (.and (.le (.intLit 0) idx) (.lt idx (.arrLen ety sl)))]
              | _ => .error "HOL VC generation: `Slice.get` argument must have Slice type"
            | .arraySlice, [arr, s, e] | .sliceSub, [arr, s, e] =>
              match holTermTy? 1024 arr with
              | some (.array ety) =>
                .ok [mk "slice_bounds" sp
                  (.and (.le (.intLit 0) s)
                    (.and (.le s e) (.le e (.arrLen ety arr))))]
              | _ => .error "HOL VC generation: `Array.slice`/`Slice.sub` argument must have Array/Slice type"
            | .arrayReplicate, [n, _] =>
              .ok [mk "index_bounds" sp (.le (.intLit 0) n)]
            | .arrayReplace, [arr, idx, _] =>
              match holTermTy? 1024 arr with
              | some (.array ety) =>
                .ok [mk "index_bounds" sp (.and (.le (.intLit 0) idx) (.lt idx (.arrLen ety arr)))]
              | _ => .error "HOL VC generation: `Array.replace` argument must have Array type"
            | op', _ =>
              if op'.canTrap then
                .error s!"HOL VC generation: unhandled trapping builtin `{repr op'}`"
              else .ok []
        | .topRef fnName _ _ _ =>
          match tm.functions.find? (fun f => f.name == fnName) with
          | none =>
            match opts.upstreamPreconds.find? (fun (cn, _) => cn == fnName) with
            | some (_, pc) =>
              if pc.params.length != argHs.length then
                .error s!"HOL VC generation: `requires {pc.fnName}` arity mismatch at call site"
              else do
                let instPre <- conditionFor pc
                .ok [mk s!"precondition_{pc.fnName}" sp instPre]
            | none =>
              if opts.upstreamVerifiedFns.contains fnName then .ok []
              else
                .error s!"HOL VC generation: calling imported function `{stripCanonPrefix fnName}` without verified cross-module contract is not supported in Layer 1 `core`"
          | some calleeFn =>
            if args.length != calleeFn.params.length then
              .error s!"HOL VC generation: arity mismatch calling `{calleeFn.displayName}`"
            else do
              let disp := calleeFn.displayName
              let preVCs : List RawVC <-
                match preconds.find? (fun p => p.fnName == disp) with
                | none => .ok []
                | some pc =>
                  if pc.params.length != argHs.length then
                    .error s!"HOL VC generation: `requires {disp}` arity mismatch at call site"
                  else do
                    let instPre <- conditionFor pc
                    .ok [mk s!"precondition_{disp}" sp instPre]
              let decVCs <-
                if !opts.emitDecreasesVcs then .ok []
                else
                  match callerDecH, calleeFn.decreases with
                  | some mCurr, some calleeDec => do
                    -- An independent helper may start with a larger counter.
                    -- Its own calls still need decreases; its preconditions
                    -- are checked above even when this edge is not recursive.
                    let recursive <- (opts.recursive caller.name fnName).mapError (·.message)
                    if !recursive then .ok []
                    else do
                      let calleeParamNames <-
                        ((List.range calleeFn.params.length).zip calleeFn.params).mapM fun (i, (p, _)) =>
                          match p with
                          | .var vn _ _ => .ok vn
                          | .wild _ _ | .unitLit _ => .ok s!"_p{i}"
                          | _ => .error s!"HOL VC generation: destructured parameter in `decreases` callee `{disp}` is not supported"
                      let calleeEnv := calleeParamNames.zip argHs
                      let mCall <- texprToHol 128 tm calleeEnv (calleeParamNames ++ usedNames) calleeDec
                      .ok [mk "decreases" sp
                        (.and (.le (.intLit 0) mCurr)
                          (.and (.le (.intLit 0) mCall) (.lt mCall mCurr)))]
                  | _, _ => .ok []
              .ok (preVCs ++ decVCs)
        | other =>
          collectExprVCsAux opts fuel' tm caller callerDecH preconds env allBinders extraBinders pathHyps other
      .ok (argVCs ++ callVCs)
    | .letIn binds body _ _ => do
      let (bindVCs, finalEnv, finalAll, finalExtra, finalHyps) <-
        binds.foldlM
          (fun (acc : List RawVC × List (String × HolTerm) × List (String × HolTy) × List (String × HolTy) × List HolTerm) b => do
            let (vcsAcc, curEnv, curAll, curExtra, curHyps) := acc
            let rVCs <- collectExprVCsAux opts fuel' tm caller callerDecH preconds curEnv curAll curExtra curHyps b.rhs
            let rH <- texprToHol 128 tm curEnv (curAll.map Prod.fst) b.rhs
            match b.pat with
            | .var vn _ _ =>
              .ok (vcsAcc ++ rVCs, (vn, rH) :: dropShadowed [vn] curEnv, curAll, curExtra, curHyps)
            | .wild _ _ | .unitLit _ =>
              .ok (vcsAcc ++ rVCs, curEnv, curAll, curExtra, curHyps)
            | .tuple subPats _ _ => do
              let entries <- extractTupleSubPats tm.subst subPats
              let used := curAll.map Prod.fst
              let (hps, nestedExtra, nestedHyps, nextEnv, _) <- bindIrrefSubPatsVC opts.logical 32 tm entries curEnv used
              let pTy <- inferTyToHol 64 tm.subst b.patTy
              let lhs := HolTerm.ctorApp "_Tuple" "_Tuple" (hps.map (fun (n, t) => .var n t)) pTy
              -- After tuple injection, rewrite the fresh variables to the
              -- known components, not the other way around.
              let eqHyp := match rH with
                | .ctorApp "_Tuple" .. => HolTerm.eq lhs rH
                | _ => HolTerm.eq rH lhs
              let allNew := hps ++ nestedExtra
              .ok (vcsAcc ++ rVCs, nextEnv, curAll ++ allNew, curExtra ++ allNew,
                curHyps ++ (if opts.logical then [] else paramTypeHypsFor hps) ++ [eqHyp] ++ nestedHyps)
            | .record tname rargs fieldPats _ _ _ => do
              let (rinfo, entries) <- extractRecordSubPats tm tname rargs fieldPats
              let used := curAll.map Prod.fst
              let (hps, nestedExtra, nestedHyps, nextEnv, _) <- bindIrrefSubPatsVC opts.logical 32 tm entries curEnv used
              let pTy <- inferTyToHol 64 tm.subst b.patTy
              let eqHyp := HolTerm.eq rH (.ctorApp (holQualifiedName rinfo.name) rinfo.displayName (hps.map (fun (n, t) => .var n t)) pTy)
              let allNew := hps ++ nestedExtra
              .ok (vcsAcc ++ rVCs, nextEnv, curAll ++ allNew, curExtra ++ allNew,
                curHyps ++ (if opts.logical then [] else paramTypeHypsFor hps) ++ [eqHyp] ++ nestedHyps)
            | _ => .error "HOL VC generation: unsupported destructuring pattern in `let` binding")
          ([], env, allBinders, extraBinders, pathHyps)
      let bodyVCs <- collectExprVCsAux opts fuel' tm caller callerDecH preconds finalEnv finalAll finalExtra finalHyps body
      .ok (bindVCs ++ bodyVCs)
    | .caseGuards guards _ _ => walkGuards env allBinders extraBinders pathHyps guards
    | .caseOf scrut scrutTy _ arms caseResTy caseSp => do
      if arms.isEmpty then
        .error "HOL VC generation: empty `case` expression"
      else match <- desugarTupleCase? tm.subst (env.map Prod.fst ++ usedNames) scrut scrutTy arms caseResTy caseSp with
      | some nested =>
        collectExprVCsAux opts fuel' tm caller callerDecH preconds env allBinders extraBinders pathHyps nested
      | none => do
        let scrutVCs <- collectExprVCsAux opts fuel' tm caller callerDecH preconds env allBinders extraBinders pathHyps scrut
        let sH <- toH scrut
        let hScrutTy <- inferTyToHol 64 tm.subst scrutTy
        -- Case 1: Single-arm tuple/record destructuring
        match arms with
        | [singleArm] =>
          match singleArm.pat with
          | .tuple subPats _ _ => do
            let entries <- extractTupleSubPats tm.subst subPats
            let (hps, nestedExtra, nestedHyps, armEnv, _) <- bindIrrefSubPatsVC opts.logical 32 tm entries env usedNames
            let eqHyp := HolTerm.eq sH (.ctorApp "_Tuple" "_Tuple" (hps.map (fun (n, t) => .var n t)) hScrutTy)
            let allNew := hps ++ nestedExtra
            let aVCs <- walkArm armEnv (allBinders ++ allNew) (extraBinders ++ allNew)
              (pathHyps ++ (if opts.logical then [] else paramTypeHypsFor hps) ++ [eqHyp] ++ nestedHyps) singleArm
            return scrutVCs ++ aVCs
          | .record tname rargs fieldPats _ _ _ => do
            let (rinfo, entries) <- extractRecordSubPats tm tname rargs fieldPats
            let (hps, nestedExtra, nestedHyps, armEnv, _) <- bindIrrefSubPatsVC opts.logical 32 tm entries env usedNames
            let eqHyp := HolTerm.eq sH (.ctorApp (holQualifiedName rinfo.name) rinfo.displayName (hps.map (fun (n, t) => .var n t)) hScrutTy)
            let allNew := hps ++ nestedExtra
            let aVCs <- walkArm armEnv (allBinders ++ allNew) (extraBinders ++ allNew)
              (pathHyps ++ (if opts.logical then [] else paramTypeHypsFor hps) ++ [eqHyp] ++ nestedHyps) singleArm
            return scrutVCs ++ aVCs
          | _ => pure ()
        | _ => pure ()
        -- Case 2: ADT constructor match (with optional trailing wildcard/variable catch-all)
        match hScrutTy with
        | .adt adtName adtArgs =>
          if isFixedWidthScalarAdt adtName then
            checkScalarCaseExhaustive hScrutTy arms
            let totalArms := arms.length
            let (armVCs, _) <-
              ((List.range totalArms).zip arms).foldlM
                (fun (acc : List RawVC × List HolTerm) (idx, arm) => do
                  let (vcsAcc, priorNegs) := acc
                  let isLast := idx + 1 == totalArms
                  let (matchHyps, nextNegs, armEnv) <-
                    match arm.pat with
                    | .fixedIntLit w n _ =>
                      let isLit := holNumEq hScrutTy sH (fixedIntHolLit w n)
                      .ok ([isLit], priorNegs ++ [.not isLit], env)
                    | .var vn _ _ =>
                      if isLast then .ok ([], priorNegs, (vn, sH) :: dropShadowed [vn] env)
                      else .error "HOL VC generation: variable pattern before final arm in scalar `case`"
                    | .wild _ _ =>
                      if isLast then .ok ([], priorNegs, env)
                      else .error "HOL VC generation: wildcard pattern before final arm in scalar `case`"
                    | _ => .error "HOL VC generation: unsupported pattern in fixed-width scalar `case`"
                  let existingHyps := pathHyps ++ priorNegs
                  let curHyps := existingHyps ++ matchHyps.filter (fun h => !existingHyps.any (alphaEq 1024 h))
                  let thisVCs <- walkArm armEnv allBinders extraBinders curHyps arm
                  .ok (vcsAcc ++ thisVCs, nextNegs))
                ([], [])
            .ok (scrutVCs ++ armVCs)
          else
          let isCtorOrCatchAll :=
            arms.any (fun a => match a.pat with | .ctor _ _ _ _ _ _ => true | _ => false)
          if isCtorOrCatchAll then
            let adtInfo <-
              match findAdtByHolName tm adtName with
              | some info => .ok info
              | none => .error s!"HOL VC generation: unknown ADT `{adtName}` in `case`"
            if adtArgs.length != adtInfo.typeParams.length then
              .error s!"HOL VC generation: ADT `{adtName}` type-argument arity mismatch"
            else do
              let (ctorGroups, catchAll?) <- groupAdtCaseArms adtName arms
              let tyMap := (adtInfo.typeParams.map (fun id => s!"a{id}")).zip adtArgs
              let armVCs <- adtInfo.ctors.foldlM (fun acc cdef => do
                let rawFieldTys <- cdef.fieldTys.mapM (inferTyToHol 64 [])
                let instFieldTys <- rawFieldTys.mapM (substHolTyExport 64 tyMap)
                match ctorGroups.find? (fun (cn, _) => cn == cdef.name) with
                | some (_, [(subPats, arm)]) =>
                  if subPats.length != instFieldTys.length then
                    .error s!"HOL VC generation: arity mismatch on constructor `{cdef.name}`"
                  else if subPats.all (isIrrefPat 32) then do
                    let (hps, nestedExtra, nestedHyps, armEnv, _) <- bindIrrefSubPatsVC opts.logical 32 tm (subPats.zip instFieldTys) env usedNames
                    let ctorTerm := HolTerm.ctorApp adtName cdef.name (hps.map (fun (n, t) => .var n t)) hScrutTy
                    let curHyps := pathHyps ++ (if opts.logical then [] else paramTypeHypsFor hps) ++ [.eq sH ctorTerm] ++ nestedHyps
                    let allNew := hps ++ nestedExtra
                    let vs <- walkArm armEnv (allBinders ++ allNew) (extraBinders ++ allNew) curHyps arm
                    .ok (acc ++ vs)
                  else do
                    let dummyEntries := instFieldTys.map (fun it => (none, it))
                    let (hps, _, _) := allocFlatBinders dummyEntries env usedNames
                    let ctorTerm := HolTerm.ctorApp adtName cdef.name (hps.map (fun (n, t) => .var n t)) hScrutTy
                    let baseEnv :=
                      match catchAll? with
                      | some defArm =>
                        match defArm.pat with
                        | .var vn _ _ => (vn, ctorTerm) :: dropShadowed [vn] env
                        | _ => env
                      | none => env
                    let innerEnv := (hps.map fun (n, t) => (n, HolTerm.var n t)) ++ baseEnv
                    let curHyps := pathHyps ++ (if opts.logical then [] else paramTypeHypsFor hps) ++ [.eq sH ctorTerm]
                    let innerCase <- buildNestedSingleColCase cdef.name instFieldTys [(subPats, arm)] catchAll? hps caseResTy (Span.point { offset := 0, line := 1, col := 1 })
                    let vs <- collectExprVCsAux opts fuel' tm caller callerDecH preconds innerEnv (allBinders ++ hps) (extraBinders ++ hps) curHyps innerCase
                    .ok (acc ++ vs)
                | some (_, ctorGroup) => do
                  let dummyEntries := instFieldTys.map (fun it => (none, it))
                  let (hps, _, _) := allocFlatBinders dummyEntries env usedNames
                  let ctorTerm := HolTerm.ctorApp adtName cdef.name (hps.map (fun (n, t) => .var n t)) hScrutTy
                  let baseEnv :=
                    match catchAll? with
                    | some defArm =>
                      match defArm.pat with
                      | .var vn _ _ => (vn, ctorTerm) :: dropShadowed [vn] env
                      | _ => env
                    | none => env
                  let innerEnv := (hps.map fun (n, t) => (n, HolTerm.var n t)) ++ baseEnv
                  let curHyps := pathHyps ++ (if opts.logical then [] else paramTypeHypsFor hps) ++ [.eq sH ctorTerm]
                  let innerCase <- buildNestedSingleColCase cdef.name instFieldTys ctorGroup catchAll? hps caseResTy (Span.point { offset := 0, line := 1, col := 1 })
                  let vs <- collectExprVCsAux opts fuel' tm caller callerDecH preconds innerEnv (allBinders ++ hps) (extraBinders ++ hps) curHyps innerCase
                  .ok (acc ++ vs)
                | none =>
                  match catchAll? with
                  | none =>
                    .error s!"HOL VC generation: non-exhaustive ADT `case` on `{adtName}` (missing `{cdef.name}`)"
                  | some defArm =>
                    let dummyEntries := instFieldTys.map (fun it => (none, it))
                    let (hps, _, _) := allocFlatBinders dummyEntries env usedNames
                    let ctorTerm := HolTerm.ctorApp adtName cdef.name (hps.map (fun (n, t) => .var n t)) hScrutTy
                    let defEnv :=
                      match defArm.pat with
                      | .var vn _ _ => (vn, ctorTerm) :: dropShadowed [vn] env
                      | _ => env
                    let curHyps := pathHyps ++ (if opts.logical then [] else paramTypeHypsFor hps) ++ [.eq sH ctorTerm]
                    let vs <- walkArm defEnv (allBinders ++ hps) (extraBinders ++ hps) curHyps defArm
                    .ok (acc ++ vs)) []
              return scrutVCs ++ armVCs
          else
            match arms with
            | [single] =>
              match single.pat with
              | .wild _ _ => do
                let vs <- walkArm env allBinders extraBinders pathHyps single
                return scrutVCs ++ vs
              | .var vn _ _ => do
                let vs <- walkArm ((vn, sH) :: dropShadowed [vn] env) allBinders extraBinders pathHyps single
                return scrutVCs ++ vs
              | _ => .error s!"HOL VC generation: unsupported pattern on ADT `{adtName}`"
            | _ => .error s!"HOL VC generation: unsupported multi-arm non-constructor pattern on ADT `{adtName}`"
        | _ =>
          -- Case 3: Scalar `Bool`/`Int`/`Char`/`Unit` `case` (fail-closed exhaustiveness)
          checkScalarCaseExhaustive hScrutTy arms
          let totalArms := arms.length
          let (armVCs, _) <-
            ((List.range totalArms).zip arms).foldlM
              (fun (acc : List RawVC × List HolTerm) (idx, arm) => do
                let (vcsAcc, priorNegs) := acc
                let isLast := idx + 1 == totalArms
                let (matchHyps, nextNegs, armEnv) <-
                  match arm.pat with
                  | .boolLit true _ => .ok ([sH], priorNegs ++ [HolTerm.not sH], env)
                  | .boolLit false _ => .ok ([HolTerm.not sH], priorNegs ++ [sH], env)
                  | .intLit n _ => .ok ([HolTerm.eq sH (.intLit n)], priorNegs ++ [HolTerm.neq sH (.intLit n)], env)
                  | .fixedIntLit w n _ =>
                    let isLit := holNumEq hScrutTy sH (fixedIntHolLit w n)
                    .ok ([isLit], priorNegs ++ [.not isLit], env)
                  | .charLit c _ =>
                    .ok ([HolTerm.eq sH (.charLit c)], priorNegs ++ [HolTerm.neq sH (.charLit c)], env)
                  | .var vn _ _ =>
                    if isLast then .ok ([], priorNegs, (vn, sH) :: dropShadowed [vn] env)
                    else .error "HOL VC generation: variable pattern before final arm in scalar `case`"
                  | .wild _ _ | .unitLit _ =>
                    if isLast then .ok ([], priorNegs, env)
                    else .error "HOL VC generation: wildcard/unit pattern before final arm in scalar `case`"
                  | _ => .error "HOL VC generation: unsupported pattern in scalar `case`"
                let existingHyps := pathHyps ++ priorNegs
                let curHyps := existingHyps ++ matchHyps.filter (fun h => !existingHyps.any (alphaEq 1024 h))
                let thisVCs <- walkArm armEnv allBinders extraBinders curHyps arm
                .ok (vcsAcc ++ thisVCs, nextNegs))
              ([], [])
          .ok (scrutVCs ++ armVCs)

/-- Default single-module strict Layer 1 `core` VC collector (preserves verified theorems). -/
def collectExprVCs (fuel : Nat) (tm : TModule) (caller : TFn) (callerDecH : Option HolTerm)
    (preconds : List FnPrecond) (env : List (String × HolTerm))
    (allBinders : List (String × HolTy)) (extraBinders : List (String × HolTy))
    (pathHyps : List HolTerm) (e : TExpr) : Except String (List RawVC) :=
  collectExprVCsAux { recursive := recursiveCalls tm } fuel tm caller callerDecH preconds env
    allBinders extraBinders pathHyps e

/-- A container maker takes the hidden identity as its first parameter. -/
def addIdentityParam (tm : TModule) (f : TFn) (params : List (String × HolTy)) : List (String × HolTy) :=
  if tm.containerMakers.contains f.name then (identityParam, identityTy) :: params else params

/-- Creations are told apart by source position, so two of them must not share one. -/
def checkMakerSites (tm : TModule) (f : TFn) : Except String Unit :=
  if hasDupStrings (f.body.makerSites tm 512) then
    .error s!"HOL export: internal invariant failure — two container creations in `{f.displayName}` share a source position"
  else if f.decreases.any (fun d => !(d.makerSites tm 512).isEmpty) then
    .error s!"HOL export: the `decreases` measure of `{f.displayName}` cannot create a container or call a function it is given"
  else .ok ()

/-- Translate a top-level function's parameters & body into a closed `HolFnDef`
    (supporting flat var/wild/tuple/record destructuring parameters, fail-closed otherwise).
    If `f` is recursive with `decreases` AND has a `requires` precondition in `preconds`,
    attaches the instantiated precondition to `HolFnDef.precond?` so `Thm.defUnfold` cannot
    unfold `f` outside its proven terminating domain! -/
def exportFnDef (tm : TModule) (preconds : List FnPrecond := []) (f : TFn) : Except String HolFnDef := do
  checkMakerSites tm f
  let hRet <- inferTyToHol 64 tm.subst f.retTy
  let initUsed := f.params.foldl (fun acc (p, _) => acc ++ collectFlatPatVarNames p) []
  let (hParams, wrapsRev, finalEnv, finalUsed) <-
    ((List.range f.params.length).zip f.params).foldlM
      (fun (acc : List (String × HolTy) × List (HolTerm -> HolTerm) × List (String × HolTerm) × List String) (idx, (p, pty)) => do
        let (paramsAcc, ws, curEnv, curUsed) := acc
        let hty <- inferTyToHol 64 tm.subst pty
        match p with
        | .var vn _ _ =>
          .ok (paramsAcc ++ [(vn, hty)], ws, dropShadowed [vn] curEnv,
            if curUsed.contains vn then curUsed else vn :: curUsed)
        | .wild _ _ | .unitLit _ =>
          let pn := freshBinder s!"_p{idx}" curUsed
          .ok (paramsAcc ++ [(pn, hty)], ws, dropShadowed [pn] curEnv, pn :: curUsed)
        | .tuple subPats _ _ => do
          let entries <- extractTupleSubPats tm.subst subPats
          let pn := freshBinder s!"_p{idx}" curUsed
          let (hps, innerWrap, nextEnv, nextUsed) <- bindIrrefSubPatsHol 32 tm entries hRet curEnv (pn :: curUsed)
          let w : HolTerm -> HolTerm := fun inner =>
            .matchCtor (.var pn hty) "_Tuple" [("_Tuple", hps, innerWrap inner)] hRet
          .ok (paramsAcc ++ [(pn, hty)], w :: ws, nextEnv, nextUsed)
        | .record tname rargs fieldPats _ _ _ => do
          let (rinfo, entries) <- extractRecordSubPats tm tname rargs fieldPats
          let pn := freshBinder s!"_p{idx}" curUsed
          let (hps, innerWrap, nextEnv, nextUsed) <- bindIrrefSubPatsHol 32 tm entries hRet curEnv (pn :: curUsed)
          let w : HolTerm -> HolTerm := fun inner =>
            .matchCtor (.var pn hty) (holQualifiedName rinfo.name) [(rinfo.displayName, hps, innerWrap inner)] hRet
          .ok (paramsAcc ++ [(pn, hty)], w :: ws, nextEnv, nextUsed)
        | _ => .error s!"HOL export: unsupported parameter pattern in function `{f.displayName}`")
      ([], [], [], initUsed)
  let rawBody <- texprToHol 256 tm finalEnv finalUsed f.body
  let hBody := wrapsRev.foldl (fun acc w => w acc) rawBody
  let defParams := addIdentityParam tm f hParams
  let paramNames := defParams.map Prod.fst
  if hasDupStrings paramNames then
    .error s!"HOL export: duplicate parameter name in function `{f.displayName}`"
  else do
    let freeInBody <- freeVarNamesChecked 1024 hBody
    match freeInBody.find? (fun v => !paramNames.contains v) with
    | some badVar =>
      .error s!"HOL export: internal invariant failure — unbound free variable `{badVar}` in exported body of `{f.displayName}`"
    | none => do
      let guard? <-
        if f.decreases.isSome then
          match preconds.find? (fun p => p.fnName == f.displayName) with
          | none => .ok none
          | some pc =>
            if pc.params.length != hParams.length then
              .error s!"HOL export: `requires {f.displayName}` arity mismatch"
            else do
              let instPre <- pc.instantiate (hParams.map (fun (n, t) => .var n t))
              .ok (some instPre)
        else .ok none
      .ok { name := f.displayName, params := defParams, retTy := hRet, body := hBody, precond? := guard? }

/-- Recompute only the logical descent conditions, without machine ranges,
    call-site conditions or trap checks. The only possible entry premise is
    the very guard attached by `Thm.defUnfold` to the equation. -/
private def logicalDescent (tm : TModule) (ctx : VCContext) (f : TFn) (params : List (String × HolTy))
    (measure : HolTerm) (domain : List HolTerm) : Except String (List RawVC) := do
  let logical := { ctx with logical := true, entryAdts := [], emitTrapVcs := false
                            emitDecreasesVcs := true, upstreamPreconds := [] }
  let vcs ← collectExprVCsAux logical 512 tm f (some measure) [] [] params [] domain f.body
  return vcs.filter (·.kind == "decreases")

/-- A sketch need not supply any termination proofs. Permit equations only
    when the kernel can independently prove the measure decreases. Never
    accept undischarged assumptions or an answer for another goal. -/
def certifiedDescent (prove : HolTerm → Except String Thm) (params : List (String × HolTy)) (vc : RawVC) : Bool :=
  let goal := HolTerm.mkForalls (params ++ vc.extraBinders) (HolTerm.mkImps vc.hyps vc.prop)
  match freeVarNamesChecked 1024 goal, prove goal with
  | .ok [], .ok h => h.hyps.isEmpty && alphaEq 1024 h.concl goal
  | _, _ => false

private def independentDescent (tm : TModule) (ctx : VCContext) (f : TFn) (d : HolFnDef)
    (prove : HolTerm → Except String Thm := tacticArith []) : Bool :=
  go.getD false
where
  go : Option Bool := do
    let measure ← f.decreases
    guard (f.params.all (fun (p, _) => p matches .var .. | .wild .. | .unitLit ..) &&
      f.params.length == d.params.length)
    let m ← (texprToHol 128 tm [] (d.params.map Prod.fst) measure).toOption
    let dec ← (logicalDescent tm ctx f d.params m d.precond?.toList).toOption
    return !dec.isEmpty && dec.all (certifiedDescent prove d.params)

/-- A plain loop can have an unconditional equation even when avoiding a
    runtime trap needs a condition. Never remove a `requires` guard. -/
private def independentCounter? (tm : TModule) (ctx : VCContext) (pcs : List FnPrecond)
    (d : HolFnDef) : Option HolFnDef := do
  guard (d.precond?.isSome && ctx.emitDecreasesVcs && tm.layer == .core &&
    pcs.any (fun p => p.fnName == d.name && p.trapOnly))
  let f <- tm.functions.find? (fun f => f.displayName == d.name)
  let some (.localVar ..) := f.decreases | none
  guard (tm.functions.all fun g => g.name == f.name ||
    (ctx.recursive g.name f.name).toOption == some false || (ctx.recursive f.name g.name).toOption == some false)
  let plain := {d with precond? := none}
  guard (independentDescent tm ctx f plain)
  return plain

/-- Preserve the order and names of strict obligations. The path traversals
    must agree on every recursive call. A recursive callee with destructured
    parameters is already rejected by the call-site checker. -/
private def logicalObligations (tm : TModule) (ctx : VCContext) (f : TFn)
    (params : List (String × HolTy)) (m : Option HolTerm) (domain : List HolTerm)
    (vcs : List RawVC) : Except String (List RawVC) := do
  if !vcs.any (·.kind == "decreases") then return vcs
  let some measure := m | throw "HOL export: missing termination measure"
  let dec ← logicalDescent tm ctx f params measure domain
  let (out, rest) ← vcs.foldlM (fun (acc, remaining) vc => do
    if vc.kind != "decreases" then return (vc :: acc, remaining)
    match remaining with
    | v :: vs =>
      if v.span != vc.span then throw "HOL export: mismatched recursive call"
      return (v :: acc, vs)
    | [] => throw "HOL export: missing logical descent check") ([], dec)
  if !rest.isEmpty then throw "HOL export: unmatched logical descent check"
  return out.reverse

/-- In a sketch a `traps_unless` is not a caller obligation. It can still
    delimit the domain of a *logical* equation. Retry only opaque definitions,
    and only release an equation with the exact hypothesis used in the proof. -/
def HolModuleExport.retryDescent (ex : HolModuleExport) (tm : TModule) (opts : HolExportOpts)
    (pcs : List FnPrecond) (prove? : Option (HolTerm → Except String Thm)) : HolModuleExport :=
  if ex.opaqueRecursion.isEmpty || (prove?.isNone && !pcs.any (·.trapOnly)) then ex else
  let tm := tm.withContainerMakers opts.upstreamMakers
  let ctx : VCContext := { toHolExportOpts := opts, recursive := recursiveCalls tm }
  let guarded := ex.opaqueRecursion.filterMap fun name => do
    let f ← tm.functions.find? (·.displayName == name)
    let d ← ex.theory.findDef name
    if prove?.any (independentDescent tm ctx f d ·) then return (name, d)
    let pc ← pcs.find? fun p => p.trapOnly && p.fnName == name
    let domain ← (pc.instantiate (d.params.map fun (n, t) => .var n t)).toOption
    let candidate := { d with precond? := some domain }
    guard (independentDescent tm ctx f candidate || prove?.any (independentDescent tm ctx f candidate ·))
    return (name, candidate)
  let defs := ex.theory.defs.map fun d => (guarded.lookup d.name).getD d
  { ex with theory := {ex.theory with defs}
            opaqueRecursion := ex.opaqueRecursion.filter (fun n => (guarded.lookup n).isNone) }

/-- `exportModuleToHolWithOpts` for a module whose `containerMakers` are already filled in. -/
def exportMarkedModule (tm : TModule) (preconds : List FnPrecond := [])
    (opts : HolExportOpts := {}) : Except String HolModuleExport := do
  -- Reject colliding visible ADT/record display names (plus any actually referenced opaque external
  -- types), visible constructor names, or local function names (fail-closed!).
  -- Opaque external types (`isOpaqueExternal = true`) never leak their private constructors/fields
  -- into `HolTheory` and never trigger false collisions on unexported internal types (`Slot`/`Node`).
  let visibleAdts0 := tm.adts.filter (fun a => !a.isOpaqueExternal)
  let visibleRecs := tm.records.filter (fun r => !r.isOpaqueExternal)
  -- A user type may reuse a prelude constructor name (`data Token = Ident Int | Eof` next to `IoError.Eof`).
  -- HOL terms name constructors without a scope, so drop a shadowed prelude ADT the module never mentions;
  -- if the module uses both, the collision check below still fails closed.
  let userAdts := visibleAdts0.filter (fun a => !a.isBuiltin)
  let userRefs := collectReferencedConNames tm userAdts visibleRecs
  let userCtorNames := userAdts.flatMap (fun a => a.ctors.map (·.name)) ++ visibleRecs.map RecordInfo.displayName
  let userTypeNames := userAdts.map AdtInfo.displayName ++ visibleRecs.map RecordInfo.displayName
  let visibleAdts := visibleAdts0.filter fun a =>
    !a.isBuiltin || userRefs.contains a.name ||
      !(userTypeNames.contains a.displayName || a.ctors.any (fun c => userCtorNames.contains c.name))
  let visCanonNames := visibleAdts.map AdtInfo.name ++ visibleRecs.map RecordInfo.name
  let refConNames := collectReferencedConNames tm visibleAdts visibleRecs
  let extraOpaqueNames := refConNames.filter (fun cn => !visCanonNames.contains cn)
  let allTypeDisplayNames :=
    visibleAdts.map AdtInfo.displayName ++ visibleRecs.map RecordInfo.displayName ++ extraOpaqueNames.map stripCanonPrefix
  let allCtorNames :=
    (visibleAdts.flatMap (fun a => a.ctors.map (·.name))) ++ visibleRecs.map RecordInfo.displayName
  let allFnDisplayNames := tm.functions.map (·.displayName)
  -- HOL names an imported function `Mod.fn`, which for these modules is also the name of a built-in function.
  if builtinNamespaceNames.contains tm.name then
    .error s!"HOL export: module `{tm.name}` has the name of a built-in, and proofs could not tell their functions apart; rename the module"
  else if hasDupStrings allTypeDisplayNames then
    .error "HOL export: ambiguous colliding ADT/record display name across local and imported types"
  else if hasDupStrings allCtorNames then
    .error "HOL export: ambiguous colliding constructor/record name across local and imported types"
  else if hasDupStrings allFnDisplayNames then
    .error "HOL export: duplicate local function display name"
  else do
    let holAdts <- do
      let a <- visibleAdts.mapM adtInfoToHol
      let r <- visibleRecs.mapM recordInfoToHol
      .ok (a ++ r)
    let holDefs <- tm.functions.mapM (exportFnDef tm preconds)
    let ctx : VCContext := { toHolExportOpts := opts
                             entryAdts := holAdts
                             recursive := recursiveCalls tm }
    let obligations <-
      if tm.layer != .core then .ok []
      else
        tm.functions.foldlM (fun acc f => do
          let initUsed := f.params.foldl (fun accU (p, _) => accU ++ collectFlatPatVarNames p) []
          let (hParams, initExtra, initEnv, paramHyps, _) <-
            ((List.range f.params.length).zip f.params).foldlM
              (fun (st : List (String × HolTy) × List (String × HolTy) × List (String × HolTerm) × List HolTerm × List String) (idx, (p, pty)) => do
                let (paramsAcc, extraAcc, curEnv, hypsAcc, curUsed) := st
                let hty <- inferTyToHol 64 tm.subst pty
                match p with
                | .var vn _ _ =>
                  .ok (paramsAcc ++ [(vn, hty)], extraAcc, dropShadowed [vn] curEnv,
                    hypsAcc ++ entryParamTypeHypsFor [(vn, hty)],
                    if curUsed.contains vn then curUsed else vn :: curUsed)
                | .wild _ _ | .unitLit _ =>
                  let pn := freshBinder s!"_p{idx}" curUsed
                  .ok (paramsAcc ++ [(pn, hty)], extraAcc, dropShadowed [pn] curEnv,
                    hypsAcc ++ entryParamTypeHypsFor [(pn, hty)], pn :: curUsed)
                | .tuple subPats _ _ => do
                  let entries <- extractTupleSubPats tm.subst subPats
                  let pn := freshBinder s!"_p{idx}" curUsed
                  let (hps, nestedExtra, nestedHyps, nextEnv, nextUsed) <- bindIrrefSubPatsVC false 32 tm entries curEnv (pn :: curUsed)
                  let eqHyp := HolTerm.eq (.var pn hty) (.ctorApp "_Tuple" "_Tuple" (hps.map (fun (n, t) => .var n t)) hty)
                  .ok (paramsAcc ++ [(pn, hty)], extraAcc ++ hps ++ nestedExtra, nextEnv,
                    hypsAcc ++ entryParamTypeHypsFor ((pn, hty) :: hps) ++ [eqHyp] ++ nestedHyps, nextUsed)
                | .record tname rargs fieldPats _ _ _ => do
                  let (rinfo, entries) <- extractRecordSubPats tm tname rargs fieldPats
                  let pn := freshBinder s!"_p{idx}" curUsed
                  let (hps, nestedExtra, nestedHyps, nextEnv, nextUsed) <- bindIrrefSubPatsVC false 32 tm entries curEnv (pn :: curUsed)
                  let eqHyp := HolTerm.eq (.var pn hty) (.ctorApp (holQualifiedName rinfo.name) rinfo.displayName (hps.map (fun (n, t) => .var n t)) hty)
                  .ok (paramsAcc ++ [(pn, hty)], extraAcc ++ hps ++ nestedExtra, nextEnv,
                    hypsAcc ++ entryParamTypeHypsFor ((pn, hty) :: hps) ++ [eqHyp] ++ nestedHyps, nextUsed)
                | _ => .error s!"HOL VC generation: unsupported parameter pattern in `{f.displayName}`")
              ([], [], [], [], initUsed)
          if hasDupStrings (hParams.map Prod.fst) then
            .error s!"HOL VC generation: duplicate parameter name in `{f.displayName}`"
          else do
            let preHyps : List HolTerm <-
              match preconds.find? (fun p => p.fnName == f.displayName) with
              | none => .ok []
              | some pc =>
                if pc.params.length != hParams.length then
                  .error s!"HOL VC generation: `requires {f.displayName}` arity mismatch"
                else do
                  let instPre <- pc.instantiate (hParams.map (fun (n, t) => .var n t))
                  .ok [instPre]
            let baseHyps := paramHyps ++ preHyps
            let initAll := hParams ++ initExtra
            let (callerDecH, decMeasureVCs) <-
              match f.decreases with
              | none => .ok (none, [])
              | some decExpr => do
                let mEntry <- texprToHol 128 tm initEnv (initAll.map Prod.fst) decExpr
                let dVCs <- collectExprVCsAux ctx 512 tm f none preconds initEnv initAll initExtra baseHyps decExpr
                .ok (some mEntry, dVCs)
            let bodyVCs <- collectExprVCsAux ctx 512 tm f callerDecH preconds initEnv initAll initExtra baseHyps f.body
            let rawVCs ← logicalObligations tm ctx f hParams callerDecH preHyps
              ((decMeasureVCs ++ bodyVCs).map (RawVC.withEntryFields holAdts initAll))
            let numbered <-
              ((List.range rawVCs.length).zip rawVCs).mapM fun (idx, rvc) => do
                let vcName := s!"{f.displayName}_{rvc.kind}_{idx + 1}"
                let openGoal := HolTerm.mkForalls (hParams ++ rvc.extraBinders) (HolTerm.mkImps rvc.hyps rvc.prop)
                -- The function's own identity is arbitrary, so it is a constant nothing is known about.
                let closedGoal <- substTermChecked 1024 identityParam (.const identityParam identityTy) openGoal
                let strayFvs <- freeVarNamesChecked 1024 closedGoal
                if !strayFvs.isEmpty then
                  .error s!"HOL VC generation: internal invariant failure — unclosed VC `{vcName}` has free vars {strayFvs}"
                else
                  .ok { name := vcName, fnName := f.displayName, kind := rvc.kind
                      , span := rvc.span, goal := closedGoal : ProofObligation }
            .ok (acc ++ numbered)) []
    let defs := holDefs.map fun d => (independentCounter? tm ctx preconds d).getD d
    let unchecked := if opts.emitDecreasesVcs && tm.layer == .core then [] else
      (tm.functions.zip defs).filterMap fun (f, d) =>
        if f.decreases.isSome && !independentDescent tm ctx f d then some d.name else none
    .ok { moduleName := tm.name
        , opaqueRecursion := unchecked
        , layer := tm.layer
        , theory := { adts := holAdts ++ vectorAdts, defs := defs ++ numericDefs
                      opaqueTypes := extraOpaqueNames.map holQualifiedName }
        , obligations := obligations }

/-- Export a typechecked `TModule` to `HolModuleExport` under `HolExportOpts` (Stage 8 modular
    verification & opt-in `[verify] no_traps_in_core`). -/
def exportModuleToHolWithOpts (tm : TModule) (preconds : List FnPrecond := [])
    (opts : HolExportOpts := {}) : Except String HolModuleExport :=
  exportMarkedModule ({ tm with unknownCallbacks := opts.unknownCallbacks }.withContainerMakers opts.upstreamMakers) preconds opts

/-- Export a typechecked `TModule` to `HolModuleExport` (`HolTheory` + automatic `ProofObligation`s).
    **Fail-closed:** returns `.error` if any construct cannot be soundly translated or verified.
    For Layer 1 (`core`), emits all trap-freedom, `decreases` (body + measure), and call-site precondition VCs.
    For Layer 2 (`format`), exports definitions soundly with zero mandatory VCs. -/
def exportModuleToHol (tm : TModule) (preconds : List FnPrecond := []) :
    Except String HolModuleExport :=
  exportModuleToHolWithOpts tm preconds {}

/-- Fail-closed expression walk checking whether `e` calls or references any `requires`-guarded
    upstream `core` function (returns a boundary violation at fuel 0 rather than failing open). -/
def findRequiresBoundaryViolationExpr (fnSpan : Span)
    (upstreamPreconds : List (String × FnPrecond)) : Nat -> TExpr -> Option (String × Span)
  | 0, _ => some ("<expression depth exceeded while checking requires boundary>", fnSpan)
  | fuel' + 1, e =>
    let go := findRequiresBoundaryViolationExpr fnSpan upstreamPreconds fuel'
    match e with
    | .topRef fnName _ _ sp =>
      match upstreamPreconds.find? (fun (cn, _) => cn == fnName) with
      | some (_, pc) => some (pc.fnName, sp)
      | none => none
    | .ctorVal _ _ _ args _ _ | .tupleLit args _ _ | .arrayLit args _ _ _ =>
      args.findSome? go
    | .recordLit _ _ fs _ _ => fs.findSome? (fun (_, v) => go v)
    | .fieldAccess t _ _ _ _ _ _ _ | .borrow t _ _ | .copyExpr t _ _ _ | .unary _ t _ _ =>
      go t
    | .recordUpdate b _ _ us _ _ =>
      (go b).orElse fun _ => us.findSome? (fun (_, v) => go v)
    | .lambda _ body _ _ => go body
    | .call callee args _ _ =>
      (go callee).orElse fun _ => args.findSome? go
    | .binary _ l r _ _ _ =>
      (go l).orElse fun _ => go r
    | .letIn bs body _ _ =>
      (bs.findSome? (fun b => go b.rhs)).orElse fun _ => go body
    | .caseOf s _ _ arms _ _ =>
      (go s).orElse fun _ =>
        arms.findSome? fun a =>
          match a.body with
          | some b => go b
          | none => a.guards.findSome? fun g =>
              (g.cond.bind go).orElse fun _ => go g.body
    | .caseGuards gs _ _ =>
      gs.findSome? fun g =>
        (g.cond.bind go).orElse fun _ => go g.body
    | _ => none

/-- Strict `requires` boundary check for unverified Layer 2 (`format`) and Layer 3 (`shell`) modules:
    returns the first forbidden call or first-class reference to an upstream `requires`-guarded
    `core` function (SPEC.md Section 7). -/
def findRequiresBoundaryViolation (tm : TModule) (upstreamPreconds : List (String × FnPrecond)) :
    Option (String × Span) :=
  if upstreamPreconds.isEmpty then none
  else tm.functions.findSome? (fun f => findRequiresBoundaryViolationExpr f.span upstreamPreconds 512 f.body)

/-- Pretty-print a `HolModuleExport` for inspection (`xylem export-hol`). -/
def HolModuleExport.render (exp : HolModuleExport) : String :=
  let header := s!"-- Exported HOL theory for `{exp.moduleName}` (layer: {exp.layer.name})"
  let ownDefs := exp.theory.defs.filter fun d => !numericDefs.any (·.name == d.name)
  let defLines := ownDefs.map fun d =>
    let ps := d.params.map (fun (n, t) => s!"({n} : {t.render})")
    s!"def {d.name} {String.intercalate " " ps} : {d.retTy.render} =\n  {d.body.render}"
  let vcLines := exp.obligations.map fun vc =>
    s!"obligation {vc.name} [{vc.kind}] :\n  {vc.goal.render}"
  String.intercalate "\n\n" (header :: defLines ++ vcLines) ++ "\n"

end Xylem.Core
