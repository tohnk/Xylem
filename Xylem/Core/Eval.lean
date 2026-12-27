import Xylem.Core.CoreIr
import Xylem.Core.Int64

namespace Xylem.Core

/-!
Pure, total Core IR reference interpreter (Milestone 3).
- Exhaustively matches every Core IR constructor (zero `_ =>` wildcards).
- Implements exact trapping `Int`, finite-only `Float`, checked `Byte`/`Char`, valid UTF-8
  `String` (strict RFC 3629 `String.fromUtf8` returning `Result`), contiguous `Array a`
  with OOB trapping, `Arena a`, tuples, records (including functional semantics for in-place
  `recordSetInPlace`), ADTs, uniform closures, borrows, `cloneVal`, `dropVal`, `freeShallow`.
- Layer 3 IO (`Console`/`File`) and Layer 4 `foreign` calls return `.internalError` in the pure
  evaluator (they are tested via native compiled binaries under `-O3` and `ASan+UBSan`).
-/

inductive Val where
  | int (n : Int)
  | byte (n : Nat)
  | float (f : Float)
  | bool (b : Bool)
  | char (c : Char)
  | string (s : String)
  | unit
  | array (elems : List Val)
  | arena (uid : Int) (elems : List Val)
  | arenaId (uid : Int) (idx : Int)
  | slotMap (uid : Int) (slots : List (Int × Option Val)) (freeList : List Nat) (liveLen : Nat)
  | slotId (uid : Int) (idx : Int) (gen : Int)
  | secondaryMap (uid : Int) (slots : List (Int × Option Val)) (liveLen : Nat)
  | gcArena (uid : Int) (elems : List Val)
  | gcId (uid : Int) (idx : Int)
  | gcRemapFn (oldUid : Int) (newUid : Int) (fwd : List (Nat × Nat))
  | tuple (elems : List Val)
  | record (monoName : String) (fields : List Val)
  | ctor (monoName : String) (tag : Nat) (fields : List Val)
  | closure (cloFnName : String) (captures : List Val)
  deriving Repr, BEq

def Val.render : Val -> String
  | .int n => toString n
  | .byte n => toString n
  | .float f => toString f
  | .bool true => "True"
  | .bool false => "False"
  | .char c => s!"'{c}'"
  | .string s => s
  | .unit => "()"
  | .array es => "[" ++ String.intercalate ", " (es.map Val.render) ++ "]"
  | .arena uid es => s!"<arena#{uid} len={es.length}>"
  | .arenaId uid idx => s!"<arenaId#{uid}:{idx}>"
  | .slotMap uid _ _ liveLen => s!"<slotMap#{uid} len={liveLen}>"
  | .slotId uid idx gen => s!"<slotId#{uid}:{idx}@{gen}>"
  | .secondaryMap uid _ liveLen => s!"<secondaryMap#{uid} len={liveLen}>"
  | .gcArena uid es => s!"<gcArena#{uid} len={es.length}>"
  | .gcId uid idx => s!"<gcId#{uid}:{idx}>"
  | .gcRemapFn _ _ _ => "<gcRemap>"
  | .tuple es => "(" ++ String.intercalate ", " (es.map Val.render) ++ ")"
  | .record name fs => s!"{name} \{ {String.intercalate ", " (fs.map Val.render)} }"
  | .ctor name tag fs =>
    if fs.isEmpty then s!"{name}#{tag}"
    else s!"{name}#{tag}({String.intercalate ", " (fs.map Val.render)})"
  | .closure name _ => s!"<closure {name}>"

inductive EvalResult where
  | ok (val : Val)
  | trap (reason : TrapReason)
  | outOfSteps
  | internalError (msg : String)
  deriving Repr, BEq

abbrev ValEnv := List (String × Val)

def lookupVal (name : String) : ValEnv -> Option Val
  | [] => none
  | (k, v) :: rest => if k == name then some v else lookupVal name rest

def lookupFn (name : String) : List CoreFn -> Option CoreFn
  | [] => none
  | f :: rest => if f.name == name then some f else lookupFn name rest

def lookupClo (name : String) : List CoreClosureFn -> Option CoreClosureFn
  | [] => none
  | c :: rest => if c.name == name then some c else lookupClo name rest

def evalAtom (env : ValEnv) : Atom -> EvalResult
  | .intLit n => .ok (.int n)
  | .byteLit n => .ok (.byte n)
  | .floatLit f => .ok (.float f)
  | .boolLit b => .ok (.bool b)
  | .charLit c => .ok (.char c)
  | .unitLit => .ok .unit
  | .var name _ =>
    match lookupVal name env with
    | some v => .ok v
    | none => .internalError s!"unbound Core IR variable `{name}`"

def liftIntResult : IntResult -> EvalResult
  | .ok n => .ok (.int n)
  | .trap r => .trap r

def checkFiniteFloat (f : Float) : EvalResult :=
  if f.isNaN || f.isInf then .trap .nonFiniteFloat else .ok (.float f)

def ordVal (cmp : Int) : Val :=
  let tag := if cmp < 0 then 0 else if cmp == 0 then 1 else 2
  .ctor "Ordering" tag []

/-- Strict RFC 3629 UTF-8 decoder returning either decoded `String` or the exact byte offset
    of the first invalid sequence (never silently substituting `U+FFFD`). -/
def decodeUtf8Strict (bytes : List Nat) : Except Nat String :=
  let rec go (fuel : Nat) (idx : Nat) (rem : List Nat) (acc : List Char) : Except Nat String :=
    match fuel with
    | 0 => .error idx
    | fuel' + 1 =>
      match rem with
      | [] => .ok (String.ofList acc.reverse)
      | b0 :: r0 =>
        if b0 <= 0x7F then
          go fuel' (idx + 1) r0 (Char.ofNat b0 :: acc)
        else if 0xC2 <= b0 && b0 <= 0xDF then
          match r0 with
          | b1 :: r1 =>
            if 0x80 <= b1 && b1 <= 0xBF then
              let cp := ((b0 - 0xC0) * 64) + (b1 - 0x80)
              go fuel' (idx + 2) r1 (Char.ofNat cp :: acc)
            else .error idx
          | _ => .error idx
        else if 0xE0 <= b0 && b0 <= 0xEF then
          match r0 with
          | b1 :: b2 :: r2 =>
            let b1Ok :=
              if b0 == 0xE0 then 0xA0 <= b1 && b1 <= 0xBF
              else if b0 == 0xED then 0x80 <= b1 && b1 <= 0x9F -- reject UTF-16 surrogates!
              else 0x80 <= b1 && b1 <= 0xBF
            if b1Ok && 0x80 <= b2 && b2 <= 0xBF then
              let cp := ((b0 - 0xE0) * 4096) + ((b1 - 0x80) * 64) + (b2 - 0x80)
              go fuel' (idx + 3) r2 (Char.ofNat cp :: acc)
            else .error idx
          | _ => .error idx
        else if 0xF0 <= b0 && b0 <= 0xF4 then
          match r0 with
          | b1 :: b2 :: b3 :: r3 =>
            let b1Ok :=
              if b0 == 0xF0 then 0x90 <= b1 && b1 <= 0xBF
              else if b0 == 0xF4 then 0x80 <= b1 && b1 <= 0x8F
              else 0x80 <= b1 && b1 <= 0xBF
            if b1Ok && 0x80 <= b2 && b2 <= 0xBF && 0x80 <= b3 && b3 <= 0xBF then
              let cp := ((b0 - 0xF0) * 262144) + ((b1 - 0x80) * 4096) + ((b2 - 0x80) * 64) + (b3 - 0x80)
              go fuel' (idx + 4) r3 (Char.ofNat cp :: acc)
            else .error idx
          | _ => .error idx
        else
          .error idx
  go (bytes.length + 1) 0 bytes []

private def compareByteLists : List UInt8 -> List UInt8 -> Int
  | [], [] => 0
  | [], _ :: _ => -1
  | _ :: _, [] => 1
  | a :: as, b :: bs =>
    if a < b then -1
    else if a > b then 1
    else compareByteLists as bs

def evalUnary (op : CoreUnOp) (v : Val) (resTy : Ty) : EvalResult :=
  match op with
  | .neg =>
    match v with
    | .int n => liftIntResult (i64Neg n)
    | _ => .internalError "type error in Core IR unary neg"
  | .not =>
    match v with
    | .bool b => .ok (.bool (!b))
    | _ => .internalError "type error in Core IR unary not"
  | .floatNeg =>
    match v with
    | .float f => checkFiniteFloat (-f)
    | _ => .internalError "type error in Core IR floatNeg"
  | .floatAbs =>
    match v with
    | .float f => checkFiniteFloat (Float.abs f)
    | _ => .internalError "type error in Core IR floatAbs"
  | .floatSqrt =>
    match v with
    | .float f =>
      if f < 0.0 then .trap .nonFiniteFloat
      else checkFiniteFloat (Float.sqrt f)
    | _ => .internalError "type error in Core IR floatSqrt"
  | .floatFromInt =>
    match v with
    | .int n =>
      let f := if n >= 0 then Float.ofNat n.toNat else -(Float.ofNat (-n).toNat)
      checkFiniteFloat f
    | _ => .internalError "type error in Core IR floatFromInt"
  | .byteToInt =>
    match v with
    | .byte n => .ok (.int (Int.ofNat n))
    | _ => .internalError "type error in Core IR byteToInt"
  | .byteFromInt =>
    let mbName := match resTy with | .adt n => n | _ => "Maybe$$1_Byte"
    match v with
    | .int n =>
      if 0 <= n && n <= 255 then .ok (.ctor mbName 1 [.byte n.toNat])
      else .ok (.ctor mbName 0 [])
    | _ => .internalError "type error in Core IR byteFromInt"
  | .charToInt =>
    match v with
    | .char c => .ok (.int (Int.ofNat c.toNat))
    | _ => .internalError "type error in Core IR charToInt"
  | .charFromInt =>
    let mcName := match resTy with | .adt n => n | _ => "Maybe$$1_Char"
    match v with
    | .int n =>
      if 0 <= n && n <= 0x10FFFF && !(0xD800 <= n && n <= 0xDFFF) then
        .ok (.ctor mcName 1 [.char (Char.ofNat n.toNat)])
      else
        .ok (.ctor mcName 0 [])
    | _ => .internalError "type error in Core IR charFromInt"
  | .stringLength =>
    match v with
    | .string s => liftIntResult (checkedI64 (Int.ofNat s.toUTF8.size))
    | _ => .internalError "type error in Core IR stringLength"
  | .stringFromInt =>
    match v with
    | .int n => .ok (.string (toString n))
    | _ => .internalError "type error in Core IR stringFromInt"
  | .stringFromUtf8 =>
    let resName := match resTy with | .adt n => n | _ => "Result$$2_Int_String"
    match v with
    | .array elems =>
      let rec toBytes : List Val -> Option (List Nat)
        | [] => some []
        | .byte b :: rest =>
          match toBytes rest with
          | some bs => some (b :: bs)
          | none => none
        | _ => none
      match toBytes elems with
      | none => .internalError "non-Byte element in Core IR stringFromUtf8"
      | some bs =>
        match decodeUtf8Strict bs with
        | .ok s => .ok (.ctor resName 1 [.string s])
        | .error badIdx =>
          match checkedI64 (Int.ofNat badIdx) with
          | .ok idx64 => .ok (.ctor resName 0 [.int idx64])
          | .trap trap => .trap trap
    | _ => .internalError "type error in Core IR stringFromUtf8"
  | .arrayLength =>
    match v with
    | .array es => liftIntResult (checkedI64 (Int.ofNat es.length))
    | _ => .internalError "type error in Core IR arrayLength"
  | .arenaNew =>
    match v with
    | .int siteUid => .ok (.arena siteUid [])
    | _ => .ok (.arena 1 [])
  | .arenaLen =>
    match v with
    | .arena _ es => liftIntResult (checkedI64 (Int.ofNat es.length))
    | _ => .internalError "type error in Core IR arenaLen"
  | .arenaIdIndex =>
    match v with
    | .arenaId _ idx => liftIntResult (checkedI64 idx)
    | _ => .internalError "type error in Core IR arenaIdIndex"
  | .slotMapNew =>
    match v with
    | .int siteUid => .ok (.slotMap siteUid [] [] 0)
    | _ => .ok (.slotMap 1 [] [] 0)
  | .slotMapLen =>
    match v with
    | .slotMap _ _ _ liveLen => liftIntResult (checkedI64 (Int.ofNat liveLen))
    | _ => .internalError "type error in Core IR slotMapLen"
  | .secMapNew =>
    match v with
    | .slotMap uid _ _ _ => .ok (.secondaryMap uid [] 0)
    | _ => .internalError "type error in Core IR secMapNew"
  | .secMapLen =>
    match v with
    | .secondaryMap _ _ liveLen => liftIntResult (checkedI64 (Int.ofNat liveLen))
    | _ => .internalError "type error in Core IR secMapLen"
  | .secMapClear =>
    match v with
    | .secondaryMap uid slots _ =>
      .ok (.secondaryMap uid (slots.map (fun (g, _) => (g, none))) 0)
    | _ => .internalError "type error in Core IR secMapClear"
  | .gcArenaNew =>
    match v with
    | .int siteUid => .ok (.gcArena siteUid [])
    | _ => .ok (.gcArena 1 [])
  | .gcArenaLen =>
    match v with
    | .gcArena _ es => liftIntResult (checkedI64 (Int.ofNat es.length))
    | _ => .internalError "type error in Core IR gcArenaLen"
  | .gcIdIndex =>
    match v with
    | .gcId _ idx => liftIntResult (checkedI64 idx)
    | _ => .internalError "type error in Core IR gcIdIndex"
  | .fileOpenWrite | .fileOpenRead | .fileReadAll | .fileClose
  | .chanNew | .chanCloneSender | .chanCloseSender | .chanRecv | .chanTryRecv | .chanCloseReceiver
  | .oneshotNew | .oneshotRecv
  | .reqChanNew | .reqChanCloneSender | .reqChanCloseSender | .reqChanAccept | .reqChanCloseReceiver =>
    .internalError "Layer 3 IO/concurrency operations are not supported in the pure Core IR interpreter (compile and run natively)"

def evalBinary (op : CoreBinOp) (lhs rhs : Val) : EvalResult :=
  match op with
  | .add => match lhs, rhs with | .int a, .int b => liftIntResult (i64Add a b) | _, _ => .internalError "type error in add"
  | .sub => match lhs, rhs with | .int a, .int b => liftIntResult (i64Sub a b) | _, _ => .internalError "type error in sub"
  | .mul => match lhs, rhs with | .int a, .int b => liftIntResult (i64Mul a b) | _, _ => .internalError "type error in mul"
  | .div => match lhs, rhs with | .int a, .int b => liftIntResult (i64EDiv a b) | _, _ => .internalError "type error in div"
  | .mod => match lhs, rhs with | .int a, .int b => liftIntResult (i64EMod a b) | _, _ => .internalError "type error in mod"
  | .intQuot =>
    match lhs, rhs with
    | .int a, .int b =>
      if b == 0 then .trap .divByZero
      else if a == i64Min && b == -1 then .trap .intOverflow
      else liftIntResult (checkedI64 (Int.tdiv a b))
    | _, _ => .internalError "type error in intQuot"
  | .intRem =>
    match lhs, rhs with
    | .int a, .int b =>
      if b == 0 then .trap .divByZero
      else if a == i64Min && b == -1 then .trap .intOverflow
      else liftIntResult (checkedI64 (Int.tmod a b))
    | _, _ => .internalError "type error in intRem"
  | .intCompare =>
    match lhs, rhs with
    | .int a, .int b => .ok (ordVal (if a < b then -1 else if a == b then 0 else 1))
    | _, _ => .internalError "type error in intCompare"
  | .floatAdd => match lhs, rhs with | .float a, .float b => checkFiniteFloat (a + b) | _, _ => .internalError "type error in floatAdd"
  | .floatSub => match lhs, rhs with | .float a, .float b => checkFiniteFloat (a - b) | _, _ => .internalError "type error in floatSub"
  | .floatMul => match lhs, rhs with | .float a, .float b => checkFiniteFloat (a * b) | _, _ => .internalError "type error in floatMul"
  | .floatDiv => match lhs, rhs with | .float a, .float b => checkFiniteFloat (a / b) | _, _ => .internalError "type error in floatDiv"
  | .floatLt => match lhs, rhs with | .float a, .float b => .ok (.bool (a < b)) | _, _ => .internalError "type error in floatLt"
  | .floatLe => match lhs, rhs with | .float a, .float b => .ok (.bool (a <= b)) | _, _ => .internalError "type error in floatLe"
  | .floatGt => match lhs, rhs with | .float a, .float b => .ok (.bool (a > b)) | _, _ => .internalError "type error in floatGt"
  | .floatGe => match lhs, rhs with | .float a, .float b => .ok (.bool (a >= b)) | _, _ => .internalError "type error in floatGe"
  | .floatCompare =>
    match lhs, rhs with
    | .float a, .float b => .ok (ordVal (if a < b then -1 else if a == b then 0 else 1))
    | _, _ => .internalError "type error in floatCompare"
  | .byteAdd =>
    match lhs, rhs with
    | .byte a, .byte b => if a + b <= 255 then .ok (.byte (a + b)) else .trap .byteOverflow
    | _, _ => .internalError "type error in byteAdd"
  | .byteSub =>
    match lhs, rhs with
    | .byte a, .byte b => if a >= b then .ok (.byte (a - b)) else .trap .byteOverflow
    | _, _ => .internalError "type error in byteSub"
  | .byteCompare =>
    match lhs, rhs with
    | .byte a, .byte b => .ok (ordVal (if a < b then -1 else if a == b then 0 else 1))
    | _, _ => .internalError "type error in byteCompare"
  | .charCompare =>
    match lhs, rhs with
    | .char a, .char b => .ok (ordVal (if a.toNat < b.toNat then -1 else if a == b then 0 else 1))
    | _, _ => .internalError "type error in charCompare"
  | .boolCompare =>
    match lhs, rhs with
    | .bool a, .bool b =>
      let na := if a then 1 else 0
      let nb := if b then 1 else 0
      .ok (ordVal (if na < nb then -1 else if na == nb then 0 else 1))
    | _, _ => .internalError "type error in boolCompare"
  | .unitCompare =>
    match lhs, rhs with
    | .unit, .unit => .ok (ordVal 0)
    | _, _ => .internalError "type error in unitCompare"
  | .eqInt => match lhs, rhs with | .int a, .int b => .ok (.bool (a == b)) | _, _ => .internalError "type error in eqInt"
  | .neqInt => match lhs, rhs with | .int a, .int b => .ok (.bool (a != b)) | _, _ => .internalError "type error in neqInt"
  | .eqByte => match lhs, rhs with | .byte a, .byte b => .ok (.bool (a == b)) | _, _ => .internalError "type error in eqByte"
  | .neqByte => match lhs, rhs with | .byte a, .byte b => .ok (.bool (a != b)) | _, _ => .internalError "type error in neqByte"
  | .eqFloat => match lhs, rhs with | .float a, .float b => .ok (.bool (a == b)) | _, _ => .internalError "type error in eqFloat"
  | .neqFloat => match lhs, rhs with | .float a, .float b => .ok (.bool (a != b)) | _, _ => .internalError "type error in neqFloat"
  | .eqBool => match lhs, rhs with | .bool a, .bool b => .ok (.bool (a == b)) | _, _ => .internalError "type error in eqBool"
  | .neqBool => match lhs, rhs with | .bool a, .bool b => .ok (.bool (a != b)) | _, _ => .internalError "type error in neqBool"
  | .eqChar => match lhs, rhs with | .char a, .char b => .ok (.bool (a == b)) | _, _ => .internalError "type error in eqChar"
  | .neqChar => match lhs, rhs with | .char a, .char b => .ok (.bool (a != b)) | _, _ => .internalError "type error in neqChar"
  | .eqString => match lhs, rhs with | .string a, .string b => .ok (.bool (a == b)) | _, _ => .internalError "type error in eqString"
  | .neqString => match lhs, rhs with | .string a, .string b => .ok (.bool (a != b)) | _, _ => .internalError "type error in neqString"
  | .eqUnit => match lhs, rhs with | .unit, .unit => .ok (.bool true) | _, _ => .internalError "type error in eqUnit"
  | .neqUnit => match lhs, rhs with | .unit, .unit => .ok (.bool false) | _, _ => .internalError "type error in neqUnit"
  | .eqArenaId =>
    match lhs, rhs with
    | .arenaId u1 i1, .arenaId u2 i2 => .ok (.bool (u1 == u2 && i1 == i2))
    | _, _ => .internalError "type error in eqArenaId"
  | .neqArenaId =>
    match lhs, rhs with
    | .arenaId u1 i1, .arenaId u2 i2 => .ok (.bool (!(u1 == u2 && i1 == i2)))
    | _, _ => .internalError "type error in neqArenaId"
  | .eqSlotId =>
    match lhs, rhs with
    | .slotId u1 i1 g1, .slotId u2 i2 g2 => .ok (.bool (u1 == u2 && i1 == i2 && g1 == g2))
    | _, _ => .internalError "type error in eqSlotId"
  | .neqSlotId =>
    match lhs, rhs with
    | .slotId u1 i1 g1, .slotId u2 i2 g2 => .ok (.bool (!(u1 == u2 && i1 == i2 && g1 == g2)))
    | _, _ => .internalError "type error in neqSlotId"
  | .slotIdCompare =>
    match lhs, rhs with
    | .slotId u1 i1 g1, .slotId u2 i2 g2 =>
      let c :=
        if u1 < u2 then -1 else if u1 > u2 then 1
        else if i1 < i2 then -1 else if i1 > i2 then 1
        else if g1 < g2 then -1 else if g1 > g2 then 1 else 0
      .ok (ordVal c)
    | _, _ => .internalError "type error in slotIdCompare"
  | .eqGcId =>
    match lhs, rhs with
    | .gcId u1 i1, .gcId u2 i2 => .ok (.bool (u1 == u2 && i1 == i2))
    | _, _ => .internalError "type error in eqGcId"
  | .neqGcId =>
    match lhs, rhs with
    | .gcId u1 i1, .gcId u2 i2 => .ok (.bool (!(u1 == u2 && i1 == i2)))
    | _, _ => .internalError "type error in neqGcId"
  | .lt => match lhs, rhs with | .int a, .int b => .ok (.bool (a < b)) | _, _ => .internalError "type error in lt"
  | .le => match lhs, rhs with | .int a, .int b => .ok (.bool (a <= b)) | _, _ => .internalError "type error in le"
  | .gt => match lhs, rhs with | .int a, .int b => .ok (.bool (a > b)) | _, _ => .internalError "type error in gt"
  | .ge => match lhs, rhs with | .int a, .int b => .ok (.bool (a >= b)) | _, _ => .internalError "type error in ge"
  | .stringAppend =>
    match lhs, rhs with
    | .string a, .string b => .ok (.string (a ++ b))
    | _, _ => .internalError "type error in stringAppend"
  | .stringCompare =>
    match lhs, rhs with
    | .string a, .string b =>
      .ok (ordVal (compareByteLists a.toUTF8.toList b.toUTF8.toList))
    | _, _ => .internalError "type error in stringCompare"
  | .stringByteAt =>
    match lhs, rhs with
    | .string s, .int idx =>
      let bs := s.toUTF8
      if idx < 0 || idx >= Int.ofNat bs.size then .trap .indexOutOfBounds
      else
        match bs.data[idx.toNat]? with
        | some b => .ok (.byte b.toNat)
        | none => .trap .indexOutOfBounds
    | _, _ => .internalError "type error in stringByteAt"
  | .arrayGet =>
    match lhs, rhs with
    | .array es, .int idx =>
      if idx < 0 || idx >= Int.ofNat es.length then .trap .indexOutOfBounds
      else
        match es[idx.toNat]? with
        | some v => .ok v
        | none => .trap .indexOutOfBounds
    | _, _ => .internalError "type error in arrayGet"
  | .arrayPush =>
    match lhs with
    | .array es => .ok (.array (es ++ [rhs]))
    | _ => .internalError "type error in arrayPush"
  | .arrayAppend =>
    match lhs, rhs with
    | .array a, .array b => .ok (.array (a ++ b))
    | _, _ => .internalError "type error in arrayAppend"
  | .arenaAlloc =>
    match lhs with
    | .arena uid es =>
      if es.length >= i64Max.toNat then .trap .intOverflow
      else
        match checkedI64 (Int.ofNat es.length) with
        | .ok idx => .ok (.tuple [.arena uid (es ++ [rhs]), .arenaId uid idx])
        | .trap trap => .trap trap
    | _ => .internalError "type error in arenaAlloc"
  | .arenaGet =>
    match lhs, rhs with
    | .arena uid es, .arenaId idUid idx =>
      if idUid != uid || idx < 0 || idx >= Int.ofNat es.length then .trap .invalidHandle
      else
        match es[idx.toNat]? with
        | some v => .ok v
        | none => .trap .invalidHandle
    | _, _ => .internalError "type error in arenaGet"
  | .slotMapInsert =>
    match lhs with
    | .slotMap uid slots freeList liveLen =>
      match freeList with
      | reuseIdx :: restFree =>
        match slots[reuseIdx]? with
        | some (gen, none) =>
          match checkedI64 (Int.ofNat reuseIdx) with
          | .ok idx64 =>
            let slots' := slots.set reuseIdx (gen, some rhs)
            .ok (.tuple [.slotMap uid slots' restFree (liveLen + 1), .slotId uid idx64 gen])
          | .trap trap => .trap trap
        | _ => .internalError "corrupted freelist in SlotMap.insert"
      | [] =>
        if slots.length >= i64Max.toNat then .trap .intOverflow
        else
          match checkedI64 (Int.ofNat slots.length) with
          | .ok idx64 =>
            let slots' := slots ++ [(0, some rhs)]
            .ok (.tuple [.slotMap uid slots' [] (liveLen + 1), .slotId uid idx64 0])
          | .trap trap => .trap trap
    | _ => .internalError "type error in slotMapInsert"
  | .gcArenaAlloc =>
    match lhs with
    | .gcArena uid es =>
      if es.length >= i64Max.toNat then .trap .intOverflow
      else
        match checkedI64 (Int.ofNat es.length) with
        | .ok idx => .ok (.tuple [.gcArena uid (es ++ [rhs]), .gcId uid idx])
        | .trap trap => .trap trap
    | _ => .internalError "type error in gcArenaAlloc"
  | .gcArenaGet =>
    match lhs, rhs with
    | .gcArena uid es, .gcId idUid idx =>
      if idUid != uid || idx < 0 || idx >= Int.ofNat es.length then .trap .invalidHandle
      else
        match es[idx.toNat]? with
        | some v => .ok v
        | none => .trap .invalidHandle
    | _, _ => .internalError "type error in gcArenaGet"
  | .consolePrint | .consolePrintInt | .fileWrite
  | .chanSend | .oneshotSend | .reqChanCall =>
    .internalError "Layer 3 IO/concurrency operations are not supported in the pure Core IR interpreter (compile and run natively)"

def evalAtoms (env : ValEnv) (atoms : List Atom) (acc : List Val) :
    Except EvalResult (List Val) :=
  match atoms with
  | [] => .ok acc.reverse
  | a :: rest =>
    match evalAtom env a with
    | .ok v => evalAtoms env rest (v :: acc)
    | other => .error other

def findIntBranch (n : Int) : List (Int × CoreExpr) -> Option CoreExpr
  | [] => none
  | (k, e) :: rest => if k == n then some e else findIntBranch n rest

def evalCloStep (prog : CoreProgram) (step : ValEnv -> CoreExpr -> EvalResult)
    (cloVal : Val) (cArgs : List Val) : EvalResult :=
  match cloVal with
  | .closure cloFnName capVals =>
    match lookupClo cloFnName prog.closures with
    | none => .internalError s!"unknown closure function `{cloFnName}`"
    | some clo =>
      if capVals.length != clo.captures.length || cArgs.length != clo.params.length then
        .internalError s!"arity mismatch invoking closure `{cloFnName}`"
      else
        let capEnv := (clo.captures.map Prod.fst).zip capVals
        let paramEnv := (clo.params.map Prod.fst).zip cArgs
        step (paramEnv ++ capEnv) clo.body
  | .gcRemapFn oldUid newUid fwd =>
    match cArgs with
    | [.gcId idUid idx] =>
      if idUid != oldUid || idx < 0 then .trap .invalidHandle
      else
        match fwd.find? (fun (o, _) => o == idx.toNat) with
        | some (_, nIdx) => .ok (.gcId newUid (Int.ofNat nIdx))
        | none => .trap .invalidHandle
    | _ => .internalError "type error in GcArena remap closure"
  | _ => .internalError "non-closure value in Core IR primCall"

def evalGcAddNode (oldUid : Int) (oldLen : Nat)
    (fwd : List (Nat × Nat)) (order queue : List Nat) (v : Val) :
    Except EvalResult (List (Nat × Nat) × List Nat × List Nat) :=
  match v with
  | .gcId rUid rIdx =>
    if rUid != oldUid || rIdx < 0 || rIdx >= Int.ofNat oldLen then
      .error (.trap .invalidHandle)
    else
      let idx := rIdx.toNat
      if fwd.any (fun (o, _) => o == idx) then .ok (fwd, order, queue)
      else
        let newIdx := order.length
        .ok (fwd ++ [(idx, newIdx)], order ++ [idx], queue ++ [idx])
  | _ => .error (.internalError "non-GcId in GcArena.compact roots/children")

def evalGcBfs (prog : CoreProgram) (step : ValEnv -> CoreExpr -> EvalResult)
    (oldUid : Int) (elems : List Val) (chFn : Val) :
    Nat -> List (Nat × Nat) -> List Nat -> List Nat ->
    Except EvalResult (List (Nat × Nat) × List Nat)
  | 0, _, _, _ => .error .outOfSteps
  | _ + 1, fwd, ord, [] => .ok (fwd, ord)
  | fuel' + 1, fwd, ord, cur :: rest =>
    match elems[cur]? with
    | none => .error (.trap .invalidHandle)
    | some curVal =>
      match evalCloStep prog step chFn [curVal] with
      | .ok (.array childVals) =>
        match childVals.foldlM (fun (f, o, qAcc) c => evalGcAddNode oldUid elems.length f o qAcc c) (fwd, ord, rest) with
        | .error res => .error res
        | .ok (fwd1, ord1, q1) => evalGcBfs prog step oldUid elems chFn fuel' fwd1 ord1 q1
      | .ok _ => .error (.internalError "GcArena.compact childrenFn must return Array (GcId a)")
      | other => .error other

def evalGcBuildNew (prog : CoreProgram) (step : ValEnv -> CoreExpr -> EvalResult)
    (elems : List Val) (rmFn remapIdClo : Val) :
    List Nat -> List Val -> Except EvalResult (List Val)
  | [], acc => .ok acc.reverse
  | oldIdx :: rest, acc =>
    match elems[oldIdx]? with
    | none => .error (.trap .invalidHandle)
    | some oldVal =>
      match evalCloStep prog step rmFn [oldVal, remapIdClo] with
      | .ok nv => evalGcBuildNew prog step elems rmFn remapIdClo rest (nv :: acc)
      | other => .error other

def evalGcMapRoots (newUid : Int) (fwd : List (Nat × Nat)) :
    List Val -> Except EvalResult (List Val)
  | [] => .ok []
  | rv :: rest =>
    match rv with
    | .gcId _ rIdx =>
      match fwd.find? (fun (o, _) => o == rIdx.toNat) with
      | some (_, nIdx) =>
        match evalGcMapRoots newUid fwd rest with
        | .ok restMapped => .ok (.gcId newUid (Int.ofNat nIdx) :: restMapped)
        | .error e => .error e
      | none => .error (.trap .invalidHandle)
    | _ => .error (.internalError "non-GcId root in GcArena.compact")

def evalParMapLoop (prog : CoreProgram) (step : ValEnv -> CoreExpr -> EvalResult)
    (fVal : Val) : List Val -> List Val -> EvalResult
  | [], acc => .ok (.array acc.reverse)
  | x :: xs, acc =>
    match evalCloStep prog step fVal [x] with
    | .ok y => evalParMapLoop prog step fVal xs (y :: acc)
    | other => other

def evalSlotMapDrainLoop (prog : CoreProgram) (step : ValEnv -> CoreExpr -> EvalResult)
    (fnVal : Val) : List (Int × Option Val) -> Val -> EvalResult
  | [], acc => .ok acc
  | (_, none) :: rest, acc => evalSlotMapDrainLoop prog step fnVal rest acc
  | (_, some v) :: rest, acc =>
    match evalCloStep prog step fnVal [acc, v] with
    | .ok acc' => evalSlotMapDrainLoop prog step fnVal rest acc'
    | other => other

def evalPrimCall (prog : CoreProgram) (step : ValEnv -> CoreExpr -> EvalResult)
    (op : CorePrimOp) (argVals : List Val) (retTy : Ty) : EvalResult :=
  match op with
  | .arenaTryGet =>
    match argVals with
    | [.arena uid es, .arenaId idUid idx] =>
      match retTy with
      | .adt maybeName =>
        if idUid != uid || idx < 0 || idx >= Int.ofNat es.length then
          .ok (.ctor maybeName 0 [])
        else
          match es[idx.toNat]? with
          | some v => .ok (.ctor maybeName 1 [v])
          | none => .ok (.ctor maybeName 0 [])
      | _ => .internalError "unexpected return type for Arena.tryGet"
    | _ => .internalError "type/arity mismatch in Core IR primCall"
  | .slotMapGet =>
    match argVals with
    | [.slotMap uid slots _ _, .slotId idUid idx gen] =>
      match retTy with
      | .adt maybeName =>
        if idUid != uid || idx < 0 || idx >= Int.ofNat slots.length then
          .ok (.ctor maybeName 0 [])
        else
          match slots[idx.toNat]? with
          | some (slotGen, some v) =>
            if slotGen == gen then .ok (.ctor maybeName 1 [v])
            else .ok (.ctor maybeName 0 [])
          | _ => .ok (.ctor maybeName 0 [])
      | _ => .internalError "unexpected return type for SlotMap.get"
    | _ => .internalError "type/arity mismatch in Core IR primCall"
  | .slotMapRemove =>
    match argVals with
    | [.slotMap uid slots freeList liveLen, .slotId idUid idx gen] =>
      match retTy with
      | .tuple [_, .adt maybeName] =>
        if idUid != uid || idx < 0 || idx >= Int.ofNat slots.length then
          .ok (.tuple [.slotMap uid slots freeList liveLen, .ctor maybeName 0 []])
        else
          match slots[idx.toNat]? with
          | some (slotGen, some v) =>
            if slotGen == gen then
              let nextGen := slotGen + 1
              let slots' := slots.set idx.toNat (nextGen, none)
              let free' := idx.toNat :: freeList
              .ok (.tuple [.slotMap uid slots' free' (liveLen - 1), .ctor maybeName 1 [v]])
            else
              .ok (.tuple [.slotMap uid slots freeList liveLen, .ctor maybeName 0 []])
          | _ =>
            .ok (.tuple [.slotMap uid slots freeList liveLen, .ctor maybeName 0 []])
      | _ => .internalError "unexpected return type for SlotMap.remove"
    | _ => .internalError "type/arity mismatch in Core IR primCall"
  | .slotMapDrain =>
    match argVals with
    | [.slotMap _ slots _ _, initVal, fnVal] =>
      evalSlotMapDrainLoop prog step fnVal slots initVal
    | _ => .internalError "type/arity mismatch in Core IR primCall"
  | .secMapSet =>
    match argVals with
    | [.secondaryMap uid slots liveLen, .slotId idUid idx gen, newVal] =>
      if idUid != uid || idx < 0 then
        .trap .invalidHandle
      else
        let i := idx.toNat
        let padded :=
          if slots.length >= i + 1 then slots
          else slots ++ List.replicate (i + 1 - slots.length) (-1, none)
        match padded[i]? with
        | some (slotGen, oldOpt) =>
          if gen < slotGen then
            .trap .invalidHandle
          else
            let slots' := padded.set i (gen, some newVal)
            let liveLen' := if oldOpt.isSome then liveLen else liveLen + 1
            .ok (.secondaryMap uid slots' liveLen')
        | none => .trap .invalidHandle
    | _ => .internalError "type/arity mismatch in Core IR primCall"
  | .secMapGet =>
    match argVals with
    | [.secondaryMap uid slots _, .slotId idUid idx gen] =>
      match retTy with
      | .adt maybeName =>
        if idUid != uid || idx < 0 || idx >= Int.ofNat slots.length then
          .ok (.ctor maybeName 0 [])
        else
          match slots[idx.toNat]? with
          | some (slotGen, some v) =>
            if slotGen == gen then .ok (.ctor maybeName 1 [v])
            else .ok (.ctor maybeName 0 [])
          | _ => .ok (.ctor maybeName 0 [])
      | _ => .internalError "unexpected return type for SecondaryMap.get"
    | _ => .internalError "type/arity mismatch in Core IR primCall"
  | .secMapRemove =>
    match argVals with
    | [.secondaryMap uid slots liveLen, .slotId idUid idx gen] =>
      match retTy with
      | .tuple [_, .adt maybeName] =>
        if idUid != uid || idx < 0 || idx >= Int.ofNat slots.length then
          .ok (.tuple [.secondaryMap uid slots liveLen, .ctor maybeName 0 []])
        else
          match slots[idx.toNat]? with
          | some (slotGen, some v) =>
            if slotGen == gen then
              let slots' := slots.set idx.toNat (slotGen, none)
              .ok (.tuple [.secondaryMap uid slots' (liveLen - 1), .ctor maybeName 1 [v]])
            else
              .ok (.tuple [.secondaryMap uid slots liveLen, .ctor maybeName 0 []])
          | _ =>
            .ok (.tuple [.secondaryMap uid slots liveLen, .ctor maybeName 0 []])
      | _ => .internalError "unexpected return type for SecondaryMap.remove"
    | _ => .internalError "type/arity mismatch in Core IR primCall"
  | .gcArenaTryGet =>
    match argVals with
    | [.gcArena uid es, .gcId idUid idx] =>
      match retTy with
      | .adt maybeName =>
        if idUid != uid || idx < 0 || idx >= Int.ofNat es.length then
          .ok (.ctor maybeName 0 [])
        else
          match es[idx.toNat]? with
          | some v => .ok (.ctor maybeName 1 [v])
          | none => .ok (.ctor maybeName 0 [])
      | _ => .internalError "unexpected return type for GcArena.tryGet"
    | _ => .internalError "type/arity mismatch in Core IR primCall"
  | .gcArenaSet =>
    match argVals with
    | [.gcArena uid es, .gcId idUid idx, newVal] =>
      if idUid != uid || idx < 0 || idx >= Int.ofNat es.length then
        .trap .invalidHandle
      else
        .ok (.gcArena uid (es.set idx.toNat newVal))
    | _ => .internalError "type/arity mismatch in Core IR primCall"
  | .gcArenaCompact =>
    match argVals with
    | [.gcArena oldUid elems, .array rootVals, chFn, rmFn] =>
      match rootVals.foldlM (fun (f, o, q) r => evalGcAddNode oldUid elems.length f o q r) ([], [], []) with
      | .error res => res
      | .ok (fwd0, ord0, q0) =>
        match evalGcBfs prog step oldUid elems chFn (elems.length + rootVals.length + 16) fwd0 ord0 q0 with
        | .error res => res
        | .ok (fwdFin, ordFin) =>
          let newUid := oldUid + 1000003
          let remapIdClo := Val.gcRemapFn oldUid newUid fwdFin
          match evalGcBuildNew prog step elems rmFn remapIdClo ordFin [] with
          | .error res => res
          | .ok newElems =>
            match evalGcMapRoots newUid fwdFin rootVals with
            | .error res => res
            | .ok newRoots => .ok (.tuple [.gcArena newUid newElems, .array newRoots])
    | _ => .internalError "type/arity mismatch in Core IR primCall"
  | .parJoin =>
    match argVals with
    | [fVal, gVal] =>
      match evalCloStep prog step fVal [.unit] with
      | .ok v1 =>
        match evalCloStep prog step gVal [.unit] with
        | .ok v2 => .ok (.tuple [v1, v2])
        | other => other
      | other => other
    | _ => .internalError "type/arity mismatch in Core IR primCall"
  | .parMap =>
    match argVals with
    | [.array elems, fVal] =>
      evalParMapLoop prog step fVal elems []
    | _ => .internalError "type/arity mismatch in Core IR primCall"
  | .taskScope | .taskSpawn =>
    .internalError "Layer 3 concurrency operations are not supported in the pure Core IR interpreter (compile and run natively)"

def evalExpr (budget : Nat) (prog : CoreProgram) (env : ValEnv) (expr : CoreExpr) : EvalResult :=
  match budget with
  | 0 => .outOfSteps
  | budget' + 1 =>
    match expr with
    | .atom a => evalAtom env a
    | .stringLit s => .ok (.string s)
    | .unary op arg resTy =>
      match evalAtom env arg with
      | .ok v => evalUnary op v resTy
      | other => other
    | .binary op lhs rhs _ =>
      match evalAtom env lhs with
      | .ok lv =>
        match evalAtom env rhs with
        | .ok rv => evalBinary op lv rv
        | other => other
      | other => other
    | .callDirect fnName args _ =>
      match lookupFn fnName prog.functions with
      | none => .internalError s!"unknown function `{fnName}` in Core IR callDirect"
      | some fn =>
        if args.length != fn.params.length then
          .internalError s!"arity mismatch calling `{fnName}`"
        else
          match evalAtoms env args [] with
          | .error res => res
          | .ok argVals =>
            let callEnv := (fn.params.map Prod.fst).zip argVals
            evalExpr budget' prog callEnv fn.body
    | .callForeign cSym _ _ =>
      .internalError s!"Layer 4 foreign C call `{cSym}` is not supported in the pure Core IR interpreter (compile and run natively)"
    | .primCall op args retTy =>
      match evalAtoms env args [] with
      | .error res => res
      | .ok argVals => evalPrimCall prog (evalExpr budget' prog) op argVals retTy
    | .makeClosure cloFnName captures _ =>
      match evalAtoms env captures [] with
      | .error res => res
      | .ok capVals => .ok (.closure cloFnName capVals)
    | .callClosure callee args _ =>
      match evalAtom env callee with
      | .ok (.closure cloFnName capVals) =>
        match lookupClo cloFnName prog.closures with
        | none => .internalError s!"unknown closure function `{cloFnName}`"
        | some clo =>
          if capVals.length != clo.captures.length then
            .internalError s!"capture arity mismatch calling closure `{cloFnName}`"
          else if args.length != clo.params.length then
            .internalError s!"arity mismatch calling closure `{cloFnName}`"
          else
            match evalAtoms env args [] with
            | .error res => res
            | .ok argVals =>
              let capEnv := (clo.captures.map Prod.fst).zip capVals
              let paramEnv := (clo.params.map Prod.fst).zip argVals
              evalExpr budget' prog (paramEnv ++ capEnv) clo.body
      | .ok (.gcRemapFn oldUid newUid fwd) =>
        match evalAtoms env args [] with
        | .error res => res
        | .ok [.gcId idUid idx] =>
          if idUid != oldUid || idx < 0 then .trap .invalidHandle
          else
            match fwd.find? (fun (o, _) => o == idx.toNat) with
            | some (_, nIdx) => .ok (.gcId newUid (Int.ofNat nIdx))
            | none => .trap .invalidHandle
        | .ok _ => .internalError "type error in GcArena remap closure"
      | .ok _ => .internalError "non-closure value in Core IR callClosure"
      | other => other
    | .makeTuple elems _ =>
      match evalAtoms env elems [] with
      | .error res => res
      | .ok vals => .ok (.tuple vals)
    | .tupleProj target idx _ =>
      match evalAtom env target with
      | .ok (.tuple vals) =>
        match vals[idx]? with
        | some v => .ok v
        | none => .internalError s!"tuple projection index {idx} out of bounds"
      | .ok _ => .internalError "non-tuple in tupleProj"
      | other => other
    | .makeRecord monoName fields _ =>
      match evalAtoms env fields [] with
      | .error res => res
      | .ok vals => .ok (.record monoName vals)
    | .recordProj target _ idx _ =>
      match evalAtom env target with
      | .ok (.record _ vals) =>
        match vals[idx]? with
        | some v => .ok v
        | none => .internalError s!"record projection index {idx} out of bounds"
      | .ok _ => .internalError "non-record in recordProj"
      | other => other
    | .recordSetInPlace target monoName idx val _ =>
      match evalAtom env target with
      | .ok (.record _ vals) =>
        match evalAtom env val with
        | .ok nv =>
          if idx >= vals.length then .internalError s!"recordSetInPlace index {idx} out of bounds"
          else .ok (.record monoName (vals.set idx nv))
        | other => other
      | .ok _ => .internalError "non-record in recordSetInPlace"
      | other => other
    | .makeCtor monoName tag fields _ =>
      match evalAtoms env fields [] with
      | .error res => res
      | .ok vals =>
        match prog.adts.find? (fun a => a.monoName == monoName) with
        | some madt =>
          match madt.repr with
          | .unboxedWrapper _ =>
            match vals with
            | [v] => .ok v
            | _ => .internalError s!"arity mismatch constructing unboxed wrapper `{monoName}`"
          | _ => .ok (.ctor monoName tag vals)
        | none => .ok (.ctor monoName tag vals)
    | .ctorTag target monoName =>
      match prog.adts.find? (fun a => a.monoName == monoName) with
      | some { repr := .unboxedWrapper _, .. } =>
        match evalAtom env target with
        | .ok _ => .ok (.int 0)
        | other => other
      | _ =>
        match evalAtom env target with
        | .ok (.ctor _ tag _) => liftIntResult (checkedI64 (Int.ofNat tag))
        | .ok _ => .internalError "non-ctor in ctorTag"
        | other => other
    | .ctorProj target monoName _ idx _ =>
      match prog.adts.find? (fun a => a.monoName == monoName) with
      | some { repr := .unboxedWrapper _, .. } => evalAtom env target
      | _ =>
        match evalAtom env target with
        | .ok (.ctor _ _ vals) =>
          match vals[idx]? with
          | some v => .ok v
          | none => .internalError s!"ctor projection index {idx} out of bounds"
        | .ok _ => .internalError "non-ctor in ctorProj"
        | other => other
    | .makeArray elems _ =>
      match evalAtoms env elems [] with
      | .error res => res
      | .ok vals => .ok (.array vals)
    | .arraySet arr idx val _ =>
      match evalAtom env arr with
      | .ok (.array es) =>
        match evalAtom env idx with
        | .ok (.int i) =>
          if i < 0 || i >= Int.ofNat es.length then .trap .indexOutOfBounds
          else
            match evalAtom env val with
            | .ok nv => .ok (.array (es.set i.toNat nv))
            | other => other
        | .ok _ => .internalError "non-Int index in arraySet"
        | other => other
      | .ok _ => .internalError "non-Array in arraySet"
      | other => other
    | .arraySwap arr iAtom jAtom _ =>
      match evalAtom env arr with
      | .ok (.array es) =>
        match evalAtom env iAtom, evalAtom env jAtom with
        | .ok (.int i), .ok (.int j) =>
          if i < 0 || i >= Int.ofNat es.length || j < 0 || j >= Int.ofNat es.length then
            .trap .indexOutOfBounds
          else
            match es[i.toNat]?, es[j.toNat]? with
            | some vi, some vj =>
              let es1 := es.set i.toNat vj
              let es2 := es1.set j.toNat vi
              .ok (.array es2)
            | _, _ => .trap .indexOutOfBounds
        | .ok _, .ok _ => .internalError "non-Int index in arraySwap"
        | .ok _, other => other
        | other, _ => other
      | .ok _ => .internalError "non-Array in arraySwap"
      | other => other
    | .borrowVal target _ => evalAtom env target
    | .takeOwned target _ => evalAtom env target
    | .cloneVal target _ => evalAtom env target
    | .dropVal _ _ => .ok .unit
    | .freeShallow _ => .ok .unit
    | .letVal name _ rhs body =>
      match evalExpr budget' prog env rhs with
      | .ok v => evalExpr budget' prog ((name, v) :: env) body
      | other => other
    | .caseBool scrut onTrue onFalse _ =>
      match evalAtom env scrut with
      | .ok (.bool true) => evalExpr budget' prog env onTrue
      | .ok (.bool false) => evalExpr budget' prog env onFalse
      | .ok _ => .internalError "non-Bool scrutinee in Core IR caseBool"
      | .trap r => .trap r
      | .outOfSteps => .outOfSteps
      | .internalError m => .internalError m
    | .caseInt scrut branches defaultBranch _ =>
      match evalAtom env scrut with
      | .ok (.int n) =>
        match findIntBranch n branches with
        | some branchExpr => evalExpr budget' prog env branchExpr
        | none => evalExpr budget' prog env defaultBranch
      | .ok _ => .internalError "non-Int scrutinee in Core IR caseInt"
      | .trap r => .trap r
      | .outOfSteps => .outOfSteps
      | .internalError m => .internalError m
    | .trap reason _ => .trap reason

def evalMain (prog : CoreProgram) (budget : Nat := 300000) : EvalResult :=
  match lookupFn "main" prog.functions with
  | none => .internalError "program has no `main` function"
  | some mainFn =>
    if !mainFn.params.isEmpty then
      .internalError "`main` takes parameters (e.g. `Console -> Console`); compile and run natively"
    else
      evalExpr budget prog [] mainFn.body

end Xylem.Core
