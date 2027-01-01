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
  | int32 (n : Int)
  | uint32 (n : Nat)
  | uint64 (n : Nat)
  | byte (n : Nat)
  | float (f : Float)
  | float32 (f : Float32)
  | vec2 (x y : Float32)
  | vec3 (x y z : Float32)
  | vec4 (x y z w : Float32)
  | bool (b : Bool)
  | char (c : Char)
  | string (s : String)
  | unit
  | array (elems : List Val)
  | slice (elems : List Val)
  | strSlice (s : String)
  | box (inner : Val)
  | arena (uid : Int) (elems : List Val)
  | arenaId (uid : Int) (idx : Int)
  | slotMap (uid : Int) (slots : List (Int × Option Val)) (freeList : List Nat) (liveLen : Nat)
  | slotId (uid : Int) (idx : Int) (gen : Int)
  | compactSlotMap (uid : Int) (slots : List (Int × Option Val)) (freeList : List Nat) (liveLen : Nat)
  | compactSlotId (uid : Int) (idx : Int) (gen : Int)
  | secondaryMap (uid : Int) (slots : List (Int × Option Val)) (liveLen : Nat)
  | gcArena (uid : Int) (elems : List Val)
  | gcId (uid : Int) (idx : Int)
  | gcRemapFn (oldUid : Int) (newUid : Int) (fwd : List (Nat × Nat))
  | tuple (elems : List Val)
  | record (monoName : String) (fields : List Val)
  | ctor (monoName : String) (tag : Nat) (fields : List Val)
  | closure (cloFnName : String) (captures : List Val)
  deriving Repr, BEq

/-- Shortest round-trip IEEE 754 binary64 decimal formatter (Dragon4 / Burger–Dybvig).
    Matches `xy_format_finite_double` in `runtime/xylem_rt.c` bit-for-bit on every finite `Float`,
    always emitting valid float syntax (contains `.` or `e`) that round-trips through `Float.parse` /
    `strtod`: bit-exactly, except that `-0.0` is written like the `0.0` it is equal to. -/
def formatFiniteFloat (f : Float) : String :=
  let bits : UInt64 := f.toBits
  let sign : Bool := (bits >>> 63) != 0
  let expBits : Nat := ((bits >>> 52) &&& 0x7FF).toNat
  let mantBits : Nat := (bits &&& 0xFFFFFFFFFFFFF).toNat
  if expBits == 0x7FF then
    if mantBits != 0 then "NaN" else if sign then "-Inf" else "Inf"
  else if expBits == 0 && mantBits == 0 then
    "0.0"
  else
    let (m, e2, lowerCloser) : Nat × Int × Bool :=
      if expBits == 0 then
        (mantBits, -1074, false)
      else
        ((1 <<< 52) + mantBits, Int.ofNat expBits - 1075, mantBits == 0 && expBits > 1)
    let isEven : Bool := m % 2 == 0
    let (r2_0, s2_0, mp2_0, mm2_0) : Int × Int × Int × Int :=
      if e2 >= 0 then
        if lowerCloser then (e2 + 2, 2, e2 + 1, e2)
        else (e2 + 1, 1, e2, e2)
      else
        if lowerCloser then (2, -e2 + 2, 1, 0)
        else (1, -e2 + 1, 0, 0)
    let rec bitLen (fuel : Nat) (x : Nat) (acc : Nat) : Nat :=
      match fuel with
      | 0 => acc
      | fuel' + 1 => if x == 0 then acc else bitLen fuel' (x >>> 1) (acc + 1)
    let eMsb : Int := Int.ofNat (bitLen 64 m 0 - 1) + e2
    let k0 : Int := (eMsb * 78913).fdiv 262144
    let (r2_1, s2_1, mp2_1, mm2_1, r5, s5) : Int × Int × Int × Int × Nat × Nat :=
      if k0 >= 0 then
        (r2_0, s2_0 + k0, mp2_0, mm2_0, 0, k0.toNat)
      else
        let nk := (-k0).toNat
        (r2_0 + (-k0), s2_0, mp2_0 + (-k0), mm2_0 + (-k0), nk, 0)
    let min2 : Int := min (min r2_1 s2_1) (min mp2_1 mm2_1)
    let p5r : Nat := 5 ^ r5
    let p5s : Nat := 5 ^ s5
    let r0 : Nat := (m * p5r) <<< (r2_1 - min2).toNat
    let s0 : Nat := p5s <<< (s2_1 - min2).toNat
    let mp0 : Nat := p5r <<< (mp2_1 - min2).toNat
    let mm0 : Nat := p5r <<< (mm2_1 - min2).toNat
    let highCond (rv mpv sv : Nat) : Bool :=
      if isEven then rv + mpv >= sv else rv + mpv > sv
    let rec scaleDown (fuel : Nat) (rv mpv mmv sv : Nat) (k : Int) : Nat × Nat × Nat × Nat × Int :=
      match fuel with
      | 0 => (rv, mpv, mmv, sv, k)
      | fuel' + 1 =>
        if !(highCond (rv * 10) (mpv * 10) sv) then
          scaleDown fuel' (rv * 10) (mpv * 10) (mmv * 10) sv (k - 1)
        else (rv, mpv, mmv, sv, k)
    let rec scaleUp (fuel : Nat) (rv mpv mmv sv : Nat) (k : Int) : Nat × Nat × Nat × Nat × Int :=
      match fuel with
      | 0 => (rv, mpv, mmv, sv, k)
      | fuel' + 1 =>
        if highCond rv mpv sv then
          scaleUp fuel' rv mpv mmv (sv * 10) (k + 1)
        else (rv, mpv, mmv, sv, k)
    let (r1, mp1, mm1, s1, k1) := scaleDown 8 r0 mp0 mm0 s0 k0
    let (r2, mp2, mm2, s2, decExp) := scaleUp 8 r1 mp1 mm1 s1 k1
    let rec genDigits (fuel : Nat) (rv mpv mmv sv : Nat) (acc : List Nat) : List Nat :=
      match fuel with
      | 0 => acc.reverse
      | fuel' + 1 =>
        let r10 := rv * 10
        let mp10 := mpv * 10
        let mm10 := mmv * 10
        let q := r10 / sv
        let rem := r10 % sv
        let low := if isEven then rem <= mm10 else rem < mm10
        let high := if isEven then rem + mp10 >= sv else rem + mp10 > sv
        if !low && !high then
          genDigits fuel' rem mp10 mm10 sv (q :: acc)
        else if low && !high then
          (q :: acc).reverse
        else if !low && high then
          ((q + 1) :: acc).reverse
        else
          let rem2 := rem * 2
          let d :=
            if rem2 < sv then q
            else if rem2 > sv then q + 1
            else if q % 2 == 0 then q else q + 1
          (d :: acc).reverse
    let digs := genDigits 24 r2 mp2 mm2 s2 []
    let digStr := String.ofList (digs.map fun d => Char.ofNat ('0'.toNat + d))
    let n := digs.length
    let exp := decExp - 1
    let pfx := if sign then "-" else ""
    if exp >= -4 && exp < 16 then
      if decExp <= 0 then
        pfx ++ "0." ++ String.ofList (List.replicate (-decExp).toNat '0') ++ digStr
      else if decExp.toNat < n then
        let kNat := decExp.toNat
        let pre := String.ofList (digs.take kNat |>.map fun d => Char.ofNat ('0'.toNat + d))
        let post := String.ofList (digs.drop kNat |>.map fun d => Char.ofNat ('0'.toNat + d))
        pfx ++ pre ++ "." ++ post
      else
        pfx ++ digStr ++ String.ofList (List.replicate (decExp.toNat - n) '0') ++ ".0"
    else
      if n <= 1 then
        pfx ++ digStr ++ "e" ++ toString exp
      else
        let first := String.ofList (digs.take 1 |>.map fun d => Char.ofNat ('0'.toNat + d))
        let rest := String.ofList (digs.drop 1 |>.map fun d => Char.ofNat ('0'.toNat + d))
        pfx ++ first ++ "." ++ rest ++ "e" ++ toString exp

def Val.render : Val -> String
  | .int n => toString n
  | .int32 n => toString n
  | .uint32 n => toString n
  | .uint64 n => toString n
  | .byte n => toString n
  | .float f => formatFiniteFloat f
  | .float32 f => formatFiniteFloat f.toFloat
  | .vec2 x y => s!"Vec2({formatFiniteFloat x.toFloat}, {formatFiniteFloat y.toFloat})"
  | .vec3 x y z => s!"Vec3({formatFiniteFloat x.toFloat}, {formatFiniteFloat y.toFloat}, {formatFiniteFloat z.toFloat})"
  | .vec4 x y z w => s!"Vec4({formatFiniteFloat x.toFloat}, {formatFiniteFloat y.toFloat}, {formatFiniteFloat z.toFloat}, {formatFiniteFloat w.toFloat})"
  | .bool true => "True"
  | .bool false => "False"
  | .char c => s!"'{c}'"
  | .string s => s
  | .unit => "()"
  | .array es => "[" ++ String.intercalate ", " (es.map Val.render) ++ "]"
  | .slice es => "&[" ++ String.intercalate ", " (es.map Val.render) ++ "]"
  | .strSlice s => s
  | .box inner => s!"Box({inner.render})"
  | .arena uid es => s!"<arena#{uid} len={es.length}>"
  | .arenaId uid idx => s!"<arenaId#{uid}:{idx}>"
  | .slotMap uid _ _ liveLen => s!"<slotMap#{uid} len={liveLen}>"
  | .slotId uid idx gen => s!"<slotId#{uid}:{idx}@{gen}>"
  | .compactSlotMap uid _ _ liveLen => s!"<compactSlotMap#{uid} len={liveLen}>"
  | .compactSlotId uid idx gen => s!"<compactSlotId#{uid}:{idx}@{gen}>"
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

/-- Per-run supplies, shared by ordinary calls and primitive callbacks. Arena and
    GcArena use the same native counter; clones and secondary maps keep their IDs. -/
structure ContainerIds where
  arena : Nat := 1
  slot : Nat := 1
  compact : Nat := 1
  deriving Repr, BEq

/-- Reserve the current ID before constructing a container. Never wrap a packed ID. -/
def ContainerIds.advance (ids : ContainerIds) : CoreUnOp -> Option ContainerIds
  | .arenaNew | .gcArenaNew =>
    if ids.arena > u32Max then none else some { ids with arena := ids.arena + 1 }
  | .slotMapNew =>
    if ids.slot >= u64Max then none else some { ids with slot := ids.slot + 1 }
  | .compactSlotMapNew =>
    if ids.compact > 0xFFFF then none else some { ids with compact := ids.compact + 1 }
  | _ => some ids

/-- Successful evaluation passes its remaining ID supply to the continuation.
    Terminal errors have no continuation. Stateless operations still use `EvalResult`. -/
inductive StepResult where
  | ok (ids : ContainerIds) (val : Val)
  | trap (reason : TrapReason)
  | outOfSteps
  | internalError (msg : String)
  deriving Repr, BEq

def EvalResult.withIds (ids : ContainerIds) : EvalResult -> StepResult
  | .ok v => .ok ids v
  | .trap r => .trap r
  | .outOfSteps => .outOfSteps
  | .internalError m => .internalError m

def StepResult.result : StepResult -> EvalResult
  | .ok _ v => .ok v
  | .trap r => .trap r
  | .outOfSteps => .outOfSteps
  | .internalError m => .internalError m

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
  | .int32Lit n => .ok (.int32 n)
  | .uint32Lit n => .ok (.uint32 n)
  | .uint64Lit n => .ok (.uint64 n)
  | .byteLit n => .ok (.byte n)
  | .floatLit f => .ok (.float f)
  | .float32Lit f => .ok (.float32 f)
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

def liftInt32Result : IntResult -> EvalResult
  | .ok n => .ok (.int32 n)
  | .trap r => .trap r

def checkFiniteFloat (f : Float) : EvalResult :=
  if f.isNaN || f.isInf then .trap .nonFiniteFloat else .ok (.float f)

def checkFiniteFloat32 (f : Float32) : EvalResult :=
  if f.isNaN || f.isInf then .trap .nonFiniteFloat else .ok (.float32 f)

def checkFiniteVec2 (x y : Float32) : EvalResult :=
  if x.isNaN || x.isInf || y.isNaN || y.isInf then .trap .nonFiniteFloat
  else .ok (.vec2 x y)

def checkFiniteVec3 (x y z : Float32) : EvalResult :=
  if x.isNaN || x.isInf || y.isNaN || y.isInf || z.isNaN || z.isInf then .trap .nonFiniteFloat
  else .ok (.vec3 x y z)

def checkFiniteVec4 (x y z w : Float32) : EvalResult :=
  if x.isNaN || x.isInf || y.isNaN || y.isInf || z.isNaN || z.isInf || w.isNaN || w.isInf then .trap .nonFiniteFloat
  else .ok (.vec4 x y z w)

def evalFloatMathUn64 (op : FloatMathUnOp) (f : Float) : EvalResult :=
  let r :=
    match op with
    | .sin => f.sin
    | .cos => f.cos
    | .tan => f.tan
    | .asin => f.asin
    | .acos => f.acos
    | .floor => f.floor
    | .ceil => f.ceil
    | .round => f.round
    | .exp => f.exp
    | .log => f.log
  checkFiniteFloat r

def evalFloatMathUn32 (op : FloatMathUnOp) (f : Float32) : EvalResult :=
  let r :=
    match op with
    | .sin => f.sin
    | .cos => f.cos
    | .tan => f.tan
    | .asin => f.asin
    | .acos => f.acos
    | .floor => f.floor
    | .ceil => f.ceil
    | .round => f.round
    | .exp => f.exp
    | .log => f.log
  checkFiniteFloat32 r

/-- `-0.0 == 0.0`, so `atan2` and `toBits` add `0.0` to turn `-0.0` into `0.0`: no operation may tell equal
    values apart, or a proof that replaces equals by equals would be wrong at run time. -/
def evalFloatMathBin64 (op : FloatMathBinOp) (a b : Float) : EvalResult :=
  let r :=
    match op with
    | .atan2 => Float.atan2 (a + 0.0) (b + 0.0)
    | .min => if a <= b then a else b
    | .max => if a >= b then a else b
    | .pow => Float.pow a b
  checkFiniteFloat r

def evalFloatMathBin32 (op : FloatMathBinOp) (a b : Float32) : EvalResult :=
  let r :=
    match op with
    | .atan2 => Float32.atan2 (a + 0.0) (b + 0.0)
    | .min => if a <= b then a else b
    | .max => if a >= b then a else b
    | .pow => Float32.pow a b
  checkFiniteFloat32 r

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

def decodeUtf8Lossy (bytes : List Nat) : String :=
  let fffd : Char := Char.ofNat 0xFFFD
  let isCont (b : Nat) : Bool := b >= 0x80 && b <= 0xBF
  let rec go (fuel : Nat) (rem : List Nat) (acc : List Char) : String :=
    match fuel with
    | 0 => String.ofList acc.reverse
    | fuel' + 1 =>
      match rem with
      | [] => String.ofList acc.reverse
      | b0 :: r1 =>
        if b0 < 0x80 then
          go fuel' r1 (Char.ofNat b0 :: acc)
        else if b0 >= 0xC2 && b0 <= 0xDF then
          match r1 with
          | b1 :: r2 =>
            if isCont b1 then
              let cp := ((b0 &&& 0x1F) <<< 6) ||| (b1 &&& 0x3F)
              go fuel' r2 (Char.ofNat cp :: acc)
            else go fuel' r1 (fffd :: acc)
          | [] => go fuel' [] (fffd :: acc)
        else if b0 >= 0xE0 && b0 <= 0xEF then
          match r1 with
          | b1 :: r2 =>
            let ok1 :=
              (b0 == 0xE0 && b1 >= 0xA0 && b1 <= 0xBF) ||
              (b0 == 0xED && b1 >= 0x80 && b1 <= 0x9F) ||
              (b0 != 0xE0 && b0 != 0xED && isCont b1)
            if ok1 then
              match r2 with
              | b2 :: r3 =>
                if isCont b2 then
                  let cp := ((b0 &&& 0x0F) <<< 12) ||| ((b1 &&& 0x3F) <<< 6) ||| (b2 &&& 0x3F)
                  go fuel' r3 (Char.ofNat cp :: acc)
                else go fuel' r2 (fffd :: acc)
              | [] => go fuel' [] (fffd :: acc)
            else go fuel' r1 (fffd :: acc)
          | [] => go fuel' [] (fffd :: acc)
        else if b0 >= 0xF0 && b0 <= 0xF4 then
          match r1 with
          | b1 :: r2 =>
            let ok1 :=
              (b0 == 0xF0 && b1 >= 0x90 && b1 <= 0xBF) ||
              (b0 == 0xF4 && b1 >= 0x80 && b1 <= 0x8F) ||
              (b0 >= 0xF1 && b0 <= 0xF3 && isCont b1)
            if ok1 then
              match r2 with
              | b2 :: r3 =>
                if isCont b2 then
                  match r3 with
                  | b3 :: r4 =>
                    if isCont b3 then
                      let cp := ((b0 &&& 0x07) <<< 18) ||| ((b1 &&& 0x3F) <<< 12) ||| ((b2 &&& 0x3F) <<< 6) ||| (b3 &&& 0x3F)
                      go fuel' r4 (Char.ofNat cp :: acc)
                    else go fuel' r3 (fffd :: acc)
                  | [] => go fuel' [] (fffd :: acc)
                else go fuel' r2 (fffd :: acc)
              | [] => go fuel' [] (fffd :: acc)
            else go fuel' r1 (fffd :: acc)
          | [] => go fuel' [] (fffd :: acc)
        else
          go fuel' r1 (fffd :: acc)
  go (bytes.length + 1) bytes []

def evalUnary (op : CoreUnOp) (v : Val) (resTy : Ty) (ids : ContainerIds := {}) : EvalResult :=
  match op with
  | .neg =>
    match v with
    | .int n => liftIntResult (i64Neg n)
    | _ => .internalError "type error in Core IR unary neg"
  | .not =>
    match v with
    | .bool b => .ok (.bool (!b))
    | _ => .internalError "type error in Core IR unary not"
  | .assertCond =>
    match v with
    | .bool true => .ok .unit
    | .bool false => .trap .assertionFailed
    | _ => .internalError "type error in Core IR assertCond"
  | .intConst w isMax =>
    match w, isMax with
    | .i64, false => .ok (.int i64Min)
    | .i64, true => .ok (.int i64Max)
    | .i32, false => .ok (.int32 i32Min)
    | .i32, true => .ok (.int32 i32Max)
    | .u32, false => .ok (.uint32 0)
    | .u32, true => .ok (.uint32 u32Max)
    | .u64, false => .ok (.uint64 0)
    | .u64, true => .ok (.uint64 u64Max)
    | .u8, false => .ok (.byte 0)
    | .u8, true => .ok (.byte 255)
  | .intBitNot w =>
    match w, v with
    | .i64, .int n => .ok (.int (~~~(Int64.ofInt n)).toInt)
    | .i32, .int32 n => .ok (.int32 (~~~(Int32.ofInt n)).toInt)
    | .u32, .uint32 n => .ok (.uint32 (~~~(UInt32.ofNat n)).toNat)
    | .u64, .uint64 n => .ok (.uint64 (~~~(UInt64.ofNat n)).toNat)
    | .u8, .byte n => .ok (.byte (~~~(UInt8.ofNat n)).toNat)
    | _, _ => .internalError "type error in Core IR intBitNot"
  | .intCountOnes w =>
    match w, v with
    | .i64, .int n => .ok (.int (Int.ofNat (bitCountOnes 64 (Int64.ofInt n).toUInt64.toNat)))
    | .i32, .int32 n => .ok (.int (Int.ofNat (bitCountOnes 32 (Int32.ofInt n).toUInt32.toNat)))
    | .u32, .uint32 n => .ok (.int (Int.ofNat (bitCountOnes 32 n)))
    | .u64, .uint64 n => .ok (.int (Int.ofNat (bitCountOnes 64 n)))
    | .u8, .byte n => .ok (.int (Int.ofNat (bitCountOnes 8 n)))
    | _, _ => .internalError "type error in Core IR intCountOnes"
  | .intLeadingZeros w =>
    match w, v with
    | .i64, .int n => .ok (.int (Int.ofNat (bitLeadingZeros 64 (Int64.ofInt n).toUInt64.toNat)))
    | .i32, .int32 n => .ok (.int (Int.ofNat (bitLeadingZeros 32 (Int32.ofInt n).toUInt32.toNat)))
    | .u32, .uint32 n => .ok (.int (Int.ofNat (bitLeadingZeros 32 n)))
    | .u64, .uint64 n => .ok (.int (Int.ofNat (bitLeadingZeros 64 n)))
    | .u8, .byte n => .ok (.int (Int.ofNat (bitLeadingZeros 8 n)))
    | _, _ => .internalError "type error in Core IR intLeadingZeros"
  | .intTrailingZeros w =>
    match w, v with
    | .i64, .int n => .ok (.int (Int.ofNat (bitTrailingZeros 64 (Int64.ofInt n).toUInt64.toNat)))
    | .i32, .int32 n => .ok (.int (Int.ofNat (bitTrailingZeros 32 (Int32.ofInt n).toUInt32.toNat)))
    | .u32, .uint32 n => .ok (.int (Int.ofNat (bitTrailingZeros 32 n)))
    | .u64, .uint64 n => .ok (.int (Int.ofNat (bitTrailingZeros 64 n)))
    | .u8, .byte n => .ok (.int (Int.ofNat (bitTrailingZeros 8 n)))
    | _, _ => .internalError "type error in Core IR intTrailingZeros"
  | .int32Neg =>
    match v with
    | .int32 n => liftInt32Result (i32Neg n)
    | _ => .internalError "type error in Core IR int32Neg"
  | .int32FromInt =>
    let mName := match resTy with | .adt n => n | _ => "Maybe$$1_Int32"
    match v with
    | .int n =>
      if inI32Range n then .ok (.ctor mName 1 [.int32 n])
      else .ok (.ctor mName 0 [])
    | _ => .internalError "type error in Core IR int32FromInt"
  | .int32ToInt =>
    match v with
    | .int32 n => .ok (.int n)
    | _ => .internalError "type error in Core IR int32ToInt"
  | .int32WrapFromInt =>
    match v with
    | .int n => .ok (.int32 (Int32.ofInt n).toInt)
    | _ => .internalError "type error in Core IR int32WrapFromInt"
  | .int32FromUInt32 =>
    match v with
    | .uint32 n => .ok (.int32 (UInt32.ofNat n).toInt32.toInt)
    | _ => .internalError "type error in Core IR int32FromUInt32"
  | .uint32FromInt =>
    let mName := match resTy with | .adt n => n | _ => "Maybe$$1_UInt32"
    match v with
    | .int n =>
      if 0 <= n && n <= Int.ofNat u32Max then .ok (.ctor mName 1 [.uint32 n.toNat])
      else .ok (.ctor mName 0 [])
    | _ => .internalError "type error in Core IR uint32FromInt"
  | .uint32ToInt =>
    match v with
    | .uint32 n => .ok (.int (Int.ofNat n))
    | _ => .internalError "type error in Core IR uint32ToInt"
  | .uint32WrapFromInt =>
    match v with
    | .int n => .ok (.uint32 (Int32.ofInt n).toUInt32.toNat)
    | _ => .internalError "type error in Core IR uint32WrapFromInt"
  | .uint32FromInt32 =>
    match v with
    | .int32 n => .ok (.uint32 (Int32.ofInt n).toUInt32.toNat)
    | _ => .internalError "type error in Core IR uint32FromInt32"
  | .uint64FromInt =>
    let mName := match resTy with | .adt n => n | _ => "Maybe$$1_UInt64"
    match v with
    | .int n =>
      if 0 <= n then .ok (.ctor mName 1 [.uint64 n.toNat])
      else .ok (.ctor mName 0 [])
    | _ => .internalError "type error in Core IR uint64FromInt"
  | .uint64ToInt =>
    let mName := match resTy with | .adt n => n | _ => "Maybe$$1_Int"
    match v with
    | .uint64 n =>
      if Int.ofNat n <= i64Max then .ok (.ctor mName 1 [.int (Int.ofNat n)])
      else .ok (.ctor mName 0 [])
    | _ => .internalError "type error in Core IR uint64ToInt"
  | .uint64WrapFromInt =>
    match v with
    | .int n => .ok (.uint64 (Int64.ofInt n).toUInt64.toNat)
    | _ => .internalError "type error in Core IR uint64WrapFromInt"
  | .uint64WrapToInt =>
    match v with
    | .uint64 n => .ok (.int (UInt64.ofNat n).toInt64.toInt)
    | _ => .internalError "type error in Core IR uint64WrapToInt"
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
  | .floatToFloat32 =>
    match v with
    | .float f => checkFiniteFloat32 f.toFloat32
    | _ => .internalError "type error in Core IR floatToFloat32"
  | .floatToInt =>
    let mName := match resTy with | .adt n => n | _ => "Maybe$$1_Int"
    match v with
    | .float f =>
      if !f.isNaN && !f.isInf && f >= -9223372036854775808.0 && f < 9223372036854775808.0 then
        .ok (.ctor mName 1 [.int f.toInt64.toInt])
      else
        .ok (.ctor mName 0 [])
    | _ => .internalError "type error in Core IR floatToInt"
  | .floatToBits =>
    match v with
    | .float f => .ok (.uint64 (f + 0.0).toBits.toNat)
    | _ => .internalError "type error in Core IR floatToBits"
  | .floatFromBits =>
    let mName := match resTy with | .adt n => n | _ => "Maybe$$1_Float"
    match v with
    | .uint64 n =>
      let f := Float.ofBits (UInt64.ofNat n)
      if !f.isNaN && !f.isInf then .ok (.ctor mName 1 [.float f])
      else .ok (.ctor mName 0 [])
    | _ => .internalError "type error in Core IR floatFromBits"
  | .float32Neg =>
    match v with
    | .float32 f => checkFiniteFloat32 (-f)
    | _ => .internalError "type error in Core IR float32Neg"
  | .float32Abs =>
    match v with
    | .float32 f => checkFiniteFloat32 (Float32.abs f)
    | _ => .internalError "type error in Core IR float32Abs"
  | .float32Sqrt =>
    match v with
    | .float32 f =>
      if f < (0.0 : Float32) then .trap .nonFiniteFloat
      else checkFiniteFloat32 (Float32.sqrt f)
    | _ => .internalError "type error in Core IR float32Sqrt"
  | .float32FromInt =>
    match v with
    | .int n => checkFiniteFloat32 (Float32.ofInt n)
    | _ => .internalError "type error in Core IR float32FromInt"
  | .float32ToFloat =>
    match v with
    | .float32 f => checkFiniteFloat f.toFloat
    | _ => .internalError "type error in Core IR float32ToFloat"
  | .float32ToInt =>
    let mName := match resTy with | .adt n => n | _ => "Maybe$$1_Int"
    match v with
    | .float32 f =>
      if !f.isNaN && !f.isInf && f >= (-9223372036854775808.0 : Float32) && f < (9223372036854775808.0 : Float32) then
        .ok (.ctor mName 1 [.int f.toInt64.toInt])
      else
        .ok (.ctor mName 0 [])
    | _ => .internalError "type error in Core IR float32ToInt"
  | .float32ToBits =>
    match v with
    | .float32 f => .ok (.uint32 (f + 0.0).toBits.toNat)
    | _ => .internalError "type error in Core IR float32ToBits"
  | .float32FromBits =>
    let mName := match resTy with | .adt n => n | _ => "Maybe$$1_Float32"
    match v with
    | .uint32 n =>
      let f := Float32.ofBits (UInt32.ofNat n)
      if !f.isNaN && !f.isInf then .ok (.ctor mName 1 [.float32 f])
      else .ok (.ctor mName 0 [])
    | _ => .internalError "type error in Core IR float32FromBits"
  | .floatMathUn false mop =>
    match v with
    | .float f => evalFloatMathUn64 mop f
    | _ => .internalError "type error in Core IR floatMathUn64"
  | .floatMathUn true mop =>
    match v with
    | .float32 f => evalFloatMathUn32 mop f
    | _ => .internalError "type error in Core IR floatMathUn32"
  | .vecNeg dim =>
    match dim, v with
    | 2, .vec2 x y => checkFiniteVec2 (-x) (-y)
    | 3, .vec3 x y z => checkFiniteVec3 (-x) (-y) (-z)
    | 4, .vec4 x y z w => checkFiniteVec4 (-x) (-y) (-z) (-w)
    | _, _ => .internalError "type error in Core IR vecNeg"
  | .vecLength dim =>
    match dim, v with
    | 2, .vec2 x y => checkFiniteFloat32 (Float32.sqrt (x * x + y * y))
    | 3, .vec3 x y z => checkFiniteFloat32 (Float32.sqrt (x * x + y * y + z * z))
    | 4, .vec4 x y z w => checkFiniteFloat32 (Float32.sqrt (x * x + y * y + z * z + w * w))
    | _, _ => .internalError "type error in Core IR vecLength"
  | .vecProj dim idx =>
    match dim, idx, v with
    | 2, 0, .vec2 x _ => .ok (.float32 x)
    | 2, 1, .vec2 _ y => .ok (.float32 y)
    | 3, 0, .vec3 x _ _ => .ok (.float32 x)
    | 3, 1, .vec3 _ y _ => .ok (.float32 y)
    | 3, 2, .vec3 _ _ z => .ok (.float32 z)
    | 4, 0, .vec4 x _ _ _ => .ok (.float32 x)
    | 4, 1, .vec4 _ y _ _ => .ok (.float32 y)
    | 4, 2, .vec4 _ _ z _ => .ok (.float32 z)
    | 4, 3, .vec4 _ _ _ w => .ok (.float32 w)
    | _, _, _ => .internalError "type error in Core IR vecProj"
  | .byteToInt =>
    match v with
    | .byte n => .ok (.int (Int.ofNat n))
    | _ => .internalError "type error in Core IR byteToInt"
  | .byteWrapFromInt =>
    match v with
    | .int n => .ok (.byte (Int8.ofInt n).toUInt8.toNat)
    | _ => .internalError "type error in Core IR byteWrapFromInt"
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
  | .stringFromFloat =>
    match v with
    | .float f => .ok (.string (formatFiniteFloat f))
    | _ => .internalError "type error in Core IR stringFromFloat"
  | .floatParse =>
    let mbName := match resTy with | .adt n => n | _ => "Maybe$$1_Float"
    let parseStrictDecimalFloat (s : String) : Option Float :=
      let cs := s.toList
      let (isNeg, rest0) :=
        match cs with
        | '-' :: r => (true, r)
        | '+' :: r => (false, r)
        | _ => (false, cs)
      let rec takeDigits (xs : List Char) (acc : List Nat) : List Nat × List Char :=
        match xs with
        | c :: r =>
          if '0' <= c && c <= '9' then takeDigits r ((c.toNat - '0'.toNat) :: acc)
          else (acc.reverse, xs)
        | [] => (acc.reverse, [])
      let (intDigs, rest1) := takeDigits rest0 []
      let (fracDigs, rest2) :=
        match rest1 with
        | '.' :: r => takeDigits r []
        | _ => ([], rest1)
      if intDigs.isEmpty && fracDigs.isEmpty then none
      else
        let parseExp : List Char -> Option Int
          | [] => some 0
          | c :: r =>
            if c == 'e' || c == 'E' then
              let (eNeg, r1) :=
                match r with
                | '-' :: r' => (true, r')
                | '+' :: r' => (false, r')
                | _ => (false, r)
              let (eDigs, r2) := takeDigits r1 []
              if eDigs.isEmpty || !r2.isEmpty then none
              else
                let mag := eDigs.foldl (fun a d => if a > 100000 then 100000 else a * 10 + d) 0
                some (if eNeg then -(Int.ofNat mag) else Int.ofNat mag)
            else none
        match parseExp rest2 with
        | none => none
        | some rawExp =>
          let allDigs := (intDigs ++ fracDigs).dropWhile (· == 0)
          match allDigs with
          | [] => some (if isNeg then -0.0 else 0.0)
          | _ =>
            let trimmed := allDigs.take 24
            let droppedLow := allDigs.length - trimmed.length
            let mant := trimmed.foldl (fun a d => a * 10 + d) 0
            let effExp : Int := rawExp - Int.ofNat fracDigs.length + Int.ofNat droppedLow
            if effExp > 400 then none
            else if effExp < -400 then some (if isNeg then -0.0 else 0.0)
            else
              let absF :=
                if effExp < 0 then Float.ofScientific mant true (-effExp).toNat
                else Float.ofScientific mant false effExp.toNat
              if !absF.isFinite then none
              else some (if isNeg then -absF else absF)
    match v with
    | .strSlice s =>
      match parseStrictDecimalFloat s with
      | some f =>
        if !f.isNaN && !f.isInf then .ok (.ctor mbName 1 [.float f])
        else .ok (.ctor mbName 0 [])
      | none => .ok (.ctor mbName 0 [])
    | _ => .internalError "type error in Core IR floatParse"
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
  | .stringFromUtf8Lossy =>
    match v with
    | .array elems =>
      let rec toBytesL : List Val -> Option (List Nat)
        | [] => some []
        | .byte b :: rest =>
          match toBytesL rest with
          | some bs => some (b :: bs)
          | none => none
        | _ => none
      match toBytesL elems with
      | none => .internalError "non-Byte element in Core IR stringFromUtf8Lossy"
      | some bs => .ok (.string (decodeUtf8Lossy bs))
    | _ => .internalError "type error in Core IR stringFromUtf8Lossy"
  | .arrayLength =>
    match v with
    | .array es => liftIntResult (checkedI64 (Int.ofNat es.length))
    | _ => .internalError "type error in Core IR arrayLength"
  | .arrayAsSlice =>
    match v with
    | .array es => .ok (.slice es)
    | _ => .internalError "type error in Core IR arrayAsSlice"
  | .sliceLen =>
    match v with
    | .slice es => liftIntResult (checkedI64 (Int.ofNat es.length))
    | _ => .internalError "type error in Core IR sliceLen"
  | .sliceToArray =>
    match v with
    | .slice es => .ok (.array es)
    | _ => .internalError "type error in Core IR sliceToArray"
  | .stringAsSlice =>
    match v with
    | .string s => .ok (.strSlice s)
    | _ => .internalError "type error in Core IR stringAsSlice"
  | .stringAsBytes =>
    match v with
    | .string s => .ok (.slice (s.toUTF8.toList.map (fun b => Val.byte b.toNat)))
    | _ => .internalError "type error in Core IR stringAsBytes"
  | .stringToBytes =>
    match v with
    | .string s => .ok (.array (s.toUTF8.toList.map (fun b => Val.byte b.toNat)))
    | _ => .internalError "type error in Core IR stringToBytes"
  | .strSliceLen =>
    match v with
    | .strSlice s => liftIntResult (checkedI64 (Int.ofNat s.toUTF8.size))
    | _ => .internalError "type error in Core IR strSliceLen"
  | .strSliceToString =>
    match v with
    | .strSlice s => .ok (.string s)
    | _ => .internalError "type error in Core IR strSliceToString"
  | .strSliceAsBytes =>
    match v with
    | .strSlice s => .ok (.slice (s.toUTF8.toList.map (fun b => Val.byte b.toNat)))
    | _ => .internalError "type error in Core IR strSliceAsBytes"
  | .strSliceToBytes =>
    match v with
    | .strSlice s => .ok (.array (s.toUTF8.toList.map (fun b => Val.byte b.toNat)))
    | _ => .internalError "type error in Core IR strSliceToBytes"
  | .boxNew => .ok (.box v)
  | .boxUnbox | .boxGet =>
    match v with
    | .box inner => .ok inner
    | _ => .internalError "type error in Core IR boxUnbox/boxGet"
  | .arenaNew => .ok (.arena ids.arena [])
  | .arenaLen =>
    match v with
    | .arena _ es => liftIntResult (checkedI64 (Int.ofNat es.length))
    | _ => .internalError "type error in Core IR arenaLen"
  | .arenaIdIndex =>
    match v with
    | .arenaId _ idx => liftIntResult (checkedI64 idx)
    | _ => .internalError "type error in Core IR arenaIdIndex"
  | .slotMapNew => .ok (.slotMap ids.slot [] [] 0)
  | .slotMapLen =>
    match v with
    | .slotMap _ _ _ liveLen => liftIntResult (checkedI64 (Int.ofNat liveLen))
    | _ => .internalError "type error in Core IR slotMapLen"
  | .compactSlotMapNew => .ok (.compactSlotMap ids.compact [] [] 0)
  | .compactSlotMapLen =>
    match v with
    | .compactSlotMap _ _ _ liveLen => liftIntResult (checkedI64 (Int.ofNat liveLen))
    | _ => .internalError "type error in Core IR compactSlotMapLen"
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
  | .compactSecMapNew =>
    match v with
    | .compactSlotMap uid _ _ _ => .ok (.secondaryMap uid [] 0)
    | _ => .internalError "type error in Core IR compactSecMapNew"
  | .gcArenaNew => .ok (.gcArena ids.arena [])
  | .gcArenaLen =>
    match v with
    | .gcArena _ es => liftIntResult (checkedI64 (Int.ofNat es.length))
    | _ => .internalError "type error in Core IR gcArenaLen"
  | .gcIdIndex =>
    match v with
    | .gcId _ idx => liftIntResult (checkedI64 idx)
    | _ => .internalError "type error in Core IR gcIdIndex"
  | .hashScalar =>
    let fnvOff : Nat := 14695981039346656037
    let mix (h x : Nat) : Nat :=
      let h64 := h &&& u64Max
      let x64 := x &&& u64Max
      let z := ((h64 ^^^ x64) * 11400714819323198485) &&& u64Max
      (z ^^^ (z >>> 30)) &&& u64Max
    let i64Bits (n : Int) : Nat :=
      if n >= 0 then n.toNat &&& u64Max else ((1 <<< 64) - ((-n).toNat % (1 <<< 64))) &&& u64Max
    let i32Bits (n : Int) : Nat :=
      if n >= 0 then n.toNat &&& u32Max else ((1 <<< 32) - ((-n).toNat % (1 <<< 32))) &&& u32Max
    let f64Bits (f : Float) : Nat := if f == 0.0 then 0 else f.toBits.toNat &&& u64Max
    let f32Bits (f : Float32) : Nat := if f == 0.0 then 0 else f.toBits.toNat &&& u32Max
    match v with
    | .int n => .ok (.uint64 (mix fnvOff (i64Bits n)))
    | .int32 n => .ok (.uint64 (mix fnvOff (i32Bits n)))
    | .uint32 n => .ok (.uint64 (mix fnvOff (n &&& u32Max)))
    | .uint64 n => .ok (.uint64 (mix fnvOff (n &&& u64Max)))
    | .byte n => .ok (.uint64 (mix fnvOff (n &&& 0xFF)))
    | .bool b => .ok (.uint64 (mix fnvOff (if b then 1 else 0)))
    | .char c => .ok (.uint64 (mix fnvOff c.toNat))
    | .unit => .ok (.uint64 (mix fnvOff 0))
    | .float f => .ok (.uint64 (mix fnvOff (f64Bits f)))
    | .float32 f => .ok (.uint64 (mix fnvOff (f32Bits f)))
    | .vec2 x y => .ok (.uint64 (mix (mix fnvOff (f32Bits x)) (f32Bits y)))
    | .vec3 x y z => .ok (.uint64 (mix (mix (mix fnvOff (f32Bits x)) (f32Bits y)) (f32Bits z)))
    | .vec4 x y z w => .ok (.uint64 (mix (mix (mix (mix fnvOff (f32Bits x)) (f32Bits y)) (f32Bits z)) (f32Bits w)))
    | .arenaId u i | .gcId u i =>
      let packed := (((i32Bits u) &&& u32Max) <<< 32) ||| ((i32Bits i) &&& u32Max)
      .ok (.uint64 (mix fnvOff packed))
    | .compactSlotId u i g =>
      let packed := (((i64Bits u) &&& 0xFFFF) <<< 48) ||| (((i64Bits g) &&& 0xFFFFFF) <<< 24) ||| ((i64Bits i) &&& 0xFFFFFF)
      .ok (.uint64 (mix fnvOff packed))
    | .slotId u i g =>
      .ok (.uint64 (mix (mix (mix fnvOff (i64Bits u)) (i32Bits g)) (i32Bits i)))
    | _ => .internalError "type error in Core IR hashScalar"
  | .hashString =>
    match v with
    | .string s =>
      let h := s.toUTF8.toList.foldl (fun acc b => (((acc ^^^ b.toNat) * 1099511628211) &&& u64Max)) 14695981039346656037
      .ok (.uint64 h)
    | _ => .internalError "type error in Core IR hashString"
  | .hashStrSlice =>
    match v with
    | .strSlice s =>
      let h := s.toUTF8.toList.foldl (fun acc b => (((acc ^^^ b.toNat) * 1099511628211) &&& u64Max)) 14695981039346656037
      .ok (.uint64 h)
    | _ => .internalError "type error in Core IR hashStrSlice"
  | .debugScalar =>
    let quoteStr (s : String) : String :=
      let body := s.toList.foldl (fun acc c =>
        if c == '"' then acc ++ "\\\""
        else if c == '\\' then acc ++ "\\\\"
        else if c == '\n' then acc ++ "\\n"
        else if c == '\r' then acc ++ "\\r"
        else if c == '\t' then acc ++ "\\t"
        else acc.push c) ""
      "\"" ++ body ++ "\""
    match v with
    | .int n => .ok (.string (toString n))
    | .int32 n => .ok (.string (toString n))
    | .uint32 n => .ok (.string (toString n))
    | .uint64 n => .ok (.string (toString n))
    | .byte n => .ok (.string (toString n))
    | .float f => .ok (.string (formatFiniteFloat f))
    | .float32 f => .ok (.string (formatFiniteFloat f.toFloat))
    | .vec2 x y => .ok (.string s!"Vec2({formatFiniteFloat x.toFloat}, {formatFiniteFloat y.toFloat})")
    | .vec3 x y z => .ok (.string s!"Vec3({formatFiniteFloat x.toFloat}, {formatFiniteFloat y.toFloat}, {formatFiniteFloat z.toFloat})")
    | .vec4 x y z w => .ok (.string s!"Vec4({formatFiniteFloat x.toFloat}, {formatFiniteFloat y.toFloat}, {formatFiniteFloat z.toFloat}, {formatFiniteFloat w.toFloat})")
    | .bool true => .ok (.string "True")
    | .bool false => .ok (.string "False")
    | .char c => .ok (.string s!"'{c}'")
    | .string s | .strSlice s => .ok (.string (quoteStr s))
    | .unit => .ok (.string "()")
    | .arenaId _ idx => .ok (.string s!"ArenaId({idx})")
    | .slotId _ idx gen => .ok (.string s!"SlotId({idx}@{gen})")
    | .compactSlotId _ idx gen => .ok (.string s!"CompactSlotId({idx}@{gen})")
    | .gcId _ idx => .ok (.string s!"GcId({idx})")
    | .arena _ _ => .ok (.string "<Arena>")
    | .slotMap _ _ _ _ => .ok (.string "<SlotMap>")
    | .compactSlotMap _ _ _ _ => .ok (.string "<CompactSlotMap>")
    | .secondaryMap _ _ _ => .ok (.string "<SecondaryMap>")
    | .gcArena _ _ => .ok (.string "<GcArena>")
    | .closure _ _ | .gcRemapFn _ _ _ => .ok (.string "<fn>")
    | _ => .ok (.string "<opaque>")
  | .consoleReadLine | .fileOpenWrite | .fileOpenAppend | .fileOpenRead | .fileReadAll | .fileReadBytes | .fileClose
  | .fileExists | .fileRemove | .fileSync | .fileSize | .fileLock | .fileUnlock | .dirList | .dirCreateAll | .dirRemoveAll
  | .processArgs | .envGet | .timeNowMs | .timeMonotonicMs | .timeMonotonicNs | .timeSleepMs
  | .chanNew | .chanCloneSender | .chanCloseSender | .chanRecv | .chanTryRecv | .chanCloseReceiver
  | .oneshotNew | .oneshotRecv
  | .reqChanNew | .reqChanCloneSender | .reqChanCloseSender | .reqChanAccept | .reqChanCloseReceiver
  | .cancelNew | .cancelCloneToken | .cancelTrigger | .cancelCloseTrigger | .cancelIsCancelled | .cancelCloseToken
  | .crashSnapOpen | .crashSnapClose
  | .signalInstallInterrupt | .signalWasInterrupted | .signalClearInterrupt | .osRandomBytes =>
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
  | .float32Add => match lhs, rhs with | .float32 a, .float32 b => checkFiniteFloat32 (a + b) | _, _ => .internalError "type error in float32Add"
  | .float32Sub => match lhs, rhs with | .float32 a, .float32 b => checkFiniteFloat32 (a - b) | _, _ => .internalError "type error in float32Sub"
  | .float32Mul => match lhs, rhs with | .float32 a, .float32 b => checkFiniteFloat32 (a * b) | _, _ => .internalError "type error in float32Mul"
  | .float32Div => match lhs, rhs with | .float32 a, .float32 b => checkFiniteFloat32 (a / b) | _, _ => .internalError "type error in float32Div"
  | .float32Lt => match lhs, rhs with | .float32 a, .float32 b => .ok (.bool (a < b)) | _, _ => .internalError "type error in float32Lt"
  | .float32Le => match lhs, rhs with | .float32 a, .float32 b => .ok (.bool (a <= b)) | _, _ => .internalError "type error in float32Le"
  | .float32Gt => match lhs, rhs with | .float32 a, .float32 b => .ok (.bool (a > b)) | _, _ => .internalError "type error in float32Gt"
  | .float32Ge => match lhs, rhs with | .float32 a, .float32 b => .ok (.bool (a >= b)) | _, _ => .internalError "type error in float32Ge"
  | .float32Eq => match lhs, rhs with | .float32 a, .float32 b => .ok (.bool (a == b)) | _, _ => .internalError "type error in float32Eq"
  | .float32Neq => match lhs, rhs with | .float32 a, .float32 b => .ok (.bool (a != b)) | _, _ => .internalError "type error in float32Neq"
  | .float32Compare =>
    match lhs, rhs with
    | .float32 a, .float32 b => .ok (ordVal (if a < b then -1 else if a == b then 0 else 1))
    | _, _ => .internalError "type error in float32Compare"
  | .floatMathBin false mop =>
    match lhs, rhs with
    | .float a, .float b => evalFloatMathBin64 mop a b
    | _, _ => .internalError "type error in floatMathBin64"
  | .floatMathBin true mop =>
    match lhs, rhs with
    | .float32 a, .float32 b => evalFloatMathBin32 mop a b
    | _, _ => .internalError "type error in floatMathBin32"
  | .fixedAdd w =>
    match w, lhs, rhs with
    | .i64, .int a, .int b => liftIntResult (i64Add a b)
    | .i32, .int32 a, .int32 b => liftInt32Result (i32Add a b)
    | .u32, .uint32 a, .uint32 b => if a + b <= u32Max then .ok (.uint32 (a + b)) else .trap .intOverflow
    | .u64, .uint64 a, .uint64 b => if a + b <= u64Max then .ok (.uint64 (a + b)) else .trap .intOverflow
    | .u8, .byte a, .byte b => if a + b <= 255 then .ok (.byte (a + b)) else .trap .byteOverflow
    | _, _, _ => .internalError "type error in fixedAdd"
  | .fixedSub w =>
    match w, lhs, rhs with
    | .i64, .int a, .int b => liftIntResult (i64Sub a b)
    | .i32, .int32 a, .int32 b => liftInt32Result (i32Sub a b)
    | .u32, .uint32 a, .uint32 b => if a >= b then .ok (.uint32 (a - b)) else .trap .intOverflow
    | .u64, .uint64 a, .uint64 b => if a >= b then .ok (.uint64 (a - b)) else .trap .intOverflow
    | .u8, .byte a, .byte b => if a >= b then .ok (.byte (a - b)) else .trap .byteOverflow
    | _, _, _ => .internalError "type error in fixedSub"
  | .fixedMul w =>
    match w, lhs, rhs with
    | .i64, .int a, .int b => liftIntResult (i64Mul a b)
    | .i32, .int32 a, .int32 b => liftInt32Result (i32Mul a b)
    | .u32, .uint32 a, .uint32 b => if a * b <= u32Max then .ok (.uint32 (a * b)) else .trap .intOverflow
    | .u64, .uint64 a, .uint64 b => if a * b <= u64Max then .ok (.uint64 (a * b)) else .trap .intOverflow
    | .u8, .byte a, .byte b => if a * b <= 255 then .ok (.byte (a * b)) else .trap .byteOverflow
    | _, _, _ => .internalError "type error in fixedMul"
  | .fixedDiv w =>
    match w, lhs, rhs with
    | .i64, .int a, .int b => liftIntResult (i64EDiv a b)
    | .i32, .int32 a, .int32 b => liftInt32Result (i32EDiv a b)
    | .u32, .uint32 a, .uint32 b => if b == 0 then .trap .divByZero else .ok (.uint32 (a / b))
    | .u64, .uint64 a, .uint64 b => if b == 0 then .trap .divByZero else .ok (.uint64 (a / b))
    | .u8, .byte a, .byte b => if b == 0 then .trap .divByZero else .ok (.byte (a / b))
    | _, _, _ => .internalError "type error in fixedDiv"
  | .fixedMod w =>
    match w, lhs, rhs with
    | .i64, .int a, .int b => liftIntResult (i64EMod a b)
    | .i32, .int32 a, .int32 b => liftInt32Result (i32EMod a b)
    | .u32, .uint32 a, .uint32 b => if b == 0 then .trap .divByZero else .ok (.uint32 (a % b))
    | .u64, .uint64 a, .uint64 b => if b == 0 then .trap .divByZero else .ok (.uint64 (a % b))
    | .u8, .byte a, .byte b => if b == 0 then .trap .divByZero else .ok (.byte (a % b))
    | _, _, _ => .internalError "type error in fixedMod"
  | .int32Quot =>
    match lhs, rhs with
    | .int32 a, .int32 b =>
      if b == 0 then .trap .divByZero
      else if a == i32Min && b == -1 then .trap .intOverflow
      else liftInt32Result (checkedI32 (Int.tdiv a b))
    | _, _ => .internalError "type error in int32Quot"
  | .int32Rem =>
    match lhs, rhs with
    | .int32 a, .int32 b =>
      if b == 0 then .trap .divByZero
      else if a == i32Min && b == -1 then .trap .intOverflow
      else liftInt32Result (checkedI32 (Int.tmod a b))
    | _, _ => .internalError "type error in int32Rem"
  | .fixedEq w =>
    match w, lhs, rhs with
    | .i64, .int a, .int b => .ok (.bool (a == b))
    | .i32, .int32 a, .int32 b => .ok (.bool (a == b))
    | .u32, .uint32 a, .uint32 b => .ok (.bool (a == b))
    | .u64, .uint64 a, .uint64 b => .ok (.bool (a == b))
    | .u8, .byte a, .byte b => .ok (.bool (a == b))
    | _, _, _ => .internalError "type error in fixedEq"
  | .fixedNeq w =>
    match w, lhs, rhs with
    | .i64, .int a, .int b => .ok (.bool (a != b))
    | .i32, .int32 a, .int32 b => .ok (.bool (a != b))
    | .u32, .uint32 a, .uint32 b => .ok (.bool (a != b))
    | .u64, .uint64 a, .uint64 b => .ok (.bool (a != b))
    | .u8, .byte a, .byte b => .ok (.bool (a != b))
    | _, _, _ => .internalError "type error in fixedNeq"
  | .fixedLt w =>
    match w, lhs, rhs with
    | .i64, .int a, .int b => .ok (.bool (a < b))
    | .i32, .int32 a, .int32 b => .ok (.bool (a < b))
    | .u32, .uint32 a, .uint32 b => .ok (.bool (a < b))
    | .u64, .uint64 a, .uint64 b => .ok (.bool (a < b))
    | .u8, .byte a, .byte b => .ok (.bool (a < b))
    | _, _, _ => .internalError "type error in fixedLt"
  | .fixedLe w =>
    match w, lhs, rhs with
    | .i64, .int a, .int b => .ok (.bool (a <= b))
    | .i32, .int32 a, .int32 b => .ok (.bool (a <= b))
    | .u32, .uint32 a, .uint32 b => .ok (.bool (a <= b))
    | .u64, .uint64 a, .uint64 b => .ok (.bool (a <= b))
    | .u8, .byte a, .byte b => .ok (.bool (a <= b))
    | _, _, _ => .internalError "type error in fixedLe"
  | .fixedGt w =>
    match w, lhs, rhs with
    | .i64, .int a, .int b => .ok (.bool (a > b))
    | .i32, .int32 a, .int32 b => .ok (.bool (a > b))
    | .u32, .uint32 a, .uint32 b => .ok (.bool (a > b))
    | .u64, .uint64 a, .uint64 b => .ok (.bool (a > b))
    | .u8, .byte a, .byte b => .ok (.bool (a > b))
    | _, _, _ => .internalError "type error in fixedGt"
  | .fixedGe w =>
    match w, lhs, rhs with
    | .i64, .int a, .int b => .ok (.bool (a >= b))
    | .i32, .int32 a, .int32 b => .ok (.bool (a >= b))
    | .u32, .uint32 a, .uint32 b => .ok (.bool (a >= b))
    | .u64, .uint64 a, .uint64 b => .ok (.bool (a >= b))
    | .u8, .byte a, .byte b => .ok (.bool (a >= b))
    | _, _, _ => .internalError "type error in fixedGe"
  | .fixedCompare w =>
    match w, lhs, rhs with
    | .i64, .int a, .int b => .ok (ordVal (if a < b then -1 else if a == b then 0 else 1))
    | .i32, .int32 a, .int32 b => .ok (ordVal (if a < b then -1 else if a == b then 0 else 1))
    | .u32, .uint32 a, .uint32 b => .ok (ordVal (if a < b then -1 else if a == b then 0 else 1))
    | .u64, .uint64 a, .uint64 b => .ok (ordVal (if a < b then -1 else if a == b then 0 else 1))
    | .u8, .byte a, .byte b => .ok (ordVal (if a < b then -1 else if a == b then 0 else 1))
    | _, _, _ => .internalError "type error in fixedCompare"
  | .intWrapAdd w =>
    match w, lhs, rhs with
    | .i64, .int a, .int b => .ok (.int (Int64.ofInt a + Int64.ofInt b).toInt)
    | .i32, .int32 a, .int32 b => .ok (.int32 (Int32.ofInt a + Int32.ofInt b).toInt)
    | .u32, .uint32 a, .uint32 b => .ok (.uint32 (UInt32.ofNat a + UInt32.ofNat b).toNat)
    | .u64, .uint64 a, .uint64 b => .ok (.uint64 (UInt64.ofNat a + UInt64.ofNat b).toNat)
    | .u8, .byte a, .byte b => .ok (.byte (UInt8.ofNat a + UInt8.ofNat b).toNat)
    | _, _, _ => .internalError "type error in intWrapAdd"
  | .intWrapSub w =>
    match w, lhs, rhs with
    | .i64, .int a, .int b => .ok (.int (Int64.ofInt a - Int64.ofInt b).toInt)
    | .i32, .int32 a, .int32 b => .ok (.int32 (Int32.ofInt a - Int32.ofInt b).toInt)
    | .u32, .uint32 a, .uint32 b => .ok (.uint32 (UInt32.ofNat a - UInt32.ofNat b).toNat)
    | .u64, .uint64 a, .uint64 b => .ok (.uint64 (UInt64.ofNat a - UInt64.ofNat b).toNat)
    | .u8, .byte a, .byte b => .ok (.byte (UInt8.ofNat a - UInt8.ofNat b).toNat)
    | _, _, _ => .internalError "type error in intWrapSub"
  | .intWrapMul w =>
    match w, lhs, rhs with
    | .i64, .int a, .int b => .ok (.int (Int64.ofInt a * Int64.ofInt b).toInt)
    | .i32, .int32 a, .int32 b => .ok (.int32 (Int32.ofInt a * Int32.ofInt b).toInt)
    | .u32, .uint32 a, .uint32 b => .ok (.uint32 (UInt32.ofNat a * UInt32.ofNat b).toNat)
    | .u64, .uint64 a, .uint64 b => .ok (.uint64 (UInt64.ofNat a * UInt64.ofNat b).toNat)
    | .u8, .byte a, .byte b => .ok (.byte (UInt8.ofNat a * UInt8.ofNat b).toNat)
    | _, _, _ => .internalError "type error in intWrapMul"
  | .intBitAnd w =>
    match w, lhs, rhs with
    | .i64, .int a, .int b => .ok (.int (Int64.ofInt a &&& Int64.ofInt b).toInt)
    | .i32, .int32 a, .int32 b => .ok (.int32 (Int32.ofInt a &&& Int32.ofInt b).toInt)
    | .u32, .uint32 a, .uint32 b => .ok (.uint32 (UInt32.ofNat a &&& UInt32.ofNat b).toNat)
    | .u64, .uint64 a, .uint64 b => .ok (.uint64 (UInt64.ofNat a &&& UInt64.ofNat b).toNat)
    | .u8, .byte a, .byte b => .ok (.byte (UInt8.ofNat a &&& UInt8.ofNat b).toNat)
    | _, _, _ => .internalError "type error in intBitAnd"
  | .intBitOr w =>
    match w, lhs, rhs with
    | .i64, .int a, .int b => .ok (.int (Int64.ofInt a ||| Int64.ofInt b).toInt)
    | .i32, .int32 a, .int32 b => .ok (.int32 (Int32.ofInt a ||| Int32.ofInt b).toInt)
    | .u32, .uint32 a, .uint32 b => .ok (.uint32 (UInt32.ofNat a ||| UInt32.ofNat b).toNat)
    | .u64, .uint64 a, .uint64 b => .ok (.uint64 (UInt64.ofNat a ||| UInt64.ofNat b).toNat)
    | .u8, .byte a, .byte b => .ok (.byte (UInt8.ofNat a ||| UInt8.ofNat b).toNat)
    | _, _, _ => .internalError "type error in intBitOr"
  | .intBitXor w =>
    match w, lhs, rhs with
    | .i64, .int a, .int b => .ok (.int (Int64.ofInt a ^^^ Int64.ofInt b).toInt)
    | .i32, .int32 a, .int32 b => .ok (.int32 (Int32.ofInt a ^^^ Int32.ofInt b).toInt)
    | .u32, .uint32 a, .uint32 b => .ok (.uint32 (UInt32.ofNat a ^^^ UInt32.ofNat b).toNat)
    | .u64, .uint64 a, .uint64 b => .ok (.uint64 (UInt64.ofNat a ^^^ UInt64.ofNat b).toNat)
    | .u8, .byte a, .byte b => .ok (.byte (UInt8.ofNat a ^^^ UInt8.ofNat b).toNat)
    | _, _, _ => .internalError "type error in intBitXor"
  | .intShl w =>
    match w, lhs, rhs with
    | .i64, .int a, .int n =>
      if n < 0 || n >= 64 then .trap .invalidShift
      else .ok (.int ((Int64.ofInt a).toUInt64 <<< UInt64.ofNat n.toNat).toInt64.toInt)
    | .i32, .int32 a, .int n =>
      if n < 0 || n >= 32 then .trap .invalidShift
      else .ok (.int32 ((Int32.ofInt a).toUInt32 <<< UInt32.ofNat n.toNat).toInt32.toInt)
    | .u32, .uint32 a, .int n =>
      if n < 0 || n >= 32 then .trap .invalidShift
      else .ok (.uint32 (UInt32.ofNat a <<< UInt32.ofNat n.toNat).toNat)
    | .u64, .uint64 a, .int n =>
      if n < 0 || n >= 64 then .trap .invalidShift
      else .ok (.uint64 (UInt64.ofNat a <<< UInt64.ofNat n.toNat).toNat)
    | .u8, .byte a, .int n =>
      if n < 0 || n >= 8 then .trap .invalidShift
      else .ok (.byte (UInt8.ofNat a <<< UInt8.ofNat n.toNat).toNat)
    | _, _, _ => .internalError "type error in intShl"
  | .intLshr w =>
    match w, lhs, rhs with
    | .i64, .int a, .int n =>
      if n < 0 || n >= 64 then .trap .invalidShift
      else .ok (.int ((Int64.ofInt a).toUInt64 >>> UInt64.ofNat n.toNat).toInt64.toInt)
    | .i32, .int32 a, .int n =>
      if n < 0 || n >= 32 then .trap .invalidShift
      else .ok (.int32 ((Int32.ofInt a).toUInt32 >>> UInt32.ofNat n.toNat).toInt32.toInt)
    | .u32, .uint32 a, .int n =>
      if n < 0 || n >= 32 then .trap .invalidShift
      else .ok (.uint32 (UInt32.ofNat a >>> UInt32.ofNat n.toNat).toNat)
    | .u64, .uint64 a, .int n =>
      if n < 0 || n >= 64 then .trap .invalidShift
      else .ok (.uint64 (UInt64.ofNat a >>> UInt64.ofNat n.toNat).toNat)
    | .u8, .byte a, .int n =>
      if n < 0 || n >= 8 then .trap .invalidShift
      else .ok (.byte (UInt8.ofNat a >>> UInt8.ofNat n.toNat).toNat)
    | _, _, _ => .internalError "type error in intLshr"
  | .intAshr w =>
    match w, lhs, rhs with
    | .i64, .int a, .int n =>
      if n < 0 || n >= 64 then .trap .invalidShift
      else
        let bits := bitAshrBits 64 (a < 0) (Int64.ofInt a).toUInt64.toNat n.toNat
        .ok (.int (UInt64.ofNat bits).toInt64.toInt)
    | .i32, .int32 a, .int n =>
      if n < 0 || n >= 32 then .trap .invalidShift
      else
        let bits := bitAshrBits 32 (a < 0) (Int32.ofInt a).toUInt32.toNat n.toNat
        .ok (.int32 (UInt32.ofNat bits).toInt32.toInt)
    | _, _, _ => .internalError "type error in intAshr"
  | .intRotl w =>
    match w, lhs, rhs with
    | .i64, .int a, .int n =>
      if n < 0 || n >= 64 then .trap .invalidShift
      else
        let bits := bitRotl 64 (Int64.ofInt a).toUInt64.toNat n.toNat
        .ok (.int (UInt64.ofNat bits).toInt64.toInt)
    | .i32, .int32 a, .int n =>
      if n < 0 || n >= 32 then .trap .invalidShift
      else
        let bits := bitRotl 32 (Int32.ofInt a).toUInt32.toNat n.toNat
        .ok (.int32 (UInt32.ofNat bits).toInt32.toInt)
    | .u32, .uint32 a, .int n =>
      if n < 0 || n >= 32 then .trap .invalidShift
      else .ok (.uint32 (bitRotl 32 a n.toNat))
    | .u64, .uint64 a, .int n =>
      if n < 0 || n >= 64 then .trap .invalidShift
      else .ok (.uint64 (bitRotl 64 a n.toNat))
    | .u8, .byte a, .int n =>
      if n < 0 || n >= 8 then .trap .invalidShift
      else .ok (.byte (bitRotl 8 a n.toNat))
    | _, _, _ => .internalError "type error in intRotl"
  | .intRotr w =>
    match w, lhs, rhs with
    | .i64, .int a, .int n =>
      if n < 0 || n >= 64 then .trap .invalidShift
      else
        let bits := bitRotr 64 (Int64.ofInt a).toUInt64.toNat n.toNat
        .ok (.int (UInt64.ofNat bits).toInt64.toInt)
    | .i32, .int32 a, .int n =>
      if n < 0 || n >= 32 then .trap .invalidShift
      else
        let bits := bitRotr 32 (Int32.ofInt a).toUInt32.toNat n.toNat
        .ok (.int32 (UInt32.ofNat bits).toInt32.toInt)
    | .u32, .uint32 a, .int n =>
      if n < 0 || n >= 32 then .trap .invalidShift
      else .ok (.uint32 (bitRotr 32 a n.toNat))
    | .u64, .uint64 a, .int n =>
      if n < 0 || n >= 64 then .trap .invalidShift
      else .ok (.uint64 (bitRotr 64 a n.toNat))
    | .u8, .byte a, .int n =>
      if n < 0 || n >= 8 then .trap .invalidShift
      else .ok (.byte (bitRotr 8 a n.toNat))
    | _, _, _ => .internalError "type error in intRotr"
  | .vecAdd dim =>
    match dim, lhs, rhs with
    | 2, .vec2 x1 y1, .vec2 x2 y2 => checkFiniteVec2 (x1 + x2) (y1 + y2)
    | 3, .vec3 x1 y1 z1, .vec3 x2 y2 z2 => checkFiniteVec3 (x1 + x2) (y1 + y2) (z1 + z2)
    | 4, .vec4 x1 y1 z1 w1, .vec4 x2 y2 z2 w2 => checkFiniteVec4 (x1 + x2) (y1 + y2) (z1 + z2) (w1 + w2)
    | _, _, _ => .internalError "type error in vecAdd"
  | .vecSub dim =>
    match dim, lhs, rhs with
    | 2, .vec2 x1 y1, .vec2 x2 y2 => checkFiniteVec2 (x1 - x2) (y1 - y2)
    | 3, .vec3 x1 y1 z1, .vec3 x2 y2 z2 => checkFiniteVec3 (x1 - x2) (y1 - y2) (z1 - z2)
    | 4, .vec4 x1 y1 z1 w1, .vec4 x2 y2 z2 w2 => checkFiniteVec4 (x1 - x2) (y1 - y2) (z1 - z2) (w1 - w2)
    | _, _, _ => .internalError "type error in vecSub"
  | .vecMul dim =>
    match dim, lhs, rhs with
    | 2, .vec2 x1 y1, .vec2 x2 y2 => checkFiniteVec2 (x1 * x2) (y1 * y2)
    | 3, .vec3 x1 y1 z1, .vec3 x2 y2 z2 => checkFiniteVec3 (x1 * x2) (y1 * y2) (z1 * z2)
    | 4, .vec4 x1 y1 z1 w1, .vec4 x2 y2 z2 w2 => checkFiniteVec4 (x1 * x2) (y1 * y2) (z1 * z2) (w1 * w2)
    | _, _, _ => .internalError "type error in vecMul"
  | .vecDiv dim =>
    match dim, lhs, rhs with
    | 2, .vec2 x1 y1, .vec2 x2 y2 => checkFiniteVec2 (x1 / x2) (y1 / y2)
    | 3, .vec3 x1 y1 z1, .vec3 x2 y2 z2 => checkFiniteVec3 (x1 / x2) (y1 / y2) (z1 / z2)
    | 4, .vec4 x1 y1 z1 w1, .vec4 x2 y2 z2 w2 => checkFiniteVec4 (x1 / x2) (y1 / y2) (z1 / z2) (w1 / w2)
    | _, _, _ => .internalError "type error in vecDiv"
  | .vecEq dim =>
    match dim, lhs, rhs with
    | 2, .vec2 x1 y1, .vec2 x2 y2 => .ok (.bool (x1 == x2 && y1 == y2))
    | 3, .vec3 x1 y1 z1, .vec3 x2 y2 z2 => .ok (.bool (x1 == x2 && y1 == y2 && z1 == z2))
    | 4, .vec4 x1 y1 z1 w1, .vec4 x2 y2 z2 w2 => .ok (.bool (x1 == x2 && y1 == y2 && z1 == z2 && w1 == w2))
    | _, _, _ => .internalError "type error in vecEq"
  | .vecNeq dim =>
    match dim, lhs, rhs with
    | 2, .vec2 x1 y1, .vec2 x2 y2 => .ok (.bool (!(x1 == x2 && y1 == y2)))
    | 3, .vec3 x1 y1 z1, .vec3 x2 y2 z2 => .ok (.bool (!(x1 == x2 && y1 == y2 && z1 == z2)))
    | 4, .vec4 x1 y1 z1 w1, .vec4 x2 y2 z2 w2 => .ok (.bool (!(x1 == x2 && y1 == y2 && z1 == z2 && w1 == w2)))
    | _, _, _ => .internalError "type error in vecNeq"
  | .vecScale dim =>
    match dim, lhs, rhs with
    | 2, .vec2 x y, .float32 s => checkFiniteVec2 (x * s) (y * s)
    | 3, .vec3 x y z, .float32 s => checkFiniteVec3 (x * s) (y * s) (z * s)
    | 4, .vec4 x y z w, .float32 s => checkFiniteVec4 (x * s) (y * s) (z * s) (w * s)
    | _, _, _ => .internalError "type error in vecScale"
  | .vecDot dim =>
    match dim, lhs, rhs with
    | 2, .vec2 x1 y1, .vec2 x2 y2 => checkFiniteFloat32 (x1 * x2 + y1 * y2)
    | 3, .vec3 x1 y1 z1, .vec3 x2 y2 z2 => checkFiniteFloat32 (x1 * x2 + y1 * y2 + z1 * z2)
    | 4, .vec4 x1 y1 z1 w1, .vec4 x2 y2 z2 w2 => checkFiniteFloat32 (x1 * x2 + y1 * y2 + z1 * z2 + w1 * w2)
    | _, _, _ => .internalError "type error in vecDot"
  | .vec3Cross =>
    match lhs, rhs with
    | .vec3 x1 y1 z1, .vec3 x2 y2 z2 =>
      checkFiniteVec3 (y1 * z2 - z1 * y2) (z1 * x2 - x1 * z2) (x1 * y2 - y1 * x2)
    | _, _ => .internalError "type error in vec3Cross"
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
  | .arenaIdCompare =>
    match lhs, rhs with
    | .arenaId u1 i1, .arenaId u2 i2 =>
      let c := if u1 < u2 then -1 else if u1 > u2 then 1 else if i1 < i2 then -1 else if i1 > i2 then 1 else 0
      .ok (ordVal c)
    | _, _ => .internalError "type error in arenaIdCompare"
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
  | .eqCompactSlotId =>
    match lhs, rhs with
    | .compactSlotId u1 i1 g1, .compactSlotId u2 i2 g2 => .ok (.bool (u1 == u2 && i1 == i2 && g1 == g2))
    | _, _ => .internalError "type error in eqCompactSlotId"
  | .neqCompactSlotId =>
    match lhs, rhs with
    | .compactSlotId u1 i1 g1, .compactSlotId u2 i2 g2 => .ok (.bool (!(u1 == u2 && i1 == i2 && g1 == g2)))
    | _, _ => .internalError "type error in neqCompactSlotId"
  | .compactSlotIdCompare =>
    match lhs, rhs with
    | .compactSlotId u1 i1 g1, .compactSlotId u2 i2 g2 =>
      let c :=
        if u1 < u2 then -1 else if u1 > u2 then 1
        else if i1 < i2 then -1 else if i1 > i2 then 1
        else if g1 < g2 then -1 else if g1 > g2 then 1 else 0
      .ok (ordVal c)
    | _, _ => .internalError "type error in compactSlotIdCompare"
  | .eqGcId =>
    match lhs, rhs with
    | .gcId u1 i1, .gcId u2 i2 => .ok (.bool (u1 == u2 && i1 == i2))
    | _, _ => .internalError "type error in eqGcId"
  | .neqGcId =>
    match lhs, rhs with
    | .gcId u1 i1, .gcId u2 i2 => .ok (.bool (!(u1 == u2 && i1 == i2)))
    | _, _ => .internalError "type error in neqGcId"
  | .gcIdCompare =>
    match lhs, rhs with
    | .gcId u1 i1, .gcId u2 i2 =>
      let c := if u1 < u2 then -1 else if u1 > u2 then 1 else if i1 < i2 then -1 else if i1 > i2 then 1 else 0
      .ok (ordVal c)
    | _, _ => .internalError "type error in gcIdCompare"
  | .hashCombine =>
    match lhs, rhs with
    | .uint64 h, .uint64 x =>
      let h64 := h &&& u64Max
      let x64 := x &&& u64Max
      let z := ((h64 ^^^ x64) * 11400714819323198485) &&& u64Max
      .ok (.uint64 ((z ^^^ (z >>> 30)) &&& u64Max))
    | _, _ => .internalError "type error in hashCombine"
  | .lt => match lhs, rhs with | .int a, .int b => .ok (.bool (a < b)) | _, _ => .internalError "type error in lt"
  | .le => match lhs, rhs with | .int a, .int b => .ok (.bool (a <= b)) | _, _ => .internalError "type error in le"
  | .gt => match lhs, rhs with | .int a, .int b => .ok (.bool (a > b)) | _, _ => .internalError "type error in gt"
  | .ge => match lhs, rhs with | .int a, .int b => .ok (.bool (a >= b)) | _, _ => .internalError "type error in ge"
  | .stringAppend =>
    match lhs, rhs with
    | .string a, .string b => .ok (.string (a ++ b))
    | _, _ => .internalError "type error in stringAppend"
  | .stringAppendSlice =>
    match lhs, rhs with
    | .string a, .strSlice b => .ok (.string (a ++ b))
    | _, _ => .internalError "type error in stringAppendSlice"
  | .stringPushChar =>
    match lhs, rhs with
    | .string a, .char c => .ok (.string (a.push c))
    | _, _ => .internalError "type error in stringPushChar"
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
  | .arrayAppendSlice =>
    match lhs, rhs with
    | .array a, .slice b => .ok (.array (a ++ b))
    | _, _ => .internalError "type error in arrayAppendSlice"
  | .arrayReplicate =>
    match lhs with
    | .int n =>
      if n < 0 then .trap .indexOutOfBounds
      else .ok (.array (List.replicate n.toNat rhs))
    | _ => .internalError "type error in arrayReplicate"
  | .sliceGet =>
    match lhs, rhs with
    | .slice es, .int idx =>
      if idx < 0 || idx >= Int.ofNat es.length then .trap .indexOutOfBounds
      else
        match es[idx.toNat]? with
        | some v => .ok v
        | none => .trap .indexOutOfBounds
    | _, _ => .internalError "type error in sliceGet"
  | .strSliceByteAt =>
    match lhs, rhs with
    | .strSlice s, .int idx =>
      let bs := s.toUTF8
      if idx < 0 || idx >= Int.ofNat bs.size then .trap .indexOutOfBounds
      else
        match bs.data[idx.toNat]? with
        | some b => .ok (.byte b.toNat)
        | none => .trap .indexOutOfBounds
    | _, _ => .internalError "type error in strSliceByteAt"
  | .eqStrSlice =>
    match lhs, rhs with
    | .strSlice a, .strSlice b => .ok (.bool (a == b))
    | _, _ => .internalError "type error in eqStrSlice"
  | .neqStrSlice =>
    match lhs, rhs with
    | .strSlice a, .strSlice b => .ok (.bool (a != b))
    | _, _ => .internalError "type error in neqStrSlice"
  | .strSliceCompare =>
    match lhs, rhs with
    | .strSlice a, .strSlice b =>
      .ok (ordVal (compareByteLists a.toUTF8.toList b.toUTF8.toList))
    | _, _ => .internalError "type error in strSliceCompare"
  | .arenaAlloc =>
    match lhs with
    | .arena uid es =>
      if es.length > u32Max then .trap .intOverflow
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
        if slots.length > u32Max then .trap .intOverflow
        else
          match checkedI64 (Int.ofNat slots.length) with
          | .ok idx64 =>
            let slots' := slots ++ [(0, some rhs)]
            .ok (.tuple [.slotMap uid slots' [] (liveLen + 1), .slotId uid idx64 0])
          | .trap trap => .trap trap
    | _ => .internalError "type error in slotMapInsert"
  | .compactSlotMapInsert =>
    match lhs with
    | .compactSlotMap uid slots freeList liveLen =>
      match freeList with
      | reuseIdx :: restFree =>
        match slots[reuseIdx]? with
        | some (gen, none) =>
          match checkedI64 (Int.ofNat reuseIdx) with
          | .ok idx64 =>
            let slots' := slots.set reuseIdx (gen, some rhs)
            .ok (.tuple [.compactSlotMap uid slots' restFree (liveLen + 1), .compactSlotId uid idx64 gen])
          | .trap trap => .trap trap
        | _ => .internalError "corrupted freelist in CompactSlotMap.insert"
      | [] =>
        if slots.length > 16777215 then .trap .intOverflow
        else
          match checkedI64 (Int.ofNat slots.length) with
          | .ok idx64 =>
            let slots' := slots ++ [(0, some rhs)]
            .ok (.tuple [.compactSlotMap uid slots' [] (liveLen + 1), .compactSlotId uid idx64 0])
          | .trap trap => .trap trap
    | _ => .internalError "type error in compactSlotMapInsert"
  | .gcArenaAlloc =>
    match lhs with
    | .gcArena uid es =>
      if es.length > u32Max then .trap .intOverflow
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
  | .consolePrint | .consolePrintRaw | .consoleEprint | .consoleEprintRaw
  | .fileWrite | .fileWriteBytes | .fileRename | .fileReadChunk | .fileChmod | .crashSnapCommit | .processRun
  | .chanSend | .chanRecvTimeout | .oneshotSend | .reqChanCall | .reqChanAcceptTimeout =>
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

abbrev EvalStep := ContainerIds -> ValEnv -> CoreExpr -> StepResult

def evalCloStep (prog : CoreProgram) (step : EvalStep) (ids : ContainerIds)
    (cloVal : Val) (cArgs : List Val) : StepResult :=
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
        step ids (paramEnv ++ capEnv) clo.body
  | .gcRemapFn oldUid newUid fwd =>
    match cArgs with
    | [.gcId idUid idx] =>
      if idUid != oldUid || idx < 0 then .trap .invalidHandle
      else
        match fwd.find? (fun (o, _) => o == idx.toNat) with
        | some (_, nIdx) => .ok ids (.gcId newUid (Int.ofNat nIdx))
        | none => .trap .invalidHandle
    | _ => .internalError "type error in GcArena remap closure"
  | _ => .internalError "non-closure value in Core IR primCall"

def evalGcAddNode (oldUid : Int) (oldLen : Nat)
    (fwd : List (Nat × Nat)) (order queue : List Nat) (v : Val) :
    Except StepResult (List (Nat × Nat) × List Nat × List Nat) :=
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

def evalGcBfs (prog : CoreProgram) (step : EvalStep) (ids : ContainerIds)
    (oldUid : Int) (elems : List Val) (chFn : Val) :
    Nat -> List (Nat × Nat) -> List Nat -> List Nat ->
    Except StepResult (ContainerIds × List (Nat × Nat) × List Nat)
  | 0, _, _, _ => .error .outOfSteps
  | _ + 1, fwd, ord, [] => .ok (ids, fwd, ord)
  | fuel' + 1, fwd, ord, cur :: rest =>
    match elems[cur]? with
    | none => .error (.trap .invalidHandle)
    | some curVal =>
      match evalCloStep prog step ids chFn [curVal] with
      | .ok next (.array childVals) =>
        match childVals.foldlM (fun (f, o, qAcc) c => evalGcAddNode oldUid elems.length f o qAcc c) (fwd, ord, rest) with
        | .error res => .error res
        | .ok (fwd1, ord1, q1) => evalGcBfs prog step next oldUid elems chFn fuel' fwd1 ord1 q1
      | .ok _ _ => .error (.internalError "GcArena.compact childrenFn must return Array (GcId a)")
      | other => .error other

def evalGcBuildNew (prog : CoreProgram) (step : EvalStep) (ids : ContainerIds)
    (elems : List Val) (rmFn remapIdClo : Val) :
    List Nat -> List Val -> Except StepResult (ContainerIds × List Val)
  | [], acc => .ok (ids, acc.reverse)
  | oldIdx :: rest, acc =>
    match elems[oldIdx]? with
    | none => .error (.trap .invalidHandle)
    | some oldVal =>
      match evalCloStep prog step ids rmFn [oldVal, remapIdClo] with
      | .ok next nv => evalGcBuildNew prog step next elems rmFn remapIdClo rest (nv :: acc)
      | other => .error other

def evalGcMapRoots (newUid : Int) (fwd : List (Nat × Nat)) :
    List Val -> Except StepResult (List Val)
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

def evalParMapLoop (prog : CoreProgram) (step : EvalStep) (ids : ContainerIds)
    (fVal : Val) : List Val -> List Val -> StepResult
  | [], acc => .ok ids (.array acc.reverse)
  | x :: xs, acc =>
    match evalCloStep prog step ids fVal [x] with
    | .ok next y => evalParMapLoop prog step next fVal xs (y :: acc)
    | other => other

def evalSlotMapDrainLoop (prog : CoreProgram) (step : EvalStep) (ids : ContainerIds)
    (fnVal : Val) : List (Int × Option Val) -> Val -> StepResult
  | [], acc => .ok ids acc
  | (_, none) :: rest, acc => evalSlotMapDrainLoop prog step ids fnVal rest acc
  | (_, some v) :: rest, acc =>
    match evalCloStep prog step ids fnVal [acc, v] with
    | .ok next acc' => evalSlotMapDrainLoop prog step next fnVal rest acc'
    | other => other

/-- First live slot of `slots`, with its generation. The head of the list has index `i`. -/
def nextLiveSlot : List (Int × Option Val) -> Nat -> Option (Nat × Int)
  | [], _ => none
  | (gen, some _) :: _, i => some (i, gen)
  | (_, none) :: rest, i => nextLiveSlot rest (i + 1)

def evalPrimCall (prog : CoreProgram) (step : EvalStep) (ids : ContainerIds)
    (op : CorePrimOp) (argVals : List Val) (retTy : Ty) : StepResult :=
  match op with
  | .vecNew dim =>
    match dim, argVals with
    | 2, [.float32 x, .float32 y] => (checkFiniteVec2 x y).withIds ids
    | 3, [.float32 x, .float32 y, .float32 z] => (checkFiniteVec3 x y z).withIds ids
    | 4, [.float32 x, .float32 y, .float32 z, .float32 w] => (checkFiniteVec4 x y z w).withIds ids
    | _, _ => .internalError "type/arity mismatch in Core IR vecNew"
  | .arenaTryGet =>
    match argVals with
    | [.arena uid es, .arenaId idUid idx] =>
      match retTy with
      | .adt maybeName =>
        if idUid != uid || idx < 0 || idx >= Int.ofNat es.length then
          .ok ids (.ctor maybeName 0 [])
        else
          match es[idx.toNat]? with
          | some v => .ok ids (.ctor maybeName 1 [v])
          | none => .ok ids (.ctor maybeName 0 [])
      | _ => .internalError "unexpected return type for Arena.tryGet"
    | _ => .internalError "type/arity mismatch in Core IR primCall"
  | .arenaNext =>
    match argVals with
    | [.arena uid es, .ctor _ _ prev] =>
      match retTy with
      | .adt maybeName =>
        -- Nothing ever leaves an arena, so the item after `prev` is simply the next index.
        let start? : Option Nat :=
          match prev with
          | [.arenaId idUid idx] => if idUid != uid then none else some (idx.toNat + 1)
          | _ => some 0
        match start?.filter (· < es.length) with
        | some idx => .ok ids (.ctor maybeName 1 [.arenaId uid (Int.ofNat idx)])
        | none => .ok ids (.ctor maybeName 0 [])
      | _ => .internalError "unexpected return type for Arena.next"
    | _ => .internalError "type/arity mismatch in Core IR primCall"
  | .slotMapGet =>
    match argVals with
    | [.slotMap uid slots _ _, .slotId idUid idx gen] =>
      match retTy with
      | .adt maybeName =>
        if idUid != uid || idx < 0 || idx >= Int.ofNat slots.length then
          .ok ids (.ctor maybeName 0 [])
        else
          match slots[idx.toNat]? with
          | some (slotGen, some v) =>
            if slotGen == gen then .ok ids (.ctor maybeName 1 [v])
            else .ok ids (.ctor maybeName 0 [])
          | _ => .ok ids (.ctor maybeName 0 [])
      | _ => .internalError "unexpected return type for SlotMap.get"
    | _ => .internalError "type/arity mismatch in Core IR primCall"
  | .slotMapNext =>
    match argVals with
    | [.slotMap uid slots _ _, .ctor _ _ prev] =>
      match retTy with
      | .adt maybeName =>
        -- `prev` marks a position by its index alone, so an entity removed mid-loop does not end the loop.
        let start? : Option Nat :=
          match prev with
          | [.slotId idUid idx _] => if idUid != uid then none else some (idx.toNat + 1)
          | _ => some 0
        match start?.bind (fun start => nextLiveSlot (slots.drop start) start) with
        | some (idx, gen) => .ok ids (.ctor maybeName 1 [.slotId uid (Int.ofNat idx) gen])
        | none => .ok ids (.ctor maybeName 0 [])
      | _ => .internalError "unexpected return type for SlotMap.next"
    | _ => .internalError "type/arity mismatch in Core IR primCall"
  | .slotMapSet =>
    match argVals with
    | [.slotMap uid slots freeList liveLen, .slotId idUid idx gen, newVal] =>
      if idUid != uid || idx < 0 || idx >= Int.ofNat slots.length then
        .ok ids (.tuple [.slotMap uid slots freeList liveLen, .bool false])
      else
        match slots[idx.toNat]? with
        | some (slotGen, some _) =>
          if slotGen == gen then
            let slots' := slots.set idx.toNat (slotGen, some newVal)
            .ok ids (.tuple [.slotMap uid slots' freeList liveLen, .bool true])
          else
            .ok ids (.tuple [.slotMap uid slots freeList liveLen, .bool false])
        | _ =>
          .ok ids (.tuple [.slotMap uid slots freeList liveLen, .bool false])
    | _ => .internalError "type/arity mismatch in Core IR primCall"
  | .slotMapUpdate =>
    match argVals with
    | [.slotMap uid slots freeList liveLen, .slotId idUid idx gen, fnVal] =>
      if idUid != uid || idx < 0 || idx >= Int.ofNat slots.length then
        .ok ids (.tuple [.slotMap uid slots freeList liveLen, .bool false])
      else
        match slots[idx.toNat]? with
        | some (slotGen, some oldVal) =>
          if slotGen == gen then
            match evalCloStep prog step ids fnVal [oldVal] with
            | .ok next newVal =>
              let slots' := slots.set idx.toNat (slotGen, some newVal)
              .ok next (.tuple [.slotMap uid slots' freeList liveLen, .bool true])
            | other => other
          else
            .ok ids (.tuple [.slotMap uid slots freeList liveLen, .bool false])
        | _ =>
          .ok ids (.tuple [.slotMap uid slots freeList liveLen, .bool false])
    | _ => .internalError "type/arity mismatch in Core IR primCall"
  | .slotMapRemove =>
    match argVals with
    | [.slotMap uid slots freeList liveLen, .slotId idUid idx gen] =>
      match retTy with
      | .tuple [_, .adt maybeName] =>
        if idUid != uid || idx < 0 || idx >= Int.ofNat slots.length then
          .ok ids (.tuple [.slotMap uid slots freeList liveLen, .ctor maybeName 0 []])
        else
          match slots[idx.toNat]? with
          | some (slotGen, some v) =>
            if slotGen == gen then
              -- Stage 5: deterministic slot retirement on 32-bit generation exhaustion + FIFO freelist!
              if slotGen >= Int.ofNat u32Max then
                let slots' := slots.set idx.toNat (slotGen, none)
                .ok ids (.tuple [.slotMap uid slots' freeList (liveLen - 1), .ctor maybeName 1 [v]])
              else
                let nextGen := slotGen + 1
                let slots' := slots.set idx.toNat (nextGen, none)
                let free' := freeList ++ [idx.toNat]
                .ok ids (.tuple [.slotMap uid slots' free' (liveLen - 1), .ctor maybeName 1 [v]])
            else
              .ok ids (.tuple [.slotMap uid slots freeList liveLen, .ctor maybeName 0 []])
          | _ =>
            .ok ids (.tuple [.slotMap uid slots freeList liveLen, .ctor maybeName 0 []])
      | _ => .internalError "unexpected return type for SlotMap.remove"
    | _ => .internalError "type/arity mismatch in Core IR primCall"
  | .slotMapDrain =>
    match argVals with
    | [.slotMap _ slots _ _, initVal, fnVal] =>
      evalSlotMapDrainLoop prog step ids fnVal slots initVal
    | _ => .internalError "type/arity mismatch in Core IR primCall"
  | .compactSlotMapGet =>
    match argVals with
    | [.compactSlotMap uid slots _ _, .compactSlotId idUid idx gen] =>
      match retTy with
      | .adt maybeName =>
        if idUid != uid || idx < 0 || idx >= Int.ofNat slots.length then
          .ok ids (.ctor maybeName 0 [])
        else
          match slots[idx.toNat]? with
          | some (slotGen, some v) =>
            if slotGen == gen then .ok ids (.ctor maybeName 1 [v])
            else .ok ids (.ctor maybeName 0 [])
          | _ => .ok ids (.ctor maybeName 0 [])
      | _ => .internalError "unexpected return type for CompactSlotMap.get"
    | _ => .internalError "type/arity mismatch in Core IR primCall"
  | .compactSlotMapNext =>
    match argVals with
    | [.compactSlotMap uid slots _ _, .ctor _ _ prev] =>
      match retTy with
      | .adt maybeName =>
        -- `prev` marks a position by its index alone, so an entity removed mid-loop does not end the loop.
        let start? : Option Nat :=
          match prev with
          | [.compactSlotId idUid idx _] => if idUid != uid then none else some (idx.toNat + 1)
          | _ => some 0
        match start?.bind (fun start => nextLiveSlot (slots.drop start) start) with
        | some (idx, gen) => .ok ids (.ctor maybeName 1 [.compactSlotId uid (Int.ofNat idx) gen])
        | none => .ok ids (.ctor maybeName 0 [])
      | _ => .internalError "unexpected return type for CompactSlotMap.next"
    | _ => .internalError "type/arity mismatch in Core IR primCall"
  | .compactSlotMapSet =>
    match argVals with
    | [.compactSlotMap uid slots freeList liveLen, .compactSlotId idUid idx gen, newVal] =>
      if idUid != uid || idx < 0 || idx >= Int.ofNat slots.length then
        .ok ids (.tuple [.compactSlotMap uid slots freeList liveLen, .bool false])
      else
        match slots[idx.toNat]? with
        | some (slotGen, some _) =>
          if slotGen == gen then
            let slots' := slots.set idx.toNat (slotGen, some newVal)
            .ok ids (.tuple [.compactSlotMap uid slots' freeList liveLen, .bool true])
          else
            .ok ids (.tuple [.compactSlotMap uid slots freeList liveLen, .bool false])
        | _ =>
          .ok ids (.tuple [.compactSlotMap uid slots freeList liveLen, .bool false])
    | _ => .internalError "type/arity mismatch in Core IR primCall"
  | .compactSlotMapUpdate =>
    match argVals with
    | [.compactSlotMap uid slots freeList liveLen, .compactSlotId idUid idx gen, fnVal] =>
      if idUid != uid || idx < 0 || idx >= Int.ofNat slots.length then
        .ok ids (.tuple [.compactSlotMap uid slots freeList liveLen, .bool false])
      else
        match slots[idx.toNat]? with
        | some (slotGen, some oldVal) =>
          if slotGen == gen then
            match evalCloStep prog step ids fnVal [oldVal] with
            | .ok next newVal =>
              let slots' := slots.set idx.toNat (slotGen, some newVal)
              .ok next (.tuple [.compactSlotMap uid slots' freeList liveLen, .bool true])
            | other => other
          else
            .ok ids (.tuple [.compactSlotMap uid slots freeList liveLen, .bool false])
        | _ =>
          .ok ids (.tuple [.compactSlotMap uid slots freeList liveLen, .bool false])
    | _ => .internalError "type/arity mismatch in Core IR primCall"
  | .compactSlotMapRemove =>
    match argVals with
    | [.compactSlotMap uid slots freeList liveLen, .compactSlotId idUid idx gen] =>
      match retTy with
      | .tuple [_, .adt maybeName] =>
        if idUid != uid || idx < 0 || idx >= Int.ofNat slots.length then
          .ok ids (.tuple [.compactSlotMap uid slots freeList liveLen, .ctor maybeName 0 []])
        else
          match slots[idx.toNat]? with
          | some (slotGen, some v) =>
            if slotGen == gen then
              -- Stage 5: deterministic slot retirement on 24-bit generation exhaustion (0xFFFFFF) + FIFO freelist!
              if slotGen >= 16777215 then
                let slots' := slots.set idx.toNat (slotGen, none)
                .ok ids (.tuple [.compactSlotMap uid slots' freeList (liveLen - 1), .ctor maybeName 1 [v]])
              else
                let nextGen := slotGen + 1
                let slots' := slots.set idx.toNat (nextGen, none)
                let free' := freeList ++ [idx.toNat]
                .ok ids (.tuple [.compactSlotMap uid slots' free' (liveLen - 1), .ctor maybeName 1 [v]])
            else
              .ok ids (.tuple [.compactSlotMap uid slots freeList liveLen, .ctor maybeName 0 []])
          | _ =>
            .ok ids (.tuple [.compactSlotMap uid slots freeList liveLen, .ctor maybeName 0 []])
      | _ => .internalError "unexpected return type for CompactSlotMap.remove"
    | _ => .internalError "type/arity mismatch in Core IR primCall"
  | .compactSlotMapDrain =>
    match argVals with
    | [.compactSlotMap _ slots _ _, initVal, fnVal] =>
      evalSlotMapDrainLoop prog step ids fnVal slots initVal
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
            .ok ids (.secondaryMap uid slots' liveLen')
        | none => .trap .invalidHandle
    | _ => .internalError "type/arity mismatch in Core IR primCall"
  | .secMapGet =>
    match argVals with
    | [.secondaryMap uid slots _, .slotId idUid idx gen] =>
      match retTy with
      | .adt maybeName =>
        if idUid != uid || idx < 0 || idx >= Int.ofNat slots.length then
          .ok ids (.ctor maybeName 0 [])
        else
          match slots[idx.toNat]? with
          | some (slotGen, some v) =>
            if slotGen == gen then .ok ids (.ctor maybeName 1 [v])
            else .ok ids (.ctor maybeName 0 [])
          | _ => .ok ids (.ctor maybeName 0 [])
      | _ => .internalError "unexpected return type for SecondaryMap.get"
    | _ => .internalError "type/arity mismatch in Core IR primCall"
  | .secMapRemove =>
    match argVals with
    | [.secondaryMap uid slots liveLen, .slotId idUid idx gen] =>
      match retTy with
      | .tuple [_, .adt maybeName] =>
        if idUid != uid || idx < 0 || idx >= Int.ofNat slots.length then
          .ok ids (.tuple [.secondaryMap uid slots liveLen, .ctor maybeName 0 []])
        else
          match slots[idx.toNat]? with
          | some (slotGen, some v) =>
            if slotGen == gen then
              let slots' := slots.set idx.toNat (slotGen, none)
              .ok ids (.tuple [.secondaryMap uid slots' (liveLen - 1), .ctor maybeName 1 [v]])
            else
              .ok ids (.tuple [.secondaryMap uid slots liveLen, .ctor maybeName 0 []])
          | _ =>
            .ok ids (.tuple [.secondaryMap uid slots liveLen, .ctor maybeName 0 []])
      | _ => .internalError "unexpected return type for SecondaryMap.remove"
    | _ => .internalError "type/arity mismatch in Core IR primCall"
  | .compactSecMapSet =>
    match argVals with
    | [.secondaryMap uid slots liveLen, .compactSlotId idUid idx gen, newVal] =>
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
            .ok ids (.secondaryMap uid slots' liveLen')
        | none => .trap .invalidHandle
    | _ => .internalError "type/arity mismatch in Core IR primCall"
  | .compactSecMapGet =>
    match argVals with
    | [.secondaryMap uid slots _, .compactSlotId idUid idx gen] =>
      match retTy with
      | .adt maybeName =>
        if idUid != uid || idx < 0 || idx >= Int.ofNat slots.length then
          .ok ids (.ctor maybeName 0 [])
        else
          match slots[idx.toNat]? with
          | some (slotGen, some v) =>
            if slotGen == gen then .ok ids (.ctor maybeName 1 [v])
            else .ok ids (.ctor maybeName 0 [])
          | _ => .ok ids (.ctor maybeName 0 [])
      | _ => .internalError "unexpected return type for CompactSecondaryMap.get"
    | _ => .internalError "type/arity mismatch in Core IR primCall"
  | .compactSecMapRemove =>
    match argVals with
    | [.secondaryMap uid slots liveLen, .compactSlotId idUid idx gen] =>
      match retTy with
      | .tuple [_, .adt maybeName] =>
        if idUid != uid || idx < 0 || idx >= Int.ofNat slots.length then
          .ok ids (.tuple [.secondaryMap uid slots liveLen, .ctor maybeName 0 []])
        else
          match slots[idx.toNat]? with
          | some (slotGen, some v) =>
            if slotGen == gen then
              let slots' := slots.set idx.toNat (slotGen, none)
              .ok ids (.tuple [.secondaryMap uid slots' (liveLen - 1), .ctor maybeName 1 [v]])
            else
              .ok ids (.tuple [.secondaryMap uid slots liveLen, .ctor maybeName 0 []])
          | _ =>
            .ok ids (.tuple [.secondaryMap uid slots liveLen, .ctor maybeName 0 []])
      | _ => .internalError "unexpected return type for CompactSecondaryMap.remove"
    | _ => .internalError "type/arity mismatch in Core IR primCall"
  | .gcArenaTryGet =>
    match argVals with
    | [.gcArena uid es, .gcId idUid idx] =>
      match retTy with
      | .adt maybeName =>
        if idUid != uid || idx < 0 || idx >= Int.ofNat es.length then
          .ok ids (.ctor maybeName 0 [])
        else
          match es[idx.toNat]? with
          | some v => .ok ids (.ctor maybeName 1 [v])
          | none => .ok ids (.ctor maybeName 0 [])
      | _ => .internalError "unexpected return type for GcArena.tryGet"
    | _ => .internalError "type/arity mismatch in Core IR primCall"
  | .gcArenaSet =>
    match argVals with
    | [.gcArena uid es, .gcId idUid idx, newVal] =>
      if idUid != uid || idx < 0 || idx >= Int.ofNat es.length then
        .trap .invalidHandle
      else
        .ok ids (.gcArena uid (es.set idx.toNat newVal))
    | _ => .internalError "type/arity mismatch in Core IR primCall"
  | .gcArenaCompact =>
    match argVals with
    | [.gcArena oldUid elems, .array rootVals, chFn, rmFn] =>
      match ids.advance .gcArenaNew with
      | none => .trap .intOverflow
      | some reserved =>
        match rootVals.foldlM (fun (f, o, q) r => evalGcAddNode oldUid elems.length f o q r) ([], [], []) with
        | .error res => res
        | .ok (fwd0, ord0, q0) =>
          match evalGcBfs prog step reserved oldUid elems chFn (elems.length + rootVals.length + 16) fwd0 ord0 q0 with
          | .error res => res
          | .ok (afterBfs, fwdFin, ordFin) =>
            let newUid := Int.ofNat ids.arena
            let remapIdClo := Val.gcRemapFn oldUid newUid fwdFin
            match evalGcBuildNew prog step afterBfs elems rmFn remapIdClo ordFin [] with
            | .error res => res
            | .ok (next, newElems) =>
              match evalGcMapRoots newUid fwdFin rootVals with
              | .error res => res
              | .ok newRoots => .ok next (.tuple [.gcArena newUid newElems, .array newRoots])
    | _ => .internalError "type/arity mismatch in Core IR primCall"
  | .parJoin =>
    match argVals with
    | [fVal, gVal] =>
      match evalCloStep prog step ids fVal [.unit] with
      | .ok next v1 =>
        match evalCloStep prog step next gVal [.unit] with
        | .ok finish v2 => .ok finish (.tuple [v1, v2])
        | other => other
      | other => other
    | _ => .internalError "type/arity mismatch in Core IR primCall"
  | .parMap =>
    match argVals with
    | [.array elems, fVal] =>
      evalParMapLoop prog step ids fVal elems []
    | _ => .internalError "type/arity mismatch in Core IR primCall"
  | .taskScope | .taskScopeWith | .taskSpawn | .chanSelect2 | .chanSelect2Timeout
  | .consoleReadLineCancel | .processRunCancel | .processRunBytes | .processSpawn
  | .processWriteStdin | .processCloseStdin | .processReadStdout | .processReadStderr
  | .processKill | .processWaitCancel | .processClose | .dirCwd | .fileIsDir | .fileStat | .fileSeek | .fileTryLock | .envAll | .trapCatchPure =>
    .internalError "Layer 3 concurrency operations are not supported in the pure Core IR interpreter (compile and run natively)"
  | .arrayPop =>
    match argVals, retTy with
    | [.array es], .tuple [_, .adt maybeName] =>
      match es.reverse with
      | [] => .ok ids (.tuple [.array [], .ctor maybeName 0 []])
      | last :: revInit => .ok ids (.tuple [.array revInit.reverse, .ctor maybeName 1 [last]])
    | _, _ => .internalError "type/arity mismatch in Core IR arrayPop"
  | .arrayReplace =>
    match argVals with
    | [.array es, .int idx, newVal] =>
      if idx < 0 || idx >= Int.ofNat es.length then .trap .indexOutOfBounds
      else
        match es[idx.toNat]? with
        | some oldVal => .ok ids (.tuple [.array (es.set idx.toNat newVal), oldVal])
        | none => .trap .indexOutOfBounds
    | _ => .internalError "type/arity mismatch in Core IR arrayReplace"
  | .arraySlice =>
    match argVals with
    | [.array es, .int startIdx, .int endIdx] =>
      if startIdx < 0 || endIdx < startIdx || endIdx > Int.ofNat es.length then
        .trap .indexOutOfBounds
      else
        .ok ids (.slice ((es.drop startIdx.toNat).take (endIdx.toNat - startIdx.toNat)))
    | _ => .internalError "type/arity mismatch in Core IR arraySlice"
  | .arrayTrySlice =>
    match argVals, retTy with
    | [.array es, .int startIdx, .int endIdx], .adt maybeName =>
      if startIdx < 0 || endIdx < startIdx || endIdx > Int.ofNat es.length then
        .ok ids (.ctor maybeName 0 [])
      else
        .ok ids (.ctor maybeName 1 [.slice ((es.drop startIdx.toNat).take (endIdx.toNat - startIdx.toNat))])
    | _, _ => .internalError "type/arity mismatch in Core IR arrayTrySlice"
  | .sliceTryGet =>
    match argVals, retTy with
    | [.slice es, .int idx], .adt maybeName =>
      if idx < 0 || idx >= Int.ofNat es.length then
        .ok ids (.ctor maybeName 0 [])
      else
        match es[idx.toNat]? with
        | some v => .ok ids (.ctor maybeName 1 [v])
        | none => .ok ids (.ctor maybeName 0 [])
    | _, _ => .internalError "type/arity mismatch in Core IR sliceTryGet"
  | .sliceSub =>
    match argVals with
    | [.slice es, .int startIdx, .int endIdx] =>
      if startIdx < 0 || endIdx < startIdx || endIdx > Int.ofNat es.length then
        .trap .indexOutOfBounds
      else
        .ok ids (.slice ((es.drop startIdx.toNat).take (endIdx.toNat - startIdx.toNat)))
    | _ => .internalError "type/arity mismatch in Core IR sliceSub"
  | .sliceTrySub =>
    match argVals, retTy with
    | [.slice es, .int startIdx, .int endIdx], .adt maybeName =>
      if startIdx < 0 || endIdx < startIdx || endIdx > Int.ofNat es.length then
        .ok ids (.ctor maybeName 0 [])
      else
        .ok ids (.ctor maybeName 1 [.slice ((es.drop startIdx.toNat).take (endIdx.toNat - startIdx.toNat))])
    | _, _ => .internalError "type/arity mismatch in Core IR sliceTrySub"
  | .stringSlice =>
    match argVals with
    | [.string s, .int startIdx, .int endIdx] =>
      let bs := s.toUTF8
      let isBnd (off : Int) : Bool :=
        if off < 0 || off > Int.ofNat bs.size then false
        else if off == 0 || off == Int.ofNat bs.size then true
        else match bs.data[off.toNat]? with | some b => (b &&& 0xC0) != 0x80 | none => false
      if startIdx < 0 || endIdx < startIdx || endIdx > Int.ofNat bs.size || !isBnd startIdx || !isBnd endIdx then
        .trap .indexOutOfBounds
      else
        match String.fromUTF8? (bs.extract startIdx.toNat endIdx.toNat) with
        | some sub => .ok ids (.strSlice sub)
        | none => .trap .indexOutOfBounds
    | _ => .internalError "type/arity mismatch in Core IR stringSlice"
  | .stringTrySlice =>
    match argVals, retTy with
    | [.string s, .int startIdx, .int endIdx], .adt maybeName =>
      let bs := s.toUTF8
      let isBnd (off : Int) : Bool :=
        if off < 0 || off > Int.ofNat bs.size then false
        else if off == 0 || off == Int.ofNat bs.size then true
        else match bs.data[off.toNat]? with | some b => (b &&& 0xC0) != 0x80 | none => false
      if startIdx < 0 || endIdx < startIdx || endIdx > Int.ofNat bs.size || !isBnd startIdx || !isBnd endIdx then
        .ok ids (.ctor maybeName 0 [])
      else
        match String.fromUTF8? (bs.extract startIdx.toNat endIdx.toNat) with
        | some sub => .ok ids (.ctor maybeName 1 [.strSlice sub])
        | none => .ok ids (.ctor maybeName 0 [])
    | _, _ => .internalError "type/arity mismatch in Core IR stringTrySlice"
  | .strSliceSub =>
    match argVals with
    | [.strSlice s, .int startIdx, .int endIdx] =>
      let bs := s.toUTF8
      let isBnd (off : Int) : Bool :=
        if off < 0 || off > Int.ofNat bs.size then false
        else if off == 0 || off == Int.ofNat bs.size then true
        else match bs.data[off.toNat]? with | some b => (b &&& 0xC0) != 0x80 | none => false
      if startIdx < 0 || endIdx < startIdx || endIdx > Int.ofNat bs.size || !isBnd startIdx || !isBnd endIdx then
        .trap .indexOutOfBounds
      else
        match String.fromUTF8? (bs.extract startIdx.toNat endIdx.toNat) with
        | some sub => .ok ids (.strSlice sub)
        | none => .trap .indexOutOfBounds
    | _ => .internalError "type/arity mismatch in Core IR strSliceSub"
  | .strSliceTrySub =>
    match argVals, retTy with
    | [.strSlice s, .int startIdx, .int endIdx], .adt maybeName =>
      let bs := s.toUTF8
      let isBnd (off : Int) : Bool :=
        if off < 0 || off > Int.ofNat bs.size then false
        else if off == 0 || off == Int.ofNat bs.size then true
        else match bs.data[off.toNat]? with | some b => (b &&& 0xC0) != 0x80 | none => false
      if startIdx < 0 || endIdx < startIdx || endIdx > Int.ofNat bs.size || !isBnd startIdx || !isBnd endIdx then
        .ok ids (.ctor maybeName 0 [])
      else
        match String.fromUTF8? (bs.extract startIdx.toNat endIdx.toNat) with
        | some sub => .ok ids (.ctor maybeName 1 [.strSlice sub])
        | none => .ok ids (.ctor maybeName 0 [])
    | _, _ => .internalError "type/arity mismatch in Core IR strSliceTrySub"
  | .strSliceCharAt =>
    match argVals, retTy with
    | [.strSlice s, .int idx], .adt maybeName =>
      let bs := s.toUTF8
      if idx < 0 || idx >= Int.ofNat bs.size then .ok ids (.ctor maybeName 0 [])
      else
        -- A suffix starting inside a multi-byte character is not valid UTF-8, so it yields `Nothing`.
        match (String.fromUTF8? (bs.extract idx.toNat bs.size)).bind (fun rest => rest.toList.head?) with
        | some c => .ok ids (.ctor maybeName 1 [.char c])
        | none => .ok ids (.ctor maybeName 0 [])
    | _, _ => .internalError "type/arity mismatch in Core IR strSliceCharAt"

def evalExpr (budget : Nat) (prog : CoreProgram) (ids : ContainerIds) (env : ValEnv) (expr : CoreExpr) : StepResult :=
  match budget with
  | 0 => .outOfSteps
  | budget' + 1 =>
    match expr with
    | .atom a => (evalAtom env a).withIds ids
    | .stringLit s => .ok ids (.string s)
    | .unary op arg resTy =>
      match evalAtom env arg with
      | .ok v =>
        match ids.advance op with
        | none => .trap .intOverflow
        | some next => (evalUnary op v resTy ids).withIds next
      | other => other.withIds ids
    | .binary op lhs rhs _ =>
      match evalAtom env lhs with
      | .ok lv =>
        match evalAtom env rhs with
        | .ok rv => (evalBinary op lv rv).withIds ids
        | other => other.withIds ids
      | other => other.withIds ids
    | .callDirect fnName args _ =>
      match lookupFn fnName prog.functions with
      | none => .internalError s!"unknown function `{fnName}` in Core IR callDirect"
      | some fn =>
        if args.length != fn.params.length then
          .internalError s!"arity mismatch calling `{fnName}`"
        else
          match evalAtoms env args [] with
          | .error res => res.withIds ids
          | .ok argVals =>
            let callEnv := (fn.params.map Prod.fst).zip argVals
            evalExpr budget' prog ids callEnv fn.body
    | .callForeign cSym _ _ =>
      .internalError s!"Layer 4 foreign C call `{cSym}` is not supported in the pure Core IR interpreter (compile and run natively)"
    | .primCall op args retTy =>
      match evalAtoms env args [] with
      | .error res => res.withIds ids
      | .ok argVals => evalPrimCall prog (evalExpr budget' prog) ids op argVals retTy
    | .makeClosure cloFnName captures _ =>
      match evalAtoms env captures [] with
      | .error res => res.withIds ids
      | .ok capVals => .ok ids (.closure cloFnName capVals)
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
            | .error res => res.withIds ids
            | .ok argVals =>
              let capEnv := (clo.captures.map Prod.fst).zip capVals
              let paramEnv := (clo.params.map Prod.fst).zip argVals
              evalExpr budget' prog ids (paramEnv ++ capEnv) clo.body
      | .ok (.gcRemapFn oldUid newUid fwd) =>
        match evalAtoms env args [] with
        | .error res => res.withIds ids
        | .ok [.gcId idUid idx] =>
          if idUid != oldUid || idx < 0 then .trap .invalidHandle
          else
            match fwd.find? (fun (o, _) => o == idx.toNat) with
            | some (_, nIdx) => .ok ids (.gcId newUid (Int.ofNat nIdx))
            | none => .trap .invalidHandle
        | .ok _ => .internalError "type error in GcArena remap closure"
      | .ok _ => .internalError "non-closure value in Core IR callClosure"
      | other => other.withIds ids
    | .makeTuple elems _ =>
      match evalAtoms env elems [] with
      | .error res => res.withIds ids
      | .ok vals => .ok ids (.tuple vals)
    | .tupleProj target idx _ =>
      match evalAtom env target with
      | .ok (.tuple vals) =>
        match vals[idx]? with
        | some v => .ok ids v
        | none => .internalError s!"tuple projection index {idx} out of bounds"
      | .ok _ => .internalError "non-tuple in tupleProj"
      | other => other.withIds ids
    | .makeRecord monoName fields _ =>
      match evalAtoms env fields [] with
      | .error res => res.withIds ids
      | .ok vals => .ok ids (.record monoName vals)
    | .recordProj target _ idx _ =>
      match evalAtom env target with
      | .ok (.record _ vals) =>
        match vals[idx]? with
        | some v => .ok ids v
        | none => .internalError s!"record projection index {idx} out of bounds"
      | .ok _ => .internalError "non-record in recordProj"
      | other => other.withIds ids
    | .recordSetInPlace target monoName idx val _ =>
      match evalAtom env target with
      | .ok (.record _ vals) =>
        match evalAtom env val with
        | .ok nv =>
          if idx >= vals.length then .internalError s!"recordSetInPlace index {idx} out of bounds"
          else .ok ids (.record monoName (vals.set idx nv))
        | other => other.withIds ids
      | .ok _ => .internalError "non-record in recordSetInPlace"
      | other => other.withIds ids
    | .makeCtor monoName tag fields _ =>
      match evalAtoms env fields [] with
      | .error res => res.withIds ids
      | .ok vals =>
        match prog.adts.find? (fun a => a.monoName == monoName) with
        | some madt =>
          match madt.repr with
          | .unboxedWrapper _ =>
            match vals with
            | [v] => .ok ids v
            | _ => .internalError s!"arity mismatch constructing unboxed wrapper `{monoName}`"
          | _ => .ok ids (.ctor monoName tag vals)
        | none => .ok ids (.ctor monoName tag vals)
    | .ctorTag target monoName =>
      match prog.adts.find? (fun a => a.monoName == monoName) with
      | some { repr := .unboxedWrapper _, .. } =>
        match evalAtom env target with
        | .ok _ => .ok ids (.int 0)
        | other => other.withIds ids
      | _ =>
        match evalAtom env target with
        | .ok (.ctor _ tag _) => (liftIntResult (checkedI64 (Int.ofNat tag))).withIds ids
        | .ok _ => .internalError "non-ctor in ctorTag"
        | other => other.withIds ids
    | .ctorProj target monoName _ idx _ =>
      match prog.adts.find? (fun a => a.monoName == monoName) with
      | some { repr := .unboxedWrapper _, .. } => (evalAtom env target).withIds ids
      | _ =>
        match evalAtom env target with
        | .ok (.ctor _ _ vals) =>
          match vals[idx]? with
          | some v => .ok ids v
          | none => .internalError s!"ctor projection index {idx} out of bounds"
        | .ok _ => .internalError "non-ctor in ctorProj"
        | other => other.withIds ids
    | .makeArray elems _ =>
      match evalAtoms env elems [] with
      | .error res => res.withIds ids
      | .ok vals => .ok ids (.array vals)
    | .arraySet arr idx val _ =>
      match evalAtom env arr with
      | .ok (.array es) =>
        match evalAtom env idx with
        | .ok (.int i) =>
          if i < 0 || i >= Int.ofNat es.length then .trap .indexOutOfBounds
          else
            match evalAtom env val with
            | .ok nv => .ok ids (.array (es.set i.toNat nv))
            | other => other.withIds ids
        | .ok _ => .internalError "non-Int index in arraySet"
        | other => other.withIds ids
      | .ok _ => .internalError "non-Array in arraySet"
      | other => other.withIds ids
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
              .ok ids (.array es2)
            | _, _ => .trap .indexOutOfBounds
        | .ok _, .ok _ => .internalError "non-Int index in arraySwap"
        | .ok _, other => other.withIds ids
        | other, _ => other.withIds ids
      | .ok _ => .internalError "non-Array in arraySwap"
      | other => other.withIds ids
    | .borrowVal target _ => (evalAtom env target).withIds ids
    | .takeOwned target _ => (evalAtom env target).withIds ids
    | .cloneVal target _ => (evalAtom env target).withIds ids
    | .dropVal _ _ => .ok ids .unit
    | .freeShallow _ => .ok ids .unit
    | .letVal name _ rhs body =>
      match evalExpr budget' prog ids env rhs with
      | .ok next v => evalExpr budget' prog next ((name, v) :: env) body
      | other => other
    | .caseBool scrut onTrue onFalse _ =>
      match evalAtom env scrut with
      | .ok (.bool true) => evalExpr budget' prog ids env onTrue
      | .ok (.bool false) => evalExpr budget' prog ids env onFalse
      | .ok _ => .internalError "non-Bool scrutinee in Core IR caseBool"
      | .trap r => .trap r
      | .outOfSteps => .outOfSteps
      | .internalError m => .internalError m
    | .caseInt scrut branches defaultBranch _ =>
      match evalAtom env scrut with
      | .ok (.int n) =>
        match findIntBranch n branches with
        | some branchExpr => evalExpr budget' prog ids env branchExpr
        | none => evalExpr budget' prog ids env defaultBranch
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
      (evalExpr budget prog {} [] mainFn.body).result

end Xylem.Core
