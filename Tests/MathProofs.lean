import Tests.ProofBenchmark

namespace Xylem.Tests.MathProofs
open Xylem.Core Xylem.Tests.ProofBenchmark

-- Opposite finite extremes, the least subnormal, signed zero, ties and
-- reversed bounds. A numeric tolerance would miss several of these.
def boundaries : String := r#"core module Main exposing (main)
import Std.Math

-- The last difference that rounds down to maxFinite must use the old
-- formula. At exactly half an ULP it rounds *up* and we need the fallback.
edge32 : Float32 -> Bool
edge32 m =
  case (Float32.fromBits 0x72FFFFFFu32, Float32.fromBits 0x73000000u32)
    | (Just below, Just tie) ->
      Float32.toBits 8.507059173023462e37f32 == 0x7E800000u32
        && Math.lerpF32 m (-below) 1.0f32 == 0.0f32
        && Math.lerpF32 m (-tie) 1.0f32 == -tie
        && Math.lerpF32 (-m) m 0.5f32 == 0.0f32
        && Float32.toBits (Math.lerpF32 m (-m) 0.25f32) == 0x7EFFFFFEu32
        && Math.lerpF32 (-m) m 0.0f32 == -m
    | _ -> False

edge64 : Float -> Bool
edge64 m =
  case (Float.fromBits 0x7C8FFFFFFFFFFFFFu64, Float.fromBits 0x7C90000000000000u64)
    | (Just below, Just tie) ->
      Float.toBits 4.49423283715579e307 == 0x7FD0000000000000u64
        && Math.lerpF64 m (-below) 1.0 == 0.0
        && Math.lerpF64 m (-tie) 1.0 == -tie
        && Math.lerpF64 m (-m) 0.5 == 0.0
        && Float.toBits (Math.lerpF64 m (-m) 0.25) == 0x7FDFFFFFFFFFFFFEu64
        && Math.lerpF64 m (-m) 0.0 == m
    | _ -> False

-- For successful old inputs, including a tiny lane which would be
-- lost if scaling the original vector twice, check the actual bits.
same3 : Vec3 -> Bool
same3 v =
  let expected = Vec3.scale v (1.0f32 / Vec3.length v)
      result = Math.vec3Normalize v
  in Float32.toBits expected.x == Float32.toBits result.x
    && Float32.toBits expected.y == Float32.toBits result.y
    && Float32.toBits expected.z == Float32.toBits result.z

vectors : Float32 -> Float32 -> Bool
vectors m tiny =
  let pair = Math.vec2Normalize (Vec2.new m (-m))
      triple = Math.vec3Normalize (Vec3.new (-m) m m)
  in Float32.toBits 8.470329472543003e-22f32 == 0x1C800000u32
    && Float32.toBits (Math.vec2Normalize (Vec2.new 3.0e38f32 0.0f32)).x == 0x3F7FFFFFu32
    && Float32.toBits (Math.vec3Normalize (Vec3.new 3.0e38f32 0.0f32 0.0f32)).x == 0x3F7FFFFFu32
    && Math.vec2Normalize (Vec2.new tiny (-tiny)) == Vec2.new 0.0f32 0.0f32
    && Math.vec3Normalize (Vec3.new 0.0f32 0.000001f32 0.0f32) == Vec3.new 0.0f32 0.0f32 0.0f32
    && Float32.abs (Vec2.length pair - 1.0f32) < 0.000001f32 && pair.y < 0.0f32
    && Float32.abs (Vec3.length triple - 1.0f32) < 0.000001f32 && triple.x < 0.0f32
    && same3 (Vec3.new 3.0f32 4.0f32 (-0.0f32))
    && same3 (Vec3.new 1.0e18f32 3.0e17f32 7.0e17f32)
    && same3 (Vec3.new 1.0e19f32 (-9.0e18f32) 1.0e-22f32)
    && same3 (Vec3.new 1.8e19f32 (-0.0f32) tiny)

quats : Float32 -> Float32 -> Bool
quats m tiny =
  let q = Math.Quat { x = 3.0e38f32, y = 0.0f32, z = 0.0f32, w = 2.0f32 }
      r = Math.quatNormalize &q
      a = Math.quatFromAxisAngle (Vec3.new 3.0e38f32 0.0f32 0.0f32) 0.0f32
      b = Math.quatNormalize &(Math.Quat { x = m, y = m, z = -m, w = m })
      small = Math.Quat { x = tiny, y = 0.0f32, z = 0.0f32, w = -tiny }
      old = Vec4.new 1.0e19f32 (-9.0e18f32) 1.0e-22f32 7.0e18f32
      oldR = Vec4.scale old (1.0f32 / Vec4.length old)
      u = Math.quatNormalize &(Math.Quat { x = old.x, y = old.y, z = old.z, w = old.w })
  in a == Math.quatIdentity () && Math.quatNormalize &small == Math.quatIdentity ()
    && Float32.toBits r.x == 0x3F7FFFFFu32 && r.w > 0.0f32
    && Float32.abs (b.w - 0.5f32) < 0.000001f32 && b.z == -b.w
    && (Math.mat4FromQuat &q).c0.x == 1.0f32 && (Math.mat4FromQuat &q).c1.y < 0.0f32
    && Float32.toBits oldR.x == Float32.toBits u.x && Float32.toBits oldR.y == Float32.toBits u.y
    && Float32.toBits oldR.z == Float32.toBits u.z && Float32.toBits oldR.w == Float32.toBits u.w

main : Bool
main =
  case (Float.fromBits 0x7FEFFFFFFFFFFFFFu64, Float32.fromBits 0x7F7FFFFFu32, Float.fromBits 1u64, Float32.fromBits 1u32)
    | (Just x, Just y, Just d, Just s) ->
      edge64 x && edge32 y && vectors y s && quats y s
        && Math.minF64 x (-x) == -x && Math.maxF64 (-x) x == x
        && Math.minF32 y (-y) == -y && Math.maxF32 (-y) y == y
        && Math.minF64 d x == d && Math.maxF32 s 0.0f32 == s
        && Float.toBits (Math.maxF64 (-0.0) 0.0) == 0u64
        && Float32.toBits (Math.minF32 0.0f32 (-0.0f32)) == 0u32
        && Math.clampF32 y (-s) s == s && Math.clampF64 (-x) (-d) d == -d
        && Math.clampF32 s s s == s && Math.clampF64 d d d == d
        && Math.clampF64 0.0 x (-x) == x && Math.clampF32 y y (-y) == -y
        && Float.abs (Float.sin x * x) <= x && Float.abs (Float.cos (-x) * x) <= x
        && Float32.abs (Float32.sin (-y) * y) <= y && Float32.abs (Float32.cos y * y) <= y
        && (Math.mat4RotateX y).c0 == Vec4.new 1.0f32 0.0f32 0.0f32 0.0f32
        && (Math.mat4RotateY (-y)).c1 == Vec4.new 0.0f32 1.0f32 0.0f32 0.0f32
        && (Math.mat4RotateZ s).c2 == Vec4.new 0.0f32 0.0f32 1.0f32 0.0f32
        && Math.lerpF32 1.0f32 2.0f32 2.0f32 == 3.0f32
        && not (Math.rectContains &(Math.Rect { x = y, y = y, w = y, h = y }) 0.0f32 0.0f32)
        && not (Math.rectIntersects &(Math.Rect { x = y, y = y, w = y, h = y })
                                     &(Math.Rect { x = 0.0f32, y = y, w = 1.0f32, h = y }))
        && Math.degToRad y > 0.0f32 && Math.degToRad (-y) < 0.0f32
        && Math.colorPackRgba8 &(Math.colorRgba (-y) y s 0.5f32) == 0x8000FF00u32
        && Math.colorPackRgba8 &(Math.colorRgba 0.25f32 0.5f32 0.75f32 1.0f32) == 0xFFBF8040u32
    | _ -> False
"#

-- Keep real runtime witnesses for partial operations, including ones now
-- covered by conditional strict contracts.
def overflows : List (String × String) :=
  let source := fun (ty expr : String) =>
    s!"core module Main exposing (main)\nimport Std.Math\n\nmain : {ty}\nmain = {expr}\n"
  let f := source "Float32"
  let v := "(Vec3.new 3.0e38f32 0.0f32 0.0f32)"
  let opposite := "(Vec3.new (-3.0e38f32) 0.0f32 0.0f32)"
  let r := "(Math.Rect { x = 3.0e38f32, y = 0.0f32, w = 3.0e38f32, h = 1.0f32 })"
  let q := "(Math.Quat { x = 3.0e38f32, y = 0.0f32, z = 0.0f32, w = 2.0f32 })"
  let m := s!"(Math.mat4Scale {v})"
  [("radToDeg", f "Math.radToDeg 1.0e38f32"),
   ("lerpF64", source "Float" "Math.lerpF64 (-1.0e308) 1.0e308 2.0"),
   ("lerpF32", f "Math.lerpF32 (-3.0e38f32) 3.0e38f32 2.0f32"),
   ("smoothstepF64", source "Float" "Math.smoothstepF64 (-1.0e308) 1.0e308 0.0"),
   ("smoothstepF32", f "Math.smoothstepF32 (-3.0e38f32) 3.0e38f32 0.0f32"),
   ("colorLerp", f ("(Math.colorLerp &(Math.colorRgba 0.0f32 0.0f32 0.0f32 1.0f32) " ++
     "&(Math.colorRgba 2.0f32 0.0f32 0.0f32 1.0f32) 3.0e38f32).r")),
   ("rectContains", source "Bool" s!"Math.rectContains &{r} 3.0e38f32 0.0f32"),
   ("rectIntersects", source "Bool" s!"Math.rectIntersects &{r} &{r}"),
   ("rectInset", f s!"(Math.rectInset &{r} 3.0e38f32).x"),
   ("quatMul", f s!"(Math.quatMul &{q} &{q}).x"),
   ("quatRotateVec3", f s!"(Math.quatRotateVec3 &{q} (Vec3.new 0.0f32 2.0f32 0.0f32)).x"),
   ("mat4Ortho", f "(Math.mat4Ortho (-3.0e38f32) 3.0e38f32 0.0f32 1.0f32 0.0f32 1.0f32).c0.x"),
   ("mat4Perspective", f "(Math.mat4Perspective 1.0f32 1.0f32 1.0e30f32 2.0e30f32).c3.z"),
   ("mat4LookAt", f s!"(Math.mat4LookAt {opposite} {v} (Vec3.new 0.0f32 1.0f32 0.0f32)).c0.x"),
   ("mat4MulVec4", f s!"(Math.mat4MulVec4 &{m} (Vec4.new 2.0f32 0.0f32 0.0f32 1.0f32)).x"),
   ("mat4Mul", f s!"(Math.mat4Mul &{m} &{m}).c0.x"),
   ("mat4TransformPoint", f s!"(Math.mat4TransformPoint &{m} {v}).x")]

private def client := r#"core module Client exposing (limit, limit32, radians, rotations)
import Std.Math

limit : Float -> Float -> Float -> Float
limit x a b = Math.clampF64 x (Math.minF64 a b) (Math.maxF64 a b)

limit32 : Float32 -> Float32 -> Float32 -> Float32
limit32 x a b = Math.clampF32 x (Math.minF32 a b) (Math.maxF32 a b)

radians : Float32 -> Float32
radians x = Math.degToRad x

rotations : Float32 -> (Math.Mat4, Math.Mat4, Math.Mat4)
rotations a = (Math.mat4RotateX a, Math.mat4RotateY a, Math.mat4RotateZ a)
"#

private def mutations : List (String × String × String × String) :=
  [("minF64_select", "Float.min a b", "Float.max a b", "Math.minF64 1.0 2.0 == 1.0"),
   ("maxF64_select", "Float.max a b", "Float.min a b", "Math.maxF64 1.0 2.0 == 2.0"),
   ("minF32_select", "Float32.min a b", "Float32.max a b", "Math.minF32 1.0f32 2.0f32 == 1.0f32"),
   ("maxF32_select", "Float32.max a b", "Float32.min a b", "Math.maxF32 1.0f32 2.0f32 == 2.0f32"),
   ("clampF64_select", "x < lo -> lo\n    | x > hi -> hi", "x < lo -> hi\n    | x > hi -> hi",
    "Math.clampF64 0.0 1.0 2.0 == 1.0"),
   ("clampF32_select", "x > hi -> hi\n        | otherwise", "x > hi -> lo\n        | otherwise",
    "Math.clampF32 3.0f32 1.0f32 2.0f32 == 2.0f32"),
   ("degToRad_scale", "deg * 0.017453292f32", "deg * 0.01f32", "Math.degToRad 1.0f32 == 0.017453292f32")]

private def color := r#"core module Client exposing (pixel)
import Std.Math

pixel : Float32 -> Float32 -> Float32 -> Float32 -> UInt32
pixel r g b a = Math.colorPackRgba8 &(Math.colorRgba r g b a)
"#

private def colorMutations : List (String × String × String × String) :=
  let expected := "Math.colorPackRgba8 &(Math.colorRgba 0.25f32 0.5f32 0.75f32 1.0f32) == 0xFFBF8040u32"
  [("colorRgba_components", "Color { r = r, g = g, b = b, a = a }", "Color { r = b, g = g, b = r, a = a }", expected),
   ("channel_exact", "c * 255.0f32", "c * 254.0f32", expected),
   ("channel_exact", "Float32.round (c *", "(c *", expected),
   ("colorPackRgba8_order", "f32ChannelToU32 c.g) 8", "f32ChannelToU32 c.g) 16", expected),
   ("colorPackRgba8_order", "f32ChannelToU32 c.a) 24", "f32ChannelToU32 c.b) 24", expected)]

private def rotationMutations : List (String × String × String × String) :=
  [("rotateX_columns", "Vec4.new 0.0f32 (-s) c 0.0f32", "Vec4.new 0.0f32 s c 0.0f32",
    "(Math.mat4RotateX 1.0f32).c2.y < 0.0f32"),
   ("rotateY_columns", "Vec4.new c 0.0f32 (-s) 0.0f32", "Vec4.new c 0.0f32 s 0.0f32",
    "(Math.mat4RotateY 1.0f32).c0.z < 0.0f32"),
   ("rotateZ_columns", "Vec4.new c s 0.0f32 0.0f32", "Vec4.new s c 0.0f32 0.0f32",
    "(Math.mat4RotateZ 0.0f32).c0.x == 1.0f32"),
   ("rotateZ_columns", "Vec4.new (-s) c 0.0f32 0.0f32", "Vec4.new (-s) c 0.0f32 1.0f32",
    "(Math.mat4RotateZ 1.0f32).c1.w == 0.0f32")]

private def testOrder (o : FloatOrder) (ty : HolTy) : IO Unit := do
  let x := HolTerm.var "x" ty
  let y := HolTerm.var "y" ty
  let z := HolTerm.var "z" ty
  let f := [x,y,z].map o.finite
  let ok := fun hs g => (Thm.arithDecide hs g).toOption.isSome
  let weak := [o.le x y, o.le y z]
  let chain := [o.le x y, o.lt y z]
  unless ok (chain ++ f) (o.lt x z) && !ok (weak ++ f) (o.lt x z) &&
      !ok (chain ++ f.tail) (o.lt x z) && !ok (chain ++ f) (o.le z x) &&
      ok ([o.le x y, .not (o.lt x y)] ++ f) (.eq x y) &&
      !ok [o.finite y] (.or (o.le x y) (o.lt y x)) && !ok f (o.lt x x) do
    throw <| IO.userError "bad finite order inference"

-- `isFinite` is not implicit in HOL. Check negative branches, both signs
-- and operand orders, a rounded intermediate and a zero divisor. In
-- particular a proof of just one endpoint must never suffice.
private def testIntervals (f : FloatBounds) (ty : HolTy) (lit : Float → HolTerm) (large : Float) : IO Unit := do
  let x := HolTerm.var "x" ty
  let y := HolTerm.var "y" ty
  let lo := lit (-1.0)
  let hi := lit 1.0
  let z := lit 0.0
  let gain := lit large
  let fx := f.finite x
  let fy := f.finite y
  let l := f.le lo x
  let h := f.le x hi
  let ok := fun hs t => (Thm.arithDecide hs (f.finite t)).toOption.isSome
  let safe := [fx,l,h]
  let p := f.mul gain x
  let q := f.mul y x
  let huge := f.mul x (lit 2.0)
  let mag := f.unary "abs" x
  let cap := f.le mag hi
  let cmp := fun hs g => (Thm.arithDecide hs g).toOption.isSome
  unless cmp [] (.not (f.le hi lo)) && cmp [fx,cap] (.not (f.lt hi x)) &&
      !cmp [] (.not (f.lt lo hi)) && !cmp [] (.not (f.le z (lit (-0.0)))) &&
      !cmp [fx,cap] (.not (f.le hi x)) && !cmp [cap] (.not (f.lt hi x)) &&
      !cmp [fx] (.not (f.lt hi huge)) do
    throw <| IO.userError "incorrect refutation of a floating-point comparison"
  unless ok [fx,cap] p && ok [fx,.not (f.lt hi mag)] p &&
      ok [fx,f.le mag gain,cap] p && ok [fx,f.le lo x,f.le x gain,h] p &&
      ok [fx,cap,f.finite mag] (f.mul mag gain) &&
      ok [fx,cap,f.finite huge] (f.mul huge (lit 2.0)) &&
      cmp [fx,cap] l && cmp [fx,cap] h && cmp [fx,cap] (f.lt mag (lit 2.0)) &&
      cmp safe cap && cmp [fx] (f.le (f.unary "abs" (f.unary "sin" x)) hi) &&
      !cmp [fx,cap] (f.lt x hi) && !cmp [fx,cap] (f.lt lo x) &&
      !cmp [fx] cap && !cmp [fx] (f.le mag (lit (-1.0))) &&
      !ok [cap] p && !ok [fx,f.le hi mag] p && !ok [fx,.not cap] p &&
      !ok [fx,f.le (f.unary "abs" y) hi] p && !ok [fx,f.le mag (lit 2.0)] p do
    throw <| IO.userError "incorrect finite magnitude inference"
  unless ok safe p && ok safe (f.mul x gain) && ok (fy :: safe) q &&
      ok [fx,.not (f.lt x lo),.not (f.lt hi x)] p &&
      ok safe (f.div (f.add x hi) (lit (-0.5))) &&
      ok safe (f.unary "round" (f.sub (f.mul x x) x)) &&
      !ok [l,h] p && !ok [fx,l] p && !ok [fx,h] p && !ok [fx,l,f.le y hi] p &&
      !ok [fx,l,f.le x (lit 2.0)] p && !ok [fx,f.le (lit (-2.0)) x,h] p &&
      !ok [fx,f.lt lo x,f.lt hi x] p && !ok safe q && !ok safe (f.div x z) &&
      !ok safe (f.mul huge gain) && !ok [fx] (f.add x x) && !ok [fx] (f.unary "round" huge) &&
      ok [fx,fy] (f.mul (f.unary "sin" x) y) && ok [fx] (f.mul gain (f.unary "cos" x)) &&
      !ok [fy] (f.mul (f.unary "sin" x) y) && !ok [fx] (f.unary "cos" huge) &&
      !ok safe (f.unary "log" x) && !ok safe (f.unary "tan" x) do
    throw <| IO.userError "unsafe float interval or lost a bounded computation"
  let norm := f.unary "sqrt" (f.add (f.mul x x) (f.mul y y))
  let reci := f.div hi norm
  let bounded := [fx,fy,cap,f.le (f.unary "abs" y) hi]
  let above := f.lt (lit 0.5) norm
  let good := above :: bounded
  let neq := HolTerm.not (.eq norm z)
  unless ok bounded norm && ok good reci && ok good (f.mul x reci) && cmp good neq &&
      cmp good (.not (.eq z norm)) && !cmp bounded neq && !ok bounded reci &&
      ok (.not (f.le norm hi) :: bounded) reci && ok (f.le hi norm :: bounded) reci &&
      !ok (f.le z norm :: bounded) reci && !ok (f.lt lo norm :: bounded) reci &&
      !ok (f.lt norm hi :: bounded) reci && !ok (f.lt hi x :: [fx]) reci &&
      !ok [fx,fy] norm && !ok [fx,cap] norm && !ok [above] reci &&
      !ok bounded (f.unary "sqrt" (f.mul x y)) && !ok bounded (f.unary "sqrt" (f.sub (f.mul x x) (f.mul y y))) &&
      !ok [fx,fy,f.lt (lit 0.5) y] (f.div gain y) && !ok [fx,fy,f.lt hi y] (f.div hi x) do
    throw <| IO.userError "unjustified square root, divisor floor or reciprocal"
  unless f.constant hi == some (Int.ofNat f.one) && f.constant gain == some (Int.ofNat f.largest) &&
      f.constant (lit (-0.0)) == some 0 && f.constant lo == some (-(Int.ofNat f.one)) &&
      f.constant (lit (1.0 / 0.0)) == none && f.constant (lit (0.0 / 0.0)) == none do
    throw <| IO.userError "wrong magnitude at IEEE boundary"

-- Match projections through renamed binders, but not across fields.
private def testFieldMatching : IO Unit := do
  let v := HolTerm.var "v" (holVec 2)
  let arg := HolTerm.var "_rf0" (holVec 2)
  let [px, _] := v.vecComps 2 | throw <| IO.userError "missing Vec2 pattern"
  let [x, y] := arg.vecComps 2 | throw <| IO.userError "missing Vec2 projections"
  let find := fun t => matchHolTerm 64 [("v", holVec 2)] px t []
  unless ((find x).bind (·.lookup "v")).any (alphaEq 32 arg) && (find y).isNone do
    throw <| IO.userError "wrong field specialization"

private def testPrecision : IO Unit := do
  let lit := HolTerm.float32Lit ""
  let a := lit 1.0
  let b := lit 1.00000001
  let x := HolTerm.var "x" holFloat32
  let ok := fun hs g => (Thm.arithDecide hs g).toOption.isSome
  let f := HolTerm.isFinite32 x
  -- Looks like a float comparison, but the head has the wrong type.
  let bad := HolTerm.app (.app (.const "Float32.le" (.arrow .float (.arrow .float .bool))) x) a
  let badAbs := HolTerm.app (.const "Float32.abs" (.arrow .float .float)) x
  unless !ok [f,.float32Le badAbs a] (.isFinite32 (.float32Bin "mul" x (lit 2.0))) &&
      !ok [f,.float32Le (bounds32.unary "abs" x) a] (.float32Lt x b) &&
      ok [] (.float32Le b a) && !ok [] (.float32Lt a b) &&
      !ok [f,.float32Le (lit 0.0) x,bad] (.isFinite32 (.float32Bin "mul" x (lit 2.0))) &&
      !ok [f,.float32Le (lit 0.0) x,.float32Le x a] (.isFinite32 (.float32Bin "div" x (lit 1.0e-50))) &&
      bounds32.constant (lit (Float32.ofBits 1).toFloat) == some 1 &&
      bounds64.constant (.floatLit "" (Float.ofBits 1)) == some 1 &&
      bounds32.constant (lit 1.0e39) == none do
    throw <| IO.userError "wrong type or wrong target precision in bounds"

private def boundedClient := r#"core module Client exposing (amp, pcm, sample, guarded, rest, degrees)
import Std.Math

degrees : Float32 -> Float32
degrees x =
  case
    | Float32.abs x <= 1000.0f32 -> x * 57.29578f32
    | otherwise -> 0.0f32

amp : Float -> Float
amp x = Math.clampF64 x (-2.0) 1.0 * 100000.0

pcm : Float32 -> Float32
pcm x = Float32.round (Math.clampF32 x (-1.0f32) 1.0f32 * 32767.0f32)

sample : Float32 -> Float32
sample x =
  case
    | -1.0f32 <= x && x <= 1.0f32 -> x * 1000.0f32
    | otherwise -> 0.0f32

guarded : Float32 -> Float32
guarded x =
  case
    | x < -1.0f32 || x > 1.0f32 -> 0.0f32
    | otherwise -> 10000.0f32 * x

rest : Float -> Float
rest x =
  let u = Math.clampF64 x 0.0 1.0
  in (u + 2.0) * (u - 0.1) / 0.125
"#

private def projected := r#"core module Client exposing (scale)
import Std.Math

scale : Float32 -> Float32 -> Vec3
scale a g =
  Vec3.new ((Math.mat4RotateX a).c1.z * g)
           ((Math.mat4RotateY a).c2.x * g)
           ((Math.mat4RotateZ a).c0.y * g)
"#

private def testBoundedClient (c : Corpus) : IO Unit := do
  discard <| strict c.xy c.hol c.source c.script {} (some boundedClient)
  discard <| strict c.xy c.hol c.source c.script {} (some projected)
  let noGain <- c.withoutLaws ["rotateZ_gain"]
  let stripped <- c.withoutLaws ["clampF32_bounds", "clampF32_unit_product"]
  for (script, src) in [(stripped, boundedClient),
      (noGain, projected),
      (c.script, projected.replace "c0.y * g" "c0.y * g * 2.0f32"),
      (c.script, boundedClient.replace "Float32.abs x" "x"),
      (c.script, boundedClient.replace "-1.0f32 <= x && " ""),
      (c.script, boundedClient.replace "x < -1.0f32 || " ""),
      (c.script, boundedClient.replace "100000.0" "1.0e308")] do
    match verifyProjectModules [(c.xy,c.source), ("Client.xy",src)] [(c.xy,c.hol,script)] true ["Client.xy"] with
    | .error e => unless e.contains "float_finite" do throw <| IO.userError e
    | .ok _ => throw <| IO.userError s!"unbounded client accepted: {src}"

private def unitClient := r#"core module Client exposing (unit)
import Std.Math

unit : Vec2 -> Vec3 -> (Vec2, Vec3)
unit a b = (Math.vec2Normalize a, Math.vec3Normalize b)
"#

private def testNormalize (c : Corpus) : IO Unit := do
  let c := { c with strictClient? := some unitClient }
  discard <| strict c.xy c.hol c.source c.script {} c.strictClient?
  testMutants c [
    ("vec2Normalize_standard", "Vec2.scale v (1.0f32 / len)", "Vec2.scale v (0.5f32 / len)",
     "(Math.vec2Normalize (Vec2.new 4.0f32 0.0f32)).x == 1.0f32"),
    ("vec3Normalize_scaled", "Vec3.scale v ((1.0f32 / len) * scale)", "Vec3.scale v ((0.5f32 / len) * scale)",
     "Float32.toBits (Math.vec3Normalize (Vec3.new 3.0e38f32 0.0f32 0.0f32)).x == 0x3F7FFFFFu32")]

private def angles := r#"core module Client exposing (normalize, turn, z)
import Std.Math

normalize : &Math.Quat -> Math.Quat
normalize q = Math.quatNormalize q

turn : Vec3 -> Float32 -> Math.Quat
turn axis r = Math.quatFromAxisAngle axis r

z : Vec3 -> Float32 -> Float32
z v r = (Math.vec3Normalize v).z * Float32.sin r
"#

private def testAngles (c : Corpus) : IO Unit := do
  let c := { c with strictClient? := some angles }
  discard <| strict c.xy c.hol c.source c.script {} c.strictClient?
  let stripped <- c.withoutLaws ["vec3Normalize_finite", "axisAngle_finite"]
  for (s, src) in [(stripped, angles), (c.script, angles.replace "Float32.sin r" "r")] do
    match verifyProjectModules [(c.xy,c.source), ("Client.xy",src)] [(c.xy,c.hol,s)] true ["Client.xy"] with
    | .error e => unless e.contains "float_finite" do throw <| IO.userError e
    | .ok _ => throw <| IO.userError "accepted projection without the necessary bounds"
  testMutants c [
    ("quatIdentity_components", "quatIdentity () = Quat { x = 0.0f32", "quatIdentity () = Quat { x = 1.0f32",
     "(Math.quatIdentity ()).x == 0.0f32"),
    ("unitQuaternion_scaled", "let inv = (1.0f32 / len)", "let inv = (0.5f32 / len)",
     "(Math.quatNormalize &(Math.Quat { x = 3.0e38f32, y = 0.0f32, z = 0.0f32, w = 0.0f32 })).x > 0.9f32"),
    ("axisAngle_components", "angleRad * 0.5f32", "angleRad * 0.25f32",
     "(Math.quatFromAxisAngle (Vec3.new 1.0f32 0.0f32 0.0f32) 2.0f32).x > 0.8f32")]
    ["vec3Normalize_finite"]

private def boxes := r#"core module Client exposing (deg, hits, skipped)
import Std.Math

deg : Float32 -> Float32
deg x =
  case
    | Float32.abs x <= 1000.0f32 -> Math.radToDeg x
    | otherwise -> 0.0f32

hits : Float32 -> Float32 -> (Bool, Bool, Math.Rect)
hits x y =
  let rect = Math.Rect { x = 0.0f32, y = 1.0f32, w = 320.0f32, h = 240.0f32 }
  in (Math.rectContains &rect x y, Math.rectIntersects &rect &rect, Math.rectInset &rect 2.0f32)

skipped : Bool
skipped = Math.rectContains &(Math.Rect { x = 3.0e38f32, y = 0.0f32, w = 3.0e38f32, h = 1.0f32 }) 0.0f32 0.0f32
"#

private def testBoxes (c : Corpus) : IO Unit := do
  discard <| strict c.xy c.hol c.source c.script c.deps (some boxes)
  for (src, failure) in [(boxes.replace "}) 0.0f32 0.0f32" "}) 3.0e38f32 0.0f32", "skipped_precondition_Std.Math.rectContains"),
      (boxes.replace "&rect 2.0f32" "&rect 3.0e38f32", "hits_precondition_Std.Math.rectInset")] do
    match verifyProjectModules [(c.xy,c.source), ("Client.xy",src)] [(c.xy,c.hol,c.script)] true ["Client.xy"] with
    | .error e => unless e.contains failure do throw <| IO.userError e
    | .ok _ => throw <| IO.userError s!"accepted: {src}"
  let r := "&(Math.Rect { x = 1.0f32, y = 1.0f32, w = 10.0f32, h = 8.0f32 })"
  testMutants { c with strictClient? := some boxes } [
    ("rectContains_half_open", "py < r.y + r.h", "py <= r.y + r.h", s!"not (Math.rectContains {r} 1.0f32 9.0f32)"),
    ("rectIntersects_strict", "a.y + a.h > b.y", "a.y + a.h >= b.y",
     "not (Math.rectIntersects " ++ r ++ " &(Math.Rect { x = 1.0f32, y = 9.0f32, w = 1.0f32, h = 1.0f32 }))"),
    ("rectInset_components", "r.h - twoPad", "r.w - twoPad", s!"(Math.rectInset {r} 2.0f32).h == 4.0f32")]

-- Compare the published operations with a narrower, fixed-limits alternative.
-- Each test checks the real provider and a separate importer.
private def inputLimits := r#"traps_unless radToDeg (rad : Float32) : Float32.abs rad <= 1.0e36f32
traps_unless lerpF32 (a : Float32) (b : Float32) (t : Float32) :
  Float32.abs a <= 1.0e37f32 /\ Float32.abs b <= 1.0e37f32 /\ Float32.abs t <= 1.0f32
traps_unless lerpF64 (a : Float) (b : Float) (t : Float) :
  Float.abs a <= 1.0e307 /\ Float.abs b <= 1.0e307 /\ Float.abs t <= 1.0
"#

private def guardedCalls := r#"core module Client exposing (degrees, blend32, blend64)
import Std.Math

degrees : Float32 -> Float32
degrees x =
  case
    | Float32.abs x <= 1000.0f32 -> Math.radToDeg x
    | otherwise -> 0.0f32

blend32 : Float32 -> Float32 -> Float32 -> Float32
blend32 x y t =
  case
    | -100.0f32 <= x && x <= 100.0f32 && Float32.abs y < 100.0f32 && Float32.abs t <= 1.0f32 -> Math.lerpF32 x y t
    | otherwise -> x

blend64 : Float -> Float -> Float -> Float
blend64 x y t = Math.lerpF64 (Math.clampF64 x (-1.0) 1.0) (Math.clampF64 y (-1.0) 1.0) (Math.clampF64 t 0.0 1.0)
"#

private def extrapolate := r#"core module Client exposing (extrapolate)
import Std.Math

extrapolate : Float32
extrapolate = Math.lerpF32 1.0f32 2.0f32 2.0f32
"#

private def testContracts (c : Corpus) : IO Unit := do
  let [before, rest] := c.contracts.splitOn "traps_unless radToDeg" | throw <| IO.userError "lost radToDeg"
  let [num, after] := rest.splitOn "traps_unless rectContains" | throw <| IO.userError "lost rectContains"
  let operations := "traps_unless radToDeg" ++ num
  let attach := fun text => c.script.replace operations text
  let limits := before ++ inputLimits ++ "traps_unless rectContains" ++ after
  let reject := fun script src (where_ : String) => do
    match verifyProjectModules [(c.xy,c.source), ("Client.xy",src)] [(c.xy,c.hol,script)] true ["Client.xy"] with
    | .error e => unless e.contains where_ do throw <| IO.userError e
    | .ok _ => throw <| IO.userError s!"missing numerical failure: {where_}"
  for policy in [inputLimits, operations] do
    let script := attach policy
    discard <| strict c.xy c.hol c.source script c.deps (some guardedCalls)
    reject script (guardedCalls.replace "Float32.abs x" "x") "degrees_precondition_Std.Math.radToDeg"
    reject script (extrapolate.replace "1.0f32 2.0f32 2.0f32" "(-3.0e38f32) 3.0e38f32 2.0f32")
      "extrapolate_precondition_Std.Math.lerpF32"
    -- The default mode doesn't require a proof of a trap-only condition.
    discard <| IO.ofExcept (verifyProjectModules [(c.xy,c.source), ("Client.xy",extrapolate)]
      [(c.xy,c.hol,script)] false ["Client.xy"])
  reject (attach inputLimits) extrapolate "extrapolate_precondition_Std.Math.lerpF32"
  discard <| strict c.xy c.hol c.source (attach operations) c.deps (some extrapolate)
  -- A too-weak contract fails on the provider, even for a safe client.
  reject (attach (inputLimits.replace "1.0e36f32" "1.0e38f32")) guardedCalls "`Std.Math.radToDeg` here"
  let incomplete := operations.replace "isFinite (b - a) /\\ isFinite ((b - a) * t) /\\ " ""
  reject (attach incomplete) guardedCalls "`Std.Math.lerpF32` here"
  -- Even bounded calls require an actual interface contract, not just
  -- a conditional theorem about the function's return value.
  reject (attach "") guardedCalls "`Std.Math.radToDeg` here"
  let bounded := { c with contracts := limits, strictClient? := some guardedCalls }
  testMutants bounded [
    ("radToDeg_bounded", "rad * 57.29578f32", "rad * 57.0f32", "Math.radToDeg 1.0f32 == 57.29578f32"),
    ("lerpF32_bounded", "e37f32 -> a +", "e37f32 -> b +", "Math.lerpF32 2.0f32 4.0f32 0.5f32 == 3.0f32"),
    ("lerpF64_bounded", "e307 -> a +", "e307 -> b +", "Math.lerpF64 2.0 4.0 0.5 == 3.0")]
    ["clampF64_finite", "clampF64_bounds"]
  testMutants { c with strictClient? := some guardedCalls } [
    ("lerpF32_wide", "a * (1.0f32 - t) + b * t", "b * t",
     "Math.lerpF32 (-3.0e38f32) 3.0e38f32 0.5f32 == 0.0f32"),
    ("lerpF64_wide", "a * (1.0 - t) + b * t", "b * t",
     "Math.lerpF64 (-1.0e308) 1.0e308 0.5 == 0.0")]
    ["clampF64_finite", "clampF64_bounds"]

def run : IO Unit := do
  testIntervals bounds64 .float (.floatLit "") (Float.ofBits 0x7fefffffffffffff)
  testIntervals bounds32 holFloat32 (.float32Lit "") (Float32.ofBits 0x7f7fffff).toFloat
  testPrecision
  testFieldMatching
  testOrder order64 .float
  testOrder order32 holFloat32
  let c <- loadCorpus "Math" (strictClient? := some client)
  testBoundedClient c
  testBoxes c
  testNormalize c
  testAngles c
  testContracts c
  for n in ["clampF64_bounds", "clampF32_bounds", "clampF32_min_max", "clampF64_min_max"] do
    let law <- c.requireLaw n
    let broken := law.statement.replace "lo <= hi -> " ""
    match checkProject [(c.xy, c.source)] [(c.xy, c.hol, c.contracts ++ broken ++ law.proof)] false [c.xy] with
    | .error e => unless e.contains s!"theorem `{n}`:" do throw <| IO.userError e
    | .ok _ => throw <| IO.userError s!"{n} forgot ordered endpoints"
  -- Real overflow in radToDeg must not become a guarantee for importers.
  match verifyProjectModules [(c.xy, c.source), ("Client.xy", client.replace "degToRad" "radToDeg")]
      [(c.xy,c.hol,c.script)] true ["Client.xy"] with
  | .error e => unless e.contains "precondition_Std.Math.radToDeg" do throw <| IO.userError e
  | .ok _ => throw <| IO.userError "accepted unbounded radToDeg"
  testMutants c (mutations ++ rotationMutations)
  let pixels := { c with strictClient? := some color }
  discard <| strict c.xy c.hol c.source c.script {} pixels.strictClient?
  testMutants pixels colorMutations ["clampF32_finite", "clampF32_bounds"]
  rediscover c

end Xylem.Tests.MathProofs
