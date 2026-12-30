/-!
What proofs assume about numbers, checked by `testNumberProofsSuite`.
-/

namespace Xylem.Tests

/-- `-0.0 == 0.0`, and no operation tells them apart: the prover replaces equals by equals. -/
def zeros : String :=
  r#"core module Zeros exposing (main)

record P = { f : Float, g : Float32, v : Vec2 } deriving (Eq, Debug)

b : Bool -> String
b x = String.fromBool x

main : String
main =
  let z = 0.0
      n = -0.0
      zf = 0.0f32
      nf = -0.0f32
      p = P { f = z, g = zf, v = Vec2.new zf zf }
      q = P { f = n, g = nf, v = Vec2.new nf nf }
  in String.join &[
    b (z == n), b (zf == nf), b (p == q), b ([z] == [n]), b ([zf] == [nf]), b ((z, 1) == (n, 1)), b (Just z == Just n),
    b (Vec2.new zf zf == Vec2.new nf nf),
    b (Float.compare &z &n == EQ),
    b (Float.toBits z == Float.toBits n), b (Float32.toBits zf == Float32.toBits nf),
    b (String.fromFloat z == String.fromFloat n), b (P.debug &p == P.debug &q),
    b (Float.atan2 z (-1.0) == Float.atan2 n (-1.0)), b (Float32.atan2 zf (-1.0f32) == Float32.atan2 nf (-1.0f32)),
    b (Float.pow z 3.0 == Float.pow n 3.0), b (Float.min z n == Float.min n z), b (Float.sqrt z == Float.sqrt n),
    b (Float.toFloat32 z == Float.toFloat32 n), b (Float.round z == Float.round n)] &" "
"#

def zerosExpected : String :=
  "True True True True True True True True True True True True True True True True True True True True"

/-- A module with the name of a built-in, whose `length` is not the built-in one. -/
def builtinNamedModule : String :=
  "core module String exposing (length)\n\nlength : String -> Int\nlength _ = -5\n"

end Xylem.Tests
