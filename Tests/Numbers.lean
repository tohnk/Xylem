/-!
Proofs about `Float32`, vectors, and fixed-width integers, checked by `testNumberProofsSuite`.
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

/-- Game-like records with every number and vector type. Only `step` can trap. -/
def gameCode : String :=
  r#"core module Game exposing (Ent(..), setX, step, hurt, heal, isDead, spend, half, flip, toSmall, cap, score, big)

record Ent = { at : Vec2, vel : Vec2, hp : Int32, gold : UInt32, xp : UInt64, speed : Float32 }

setX : Ent -> Float32 -> Ent
setX e v = { e | at.x = v }

step : Ent -> Float32 -> Ent
step e dt = { e | at = e.at + Vec2.scale e.vel dt }

hurt : Ent -> Int32 -> Ent
hurt e d = case d < 0i32 || d >= e.hp
  | True -> { e | hp = 0i32 }
  | False -> { e | hp = e.hp - d }

heal : Ent -> Ent
heal e = case e.hp < 100i32 && e.hp >= 0i32
  | True -> { e | hp = e.hp + 5i32 }
  | False -> e

isDead : &Ent -> Bool
isDead e = e.hp == 0i32

spend : Ent -> UInt32 -> Maybe Ent
spend e n = case n <= e.gold
  | True -> Just ({ e | gold = e.gold - n })
  | False -> Nothing

half : Int32 -> Int32 -> Int32
half a b = case b == 0i32 || b == -1i32
  | True -> 0i32
  | False -> a / b

flip : Vec2 -> Vec2
flip v = { v | x = v.y, y = v.x }

toSmall : Int -> Int32
toSmall n = case Int32.fromInt n
  | Just s -> s
  | Nothing -> 0i32

cap : Int32 -> Int32
cap n = case n
  | 0i32 -> 1i32
  | _ -> n

score : UInt64 -> UInt64
score x = case x < 1000u64
  | True -> x * 2u64 + 1u64
  | False -> x

big : Int32
big = Int32.maxValue
"#

def gameProof : String :=
  r#"proof Game

traps_unless step (e : Ent) (dt : Float32) :
  isFinite (e.vel.x * dt) /\ isFinite (e.vel.y * dt) /\ isFinite (e.at.x + e.vel.x * dt) /\ isFinite (e.at.y + e.vel.y * dt)
theorem setx_keeps_y : forall (e : Ent) (v : Float32). (setX e v).at.y = e.at.y /\ (setX e v).at.x = v /\ (setX e v).hp = e.hp
proof
  induction e
  case Ent (at : Vec2) (vel : Vec2) (hp : Int32) (gold : UInt32) (xp : UInt64) (speed : Float32) =>
    induction at
    case Vec2 (x : Float32) (y : Float32) =>
      by auto [setX]
qed

theorem step_moves : forall (e : Ent) (dt : Float32). (step e dt).at.x = e.at.x + e.vel.x * dt /\ (step e dt).vel = e.vel
proof
  induction e
  case Ent (at : Vec2) (vel : Vec2) (hp : Int32) (gold : UInt32) (xp : UInt64) (speed : Float32) =>
    by auto [step, Vec2.add, Vec2.scale]
qed

theorem flip_twice : forall (v : Vec2). flip (flip v) = v
proof
  induction v
  case Vec2 (x : Float32) (y : Float32) =>
    by simp [flip]
qed

theorem hurt_never_negative : forall (e : Ent) (d : Int32). (hurt e d).hp >= 0i32
proof
  induction e
  case Ent (at : Vec2) (vel : Vec2) (hp : Int32) (gold : UInt32) (xp : UInt64) (speed : Float32) =>
    by grind [hurt]
qed

theorem heal_adds : forall (e : Ent). e.hp >= 0i32 -> e.hp < 100i32 -> Int32.toInt (heal e).hp = Int32.toInt e.hp + 5
proof
  induction e
  case Ent (at : Vec2) (vel : Vec2) (hp : Int32) (gold : UInt32) (xp : UInt64) (speed : Float32) =>
    by grind [heal]
qed

theorem heal_le : forall (e : Ent). (heal e).hp >= e.hp
proof
  induction e
  case Ent (at : Vec2) (vel : Vec2) (hp : Int32) (gold : UInt32) (xp : UInt64) (speed : Float32) =>
    by grind [heal]
qed

theorem small_id : forall (n : Int32). toSmall (Int32.toInt n) = n
proof
  by grind [toSmall]
qed

theorem score_val : forall (x : UInt64). x < 1000u64 -> UInt64.value (score x) = UInt64.value x * 2 + 1
proof
  by grind [score]
qed

theorem big_val : Int32.toInt big = 2147483647 /\ big = 2147483647i32
proof
  by auto [big]
qed

theorem dead : forall (e : Ent). isDead e = (e.hp = 0i32)
proof
  induction e
  case Ent (at : Vec2) (vel : Vec2) (hp : Int32) (gold : UInt32) (xp : UInt64) (speed : Float32) =>
    by grind [isDead]
qed
"#

/-- Claims about `gameCode` that are false: `(theorem, proof steps before the tactic, definitions)`. -/
def gameFalseClaims : List (String × List String × String) :=
  let ent := ["induction e", "case Ent (at : Vec2) (vel : Vec2) (hp : Int32) (gold : UInt32) (xp : UInt64) (speed : Float32) =>"]
  let vec := ["induction at", "case Vec2 (x : Float32) (y : Float32) =>"]
  [ ("forall (e : Ent) (v : Float32). (setX e v).at.y = v", ent ++ vec, "setX")
  , ("forall (e : Ent) (v : Float32). (setX e v).at = e.at", ent ++ vec, "setX")
  , ("forall (e : Ent) (dt : Float32). (step e dt).at.x = e.at.x + e.vel.y * dt", ent, "step, Vec2.add, Vec2.scale")
  , ("forall (v : Vec2). flip v = v", ["induction v", "case Vec2 (x : Float32) (y : Float32) =>"], "flip")
  -- Healing stops at 100.
  , ("forall (e : Ent). Int32.toInt (heal e).hp = Int32.toInt e.hp + 5", ent, "heal")
  , ("forall (e : Ent) (d : Int32). (hurt e d).hp < e.hp", ent, "hurt")
  , ("forall (e : Ent) (d : Int32). (hurt e d).hp >= 1i32", ent, "hurt")
  , ("forall (n : Int). Int32.toInt (toSmall n) = n", [], "toSmall")
  , ("forall (n : Int). Int32.toInt (Int32.ofInt n) = n", [], "toSmall")
  , ("forall (a : Int32) (b : Int32). a + b >= a", [], "half")
  , ("forall (a : Int32) (b : Int32). b >= 0i32 -> a + b >= a", [], "half")
  , ("forall (a : UInt32) (b : UInt32). UInt32.toInt (a + b) = UInt32.toInt a + UInt32.toInt b", [], "half")
  , ("forall (x : UInt64). UInt64.value (score x) = UInt64.value x * 2 + 1", [], "score")
  , ("forall (x : UInt64). UInt64.value x <= 9223372036854775807", [], "score")
  , ("big = 2147483646i32", [], "big")
  , ("forall (a : Float32) (b : Float32). isFinite (a + b)", [], "half")
  , ("forall (a : Float32) (b : Float32). isFinite a -> isFinite b -> isFinite (a + b)", [], "half")
  , ("forall (a : Float32) (b : Float32). a + b = b", [], "half")
  , ("1.5f32 = 2.5f32", [], "half")
  , ("forall (a : Vec2) (b : Vec2). (a + b).x = a.x", ["induction a", "case Vec2 (x : Float32) (y : Float32) =>"], "Vec2.add") ]

def gameClaimProof (claim : String) (steps : List String) (defs tactic : String) : String :=
  let indented := ((List.range steps.length).zip steps).map fun (i, s) => "".pushn ' ' (2 + 2 * ((i + 1) / 2)) ++ s ++ "\n"
  s!"proof Game\n\ntheorem claim : {claim}\nproof\n" ++ String.join indented ++ "".pushn ' ' (4 + 2 * (steps.length / 2)) ++
    s!"by {tactic} [{defs}]\nqed\n"

/-- Functions that strict mode must refuse, because they can trap: `(type, body of f a b)`. -/
def canTrap : List (String × String) :=
  [ ("Int32", "a + b"), ("Int32", "a - b"), ("Int32", "a * b"), ("Int32", "a / b"), ("Int32", "a % b"), ("Int32", "-a - (b - b)")
  , ("Int32", "case b == 0i32\n  | True -> a\n  | False -> a / b")
  , ("Int32", "case a > 0i32 && b > 0i32\n  | True -> a + b\n  | False -> a")
  , ("UInt32", "a + b"), ("UInt32", "a - b"), ("UInt32", "a % b"), ("UInt64", "a * b"), ("UInt64", "case a > b\n  | True -> b - a\n  | False -> b")
  , ("Float32", "a + b"), ("Float32", "a / b"), ("Float32", "Float32.sqrt a + (b - b)"), ("Vec2", "a + b"), ("Vec3", "Vec3.cross a b")
  , ("Vec4", "Vec4.scale a (Vec4.dot a b)") ]

/-- Like `canTrap`, but guarded so that no input traps. -/
def cannotTrap : List (String × String) :=
  [ ("Int32", "case b > 0i32\n  | True -> a % b\n  | False -> a"), ("Int32", "case b == 0i32 || b == -1i32\n  | True -> b\n  | False -> a / b")
  , ("Int32", "case a > -100i32 && a < 100i32 && b == 7i32\n  | True -> (a + b) * 2i32 - a\n  | False -> b")
  , ("UInt32", "case a > b\n  | True -> a - b\n  | False -> b - a"), ("UInt64", "case b\n  | 0u64 -> a\n  | _ -> a / b")
  , ("Float32", "case a < b\n  | True -> -a\n  | False -> Float32.abs b"), ("Vec3", "case a == b\n  | True -> -a\n  | False -> { b | x = a.y }") ]

def binaryFunction (ty body : String) : String :=
  s!"core module Num exposing (f)\n\nf : {ty} -> {ty} -> {ty}\nf a b =\n  " ++ body.replace "\n" "\n  " ++ "\n"

/-- A module with the name of a built-in, whose `length` is not the built-in one. -/
def builtinNamedModule : String :=
  "core module String exposing (length)\n\nlength : String -> Int\nlength _ = -5\n"

end Xylem.Tests
