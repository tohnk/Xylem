/-!
Record updates that use up the field they replace, such as `{ e | name = String.append e.name "!" }`, and updates of
one component of a vector, such as `{ p | at.x = 0.0f32 }`, checked by `testRecordUpdateSuite`.
-/

namespace Xylem.Tests

/-- One function per way an update can use the record: several fields, nested records, the whole record before a
    field is taken, shadowed names, lambdas, and branches. The expected text is from a separate model. -/
def fieldUpdates : String :=
  r#"core module Fields exposing (main)

record Ent = { name : String, tags : Array String, hp : Int }

record Pos = { at : Vec2, label : String }

record W = { hero : Ent, foe : Ent, turn : Int, pos : Pos }

show : &Ent -> String
show e = String.concat &[copy e.name, "/", String.join &e.tags &",", "/", String.fromInt e.hp]

ent : String -> Ent
ent n = Ent { name = copy n, tags = [String.append (copy n) "1", String.append n "2"], hp = 5 }

bang : Ent -> Ent
bang e = { e | name = String.append e.name "!" }

both : Ent -> Ent
both e = { e | tags = Array.push e.tags (copy e.name), hp = e.hp + 1, name = String.append e.name "?" }

-- A whole-record use before the first field is taken.
early : Ent -> Ent
early e = { e | hp = String.length &(show &e), name = String.append e.name "!" }

-- The old `tags` is replaced without being used.
dropOld : Ent -> Ent
dropOld e = { e | tags = [], name = String.append e.name "-" }

swap : W -> W
swap w = { w | hero.name = w.foe.name, foe.name = w.hero.name, turn = w.turn + 1 }

deep : W -> W
deep w = { w | hero.tags = Array.push w.hero.tags (copy w.foe.name), pos.label = String.append w.pos.label "x" }

wholeField : W -> W
wholeField w = { w | hero = bang w.hero, foe = { w.foe | name = String.append w.foe.name "~" } }

shadow : Ent -> Ent
shadow e = { e | name = let e = &e.name in String.append (copy e) (let g = \e -> String.append e "s" in g "t"), tags = Array.push e.tags (let e = 3 in String.fromInt e) }

viaLambda : Ent -> Ent
viaLambda e = { e | tags = Array.map &e.tags (\t -> String.append (copy t) (String.fromInt e.hp)) }

branch : Ent -> Ent
branch e = { e | name = case e.hp > 3
  | True -> String.append e.name "+"
  | False -> "none" }

matched : Ent -> Ent
matched e = { e | name = case Array.pop e.tags
  | (_, Just t) -> t
  | (_, Nothing) -> e.name, tags = [] }

main : String
main =
  let w = W { hero = ent "h", foe = ent "f", turn = 1, pos = Pos { at = Vec2.new 1.0f32 2.0f32, label = "l" } }
      w = wholeField (deep (swap w))
  in String.concat &[show &(bang (ent "a")), " ", show &(both (ent "b")), " ", show &(early (ent "c")), " ", show &(dropOld (ent "d")), " ",
    show &(shadow (ent "e")), " ", show &(viaLambda (ent "g")), " ", show &(branch (ent "i")), " ", show &(matched (ent "j")), " ",
    show &w.hero, " ", show &w.foe, " ", copy w.pos.label, " ", String.fromInt w.turn]
"#

def fieldUpdatesExpected : String :=
  "a!/a1,a2/5 b?/b1,b2,b/6 c!/c1,c2/9 d-//5 ets/e1,e2,3/5 g/g15,g25/5 i+/i1,i2/5 j2//5 f!/h1,h2,h/5 h~/f1,f2/5 lx 2"

/-- `(name, program, result)`. -/
def fieldUpdateMore : List (String × String × String) :=
  [ ("generic_fields", r#"core module Fields exposing (main)

record Named a = { name : String, val : a, old : Maybe a }

bump : Named (linear a) -> Named (linear a)
bump n = { n | name = String.append n.name "!" }

shift : Named a -> a -> Named a
shift n v = { n | old = Just n.val, val = v }

grow : Named a -> Named a
grow p = { p | name = String.append p.name "." }

main : String
main =
  let a = grow (bump (shift (Named { name = "i", val = 1, old = Nothing }) 2))
      b = grow (bump (shift (Named { name = "s", val = String.append "x" "y", old = Nothing }) "z"))
  in String.concat &[copy a.name, String.fromInt (a.val + Maybe.unwrapOr (copy a.old) 0), copy b.name, copy b.val, Maybe.unwrapOr (copy b.old) "none"]
"#, "i!.3s!.zxy")
  , ("borrowed_fields", r#"core module Fields exposing (main)

record V 'a = { s : &'a String, t : String }

f : V 'a -> V 'a
f v = { v | t = String.append v.t (copy v.s) }

g : V 'a -> &'a String -> V 'a
g v s = { v | t = String.append v.t "+", s = s }

h : V 'a -> &'a String
h v =
  let v = { v | t = String.append v.t "+" }
  in v.s

main : String
main =
  let a = String.append "a" "b"
      b = String.append "c" "d"
      v = g (f (V { s = &a, t = "t" })) &b
      out = String.append (copy v.t) (copy v.s)
  in String.append out (copy (h v))
"#, "tab+cdcd")
  , ("base_inside_another_record", r#"core module Fields exposing (main)

record Ent = { name : String, hp : Int }

record W = { hero : Ent, turn : Int }

f : W -> Ent
f w = { w.hero | name = String.append w.hero.name "!" }

main : String
main =
  let e = f (W { hero = Ent { name = "z", hp = 1 }, turn = 2 })
  in String.append (copy e.name) (String.fromInt e.hp)
"#, "z!1") ]

/-- A linear field next to the updated one is carried over, not dropped. -/
def fieldUpdateLinear : String :=
  r#"shell module Fields exposing (main)

linear record S = { out : Console, log : String }

say : S -> S
say s = { s | log = String.append s.log "x" }

main : Console -> Console
main c =
  let (S { out, log }) = say (say (S { out = c, log = "l" }))
  in Console.print out &log
"#

/-- New values for `e : Ent` that must be refused: `(what, expected message, update)`. -/
def fieldUpdateRejected : List (String × String × String) :=
  [ ("the field is used twice", "use of moved value `e.name`", "{ e | name = String.append e.name e.name }")
  , ("the field is copied after it was taken", "cannot borrow moved value `e.name`", "{ e | name = String.append e.name (copy e.name) }")
  , ("a field that is not replaced is taken", "use of moved value `e.title`", "{ e | name = String.append e.title \"!\" }")
  , ("the whole record is used after a field was taken", "cannot borrow moved value `e`", "{ e | name = String.append e.name (show &e) }")
  , ("the whole record is taken", "use of moved value `e`", "{ e | name = eat e }")
  , ("a later update needs a field that was taken", "cannot borrow moved value `e.name`", "{ e | name = String.append e.name \"!\", title = copy e.name }")
  , ("a lambda takes a field that stays", "bind `let nameRef = &e.name` before the lambda",
      "{ e | tags = Array.map &e.tags (\\t -> String.append (copy t) (copy e.name)) }")
  , ("the field is still borrowed", "cannot move `e.name` while borrow `r` is still live",
      "\n  { e | name =\n      let r = &e.name\n          x = String.append e.name \"!\"\n      in String.append x (copy r) }")
  , ("the record is used afterwards", "cannot borrow moved value `e`",
      "\n  let g = { e | name = String.append e.name \"!\" }\n  in { g | hp = String.length &e.title }") ]

def fieldUpdateRejectedProgram (update : String) : String :=
  "core module Fields exposing (f)\n\nrecord Ent = { name : String, title : String, tags : Array String, hp : Int }\n\n" ++
  "show : &Ent -> String\nshow e = copy e.name\n\neat : Ent -> String\neat e = copy e.name\n\nf : Ent -> Ent\nf e = " ++ update ++ "\n"

/-- Proofs see the update as it is written, so the new form means the same as the one with `copy`. -/
def fieldUpdateProved : String :=
  "core module Fields exposing (Ent(..), swap)\n\nrecord Ent = { name : String, title : String, hp : Int }\n\n" ++
  "swap : Ent -> Ent\nswap e = { e | name = e.title, title = e.name }\n"

def fieldUpdateProof (newName : String) : String :=
  "proof Fields\n\ntheorem swaps : forall (e : Ent). (swap e).name = " ++ newName ++ " /\\ (swap e).title = e.name /\\ (swap e).hp = e.hp\n" ++
  "proof\n  induction e\n  case Ent (n : String) (t : String) (h : Int) =>\n    by simp [swap]\nqed\n"

/-- Updates of single vector components: directly, in nested records, several at once, and next to a field that is
    taken. The expected text is from a separate model. -/
def vecUpdates : String :=
  r#"core module Vecs exposing (main)

record Pos = { at : Vec2, label : String }

record Body = { pos : Vec3, vel : Vec3, tint : Vec4, name : String, hp : Int }

record World = { hero : Body, spot : Pos, turn : Int }

data Shape = Dot Vec2 | Line Vec2 Vec2

num : Float32 -> String
num x = String.fromFloat (Float32.toFloat x)

v2 : &Vec2 -> String
v2 v = String.join &[num v.x, num v.y] &","

v3 : &Vec3 -> String
v3 v = String.join &[num v.x, num v.y, num v.z] &","

v4 : &Vec4 -> String
v4 v = String.join &[num v.x, num v.y, num v.z, num v.w] &","

showPos : &Pos -> String
showPos p = String.concat &[v2 &p.at, "/", copy p.label]

showBody : &Body -> String
showBody b = String.concat &[v3 &b.pos, "/", v3 &b.vel, "/", v4 &b.tint, "/", copy b.name, String.fromInt b.hp]

right : Pos -> Pos
right p = { p | at.x = p.at.x + 1.0f32 }

swapXY : Vec2 -> Vec2
swapXY v = { v | x = v.y, y = v.x }

fall : Body -> Float32 -> Body
fall b dt = { b | vel.y = b.vel.y - 10.0f32 * dt, pos.y = b.pos.y + b.vel.y * dt }

every : Body -> Body
every b = { b | tint.w = b.tint.x, name = String.append b.name "!", tint.x = b.tint.y, hp = b.hp + 1, tint.y = b.tint.z, tint.z = b.tint.w }

deep : World -> World
deep w = { w | hero.pos.z = w.spot.at.x, spot.at.y = w.hero.pos.z, spot.label = String.append w.spot.label w.hero.name, hero.name = "gone", turn = w.turn * 2 }

-- The lambda needs only `vel`, not the whole record.
tagged : Body -> Array Int -> String
tagged b ns =
  let b = { b | name = String.join &(Array.map &ns (\n -> String.concat &[num b.vel.x, String.fromInt (copy n)])) &b.name, vel.x = b.vel.x + b.pos.x }
  in showBody &b

mixed : Shape -> Shape
mixed s = case s
  | Dot v -> Line ({ v | x = 0.0f32 }) ({ v | y = 0.0f32 })
  | Line a b -> Dot ({ a + b | y = a.y })

main : String
main =
  let p = right (Pos { at = Vec2.new 1.0f32 2.0f32, label = "p" })
      b = Body { pos = Vec3.new 1.0f32 2.0f32 3.0f32, vel = Vec3.new 4.0f32 5.0f32 6.0f32, tint = Vec4.new 0.25f32 0.5f32 0.75f32 1.5f32, name = "b", hp = 7 }
      b = every (fall b 0.5f32)
      bs = showBody &b
      b2 = copy b
      w = deep (World { hero = b, spot = p, turn = 4 })
      u = { swapXY (Vec2.new 8.0f32 9.0f32) | x = 3.5f32 }
      m = case mixed (Dot (Vec2.new 6.0f32 7.0f32))
        | Line a c -> String.join &[v2 &a, v2 &c] &"/"
        | Dot a -> v2 &a
      k = case mixed (Line (Vec2.new 6.0f32 7.0f32) (Vec2.new 1.0f32 1.0f32))
        | Line a c -> String.join &[v2 &a, v2 &c] &"/"
        | Dot a -> v2 &a
  in String.concat &[bs, " ", showBody &w.hero, " ", showPos &w.spot, " ", v2 &u, " ", m, " ", k, " ", tagged b2 [1, 2]]
"#

def vecUpdatesExpected : String :=
  "1.0,4.5,3.0/4.0,0.0,6.0/0.5,0.75,1.5,0.25/b!8 1.0,4.5,2.0/4.0,0.0,6.0/0.5,0.75,1.5,0.25/gone8 2.0,3.0/pb! 3.5,8.0 0.0,7.0/6.0,0.0 7.0,7.0 1.0,4.5,3.0/5.0,0.0,6.0/0.5,0.75,1.5,0.25/4.01b!4.028"

/-- Vector updates that must be refused: `(what, expected message, type of p, update)`. -/
def vecUpdateRejected : List (String × String × String × String) :=
  [ ("no such component", "`Vec2` has no field `z`", "Pos", "{ p | at.z = 1.0f32 }")
  , ("wrong number type", "expected `Float32`, got `Float`", "Pos", "{ p | at.x = 1.0 }")
  , ("a component and its vector", "overlapping record update path `at`", "Pos", "{ p | at.x = 1.0f32, at = Vec2.new 0.0f32 0.0f32 }")
  , ("a component twice", "duplicate field update path `y`", "Vec2", "{ p | x = 0.0f32, y = 1.0f32, y = 2.0f32 }")
  , ("part of a component", "cannot access field `.y` on non-record type `Float32`", "Pos", "{ p | at.x.y = 1.0f32 }")
  , ("a borrowed vector", "cannot update a borrowed record", "&Vec2", "{ p | x = 1.0f32 }")
  , ("a vector behind a borrow", "cannot update field `x` through a read-only borrow", "Ref 'a", "{ p | far.x = 1.0f32 }")
  , ("the record is used afterwards", "cannot borrow moved value `p`", "Pos", "let q = { p | at.x = 1.0f32 } in { q | at.y = p.at.y }") ]

def vecUpdateRejectedProgram (ty update : String) : String :=
  "core module Vecs exposing (f)\n\nrecord Pos = { at : Vec2, label : String }\n\nrecord Ref 'a = { far : &'a Vec2, n : Int }\n\n" ++
  s!"f : {ty} -> {if ty.startsWith "&" then "Vec2" else ty}\nf p = {update}\n"

/-- Proofs treat a vector as a record of its components. -/
def vecUpdateProved : String :=
  "core module Vecs exposing (Pos(..), setY)\n\nrecord Pos = { at : Vec3, n : Int }\n\nsetY : Pos -> Float32 -> Pos\nsetY p v = { p | at.y = v }\n"

def vecUpdateProof (y : String) : String :=
  s!"proof Vecs\n\ntheorem sets : forall (p : Pos) (v : Float32). (setY p v).at = Vec3.new p.at.x {y} p.at.z /\\ (setY p v).n = p.n\n" ++
  "proof\n  induction p\n  case Pos (at : Vec3) (n : Int) =>\n    induction at\n    case Vec3 (x : Float32) (y : Float32) (z : Float32) =>\n" ++
  "      by auto [setY]\nqed\n"

end Xylem.Tests
