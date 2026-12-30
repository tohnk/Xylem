/-!
Record updates that use up the field they replace, such as `{ e | name = String.append e.name "!" }`, checked by
`testRecordUpdateSuite`.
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
branch e = { e | name = case e.hp > 3 of
  True -> String.append e.name "+"
  False -> "none" }

matched : Ent -> Ent
matched e = { e | name = case Array.pop e.tags of
  (_, Just t) -> t
  (_, Nothing) -> e.name, tags = [] }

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

end Xylem.Tests
