import Xylem.Core.HolKernel

/-! Proof-producing UTF-8 range conversions for `grind`. Never infer a
    boundary from an integer bound alone. The only interior witnesses are
    explicit assumptions, a complete byte match, an ASCII byte or a character read. -/
namespace Xylem.Core.HolStrings

private def parts : Nat -> Thm -> Except String (List Thm)
  | fuel+1, th => do
    match th.concl with
    | .and .. => return (<- parts fuel (<- Thm.conjLeft th)) ++ (<- parts fuel (<- Thm.conjRight th))
    | .not (.not p) => parts fuel (<- cutThm th (<- Thm.arithDecide [th.concl] p))
    | _ => return [th]
  | _, th => pure [th]

/-- Recognize a pointwise match. The kernel independently demands the full
    interval guard and both reads. Normalize `0 + j` in prefix statements. -/
private def byteHit (ctx : List HolTerm) (th : Thm) : Except String Thm := do
  let .forall v .int (.imp _ (.eq (.app (.app (.const "String.byteAt" _) h) idx)
      (.app (.app (.const "String.byteAt" _) s) _))) := th.concl | throw "not a byte match"
  let i := match idx with | .add off _ => off | _ => HolTerm.intLit 0
  let endPos := HolTerm.add i (.strLen s)
  let k := if i matches .intLit 0 then HolTerm.strLen s
    else if (Thm.arithDecide ctx (.eq endPos (.strLen h))).toOption.isSome then .strLen h else endPos
  let hit <- Thm.strMatch h s i k
  let some agree := hit.hyps.getLast? | throw "missing pointwise premise"
  let proof <- if alphaEq 256 agree th.concl then pure th else do
    let .forall name _ body := agree | throw "expected a universal premise"
    let w := freshAvoid v ((agree :: th.concl :: th.hyps).flatMap (freeVarNames 256))
    let j := HolTerm.var w .int
    let instanceTh <- Thm.forallElim j th
    let target <- substTermChecked 256 name j body
    let eq <- Thm.arithDecide [] (.eq j (.add (.intLit 0) j))
    Thm.forallIntro w .int (<- Thm.eqMp (<- Thm.rewriteTerm eq instanceTh.concl target) instanceTh)
  cutThm proof (<- dischargeExtraHyps (agree :: ctx) hit)

private def hits (thy : HolTheory) (ctx : List HolTerm) (inputFacts : List Thm) : List Thm :=
  inputFacts.flatMap fun th => Id.run do
    let result := match th.concl with
      | .eq (.app (.app (.const "StrSlice.charAt" _) s) i) (.ctorApp "Maybe" "Just" [c] _) => do
        cutThm th (<- Thm.strCharHit thy s i c)
      | .eq (.app (.app (.const "String.byteAt" _) s) i) (.app (.const "Byte.lit" _) (.intLit n)) => do
        dischargeExtraHyps ctx (<- Thm.strAscii s i n)
      | _ => byteHit ctx th
    return ((result >>= parts 8).toOption).getD []

private structure Range where
  source : HolTerm
  lo : HolTerm
  hi : HolTerm
  value : Thm  -- slice source lo hi = value

private def asRange (facts : List Thm) (t : HolTerm) : Option Range := do
  let read : HolTerm -> Thm -> Option Range := fun part th => do
    let .app (.app (.app (.const "String.slice" _) s) i) j := part | none
    return ⟨s, i, j, th⟩
  if let some r := read t (<- (Thm.refl t).toOption) then return r
  for th in facts do
    if let .eq l r := th.concl then
      if alphaEq 256 r t then
        if let some x := read l th then return x
  none

/-- Reuse a boundary at an arithmetically equal offset, e.g. the end
    of a literal separator at `i + length "/"` when slicing at `i + 1`.
    An equality of offsets alone is *not* a boundary witness. -/
private def dischargeRange (ctx : List HolTerm) (th : Thm) : Except String Thm := do
  let mut proof := th
  for p in th.hyps do
    let .app (.app (.const "String.isBoundary" _) s) i := p | continue
    if ctx.any (alphaEq 256 p) then continue
    for h in ctx do
      let .app (.app (.const "String.isBoundary" _) t) j := h | continue
      unless alphaEq 256 s t do continue
      let .ok eq := Thm.arithDecide ctx (.eq j i) | continue
      proof <- cutThm (<- Thm.eqMp (<- Thm.rewriteTerm eq h p) (<- Thm.assume h)) proof
      break
  dischargeExtraHyps ctx proof

/-- Reassemble two neighboring ranges. A matched needle can stand in for
    either range without rewriting occurrences inside its own length. -/
private def merge (ctx : List HolTerm) (facts : List Thm) (a b : HolTerm) : Except String Thm := do
  let some x := asRange facts a | throw "not a range"
  let some y := asRange facts b | throw "not a range"
  unless alphaEq 256 x.source y.source do throw "different sources"
  -- A literal separator is often skipped using its known byte width.
  -- Match the endpoints by a checked equality, not by syntax alone.
  let right := HolTerm.strPart x.source x.hi y.hi
  let yProof <- if alphaEq 256 x.hi y.lo then pure y.value else do
    let same <- Thm.arithDecide ctx (.eq x.hi y.lo)
    Thm.trans (<- Thm.rewriteTerm same right (.strPart y.source y.lo y.hi)) y.value
  let joined <- dischargeRange ctx (<- Thm.strAdjacent x.source x.lo x.hi y.hi)
  let pair := HolTerm.strAppend (.strPart x.source x.lo x.hi) b
  let .eq target _ := joined.concl | throw "expected adjacent ranges"
  let l <- Thm.rewriteTerm (<- Thm.sym x.value) (.strAppend a b) pair
  let r <- Thm.rewriteTerm (<- Thm.sym yProof) pair target
  Thm.trans (<- Thm.trans l r) joined

private def conversion (thy : HolTheory) (ctx : List HolTerm) (facts : List Thm) (t : HolTerm) : Except String Thm := do
  match t with
  | .app (.app (.const "String.byteAt" _) (.strLit s)) (.intLit i) => Thm.strLitByte s i
  | .app (.app (.const "String.byteAt" _) s) k@(.add i (.intLit 0)) =>
    Thm.rewriteTerm (<- Thm.arithDecide [] (.eq k i)) t (.strByte s i)
  | .app (.const "String.length" _) (.app (.app (.app (.const "String.slice" _) s) i) j) =>
    let len <- dischargeRange ctx (<- Thm.strPartLen s i j)
    if i matches .intLit 0 then return <- Thm.trans len (<- Thm.arithDecide [] (.eq (.sub j i) j))
    return len
  | .app (.app (.const "String.byteAt" _) (.app (.app (.app (.const "String.slice" _) s) i) j)) k =>
    let read <- dischargeRange ctx (<- Thm.strPartByte s i j k)
    if i matches .intLit 0 then
      let eq <- Thm.arithDecide [] (.eq (.add i k) k)
      return <- Thm.trans read (<- Thm.rewriteTerm eq (.strByte s (.add i k)) (.strByte s k))
    return read
  | .app (.app (.app (.const "StrSlice.trySub" _) s) i) j =>
    dischargeRange ctx (<- Thm.strTrySub thy s i j)
  | .app (.app (.app (.const "String.slice" _) s) i) j =>
    if i matches .intLit 0 then
      if alphaEq 256 j (.strLen s) then return <- Thm.strFull s
    let eq <- Thm.arithDecide ctx (.eq j i)
    let point <- dischargeRange ctx (<- Thm.strPoint s i)
    Thm.trans (<- Thm.rewriteTerm eq t (.strPart s i i)) point
  | .app (.app (.const "String.append" _) a) b =>
    if a matches .strLit "" then return <- Thm.strEmpty b true
    if b matches .strLit "" then return <- Thm.strEmpty a false
    if let .app (.app (.const "String.append" _) x) y := b then return <- Thm.strAssoc a x y
    if let .app (.app (.const "String.append" _) x) y := a then
      let joined <- merge ctx facts y b
      let .eq _ segment := joined.concl | throw "expected a joined range"
      let liftEq <- Thm.rewriteTerm joined (.strAppend x (.strAppend y b)) (.strAppend x segment)
      return <- Thm.trans (<- Thm.sym (<- Thm.strAssoc x y b)) liftEq
    merge ctx facts a b
  | .ite (.le (.app (.const "Char.toInt" _) c) (.intLit 127)) _ _ =>
    let width <- Thm.strCharWidth c
    let .eq formula _ := width.concl | throw "expected a width equation"
    unless alphaEq 256 formula t do throw "not a UTF-8 width test"
    return width
  | _ => throw "not a string operation"

def relevant : HolTerm -> Bool
  | .strLit _ => true
  | .const n _ => ["String.slice", "StrSlice.trySub", "String.isBoundary", "String.append",
      "String.pushChar", "StrSlice.charAt", "Char.toInt"].contains n
  | _ => false

/-- Return only derived facts and rewrites. All branch assumptions which
    support them are retained; callers cut the facts out of the result. -/
def derive (thy : HolTheory) (hyps terms : List HolTerm) : List Thm × List Thm := Id.run do
  let inputFacts := hyps.flatMap fun p => ((Thm.assume p >>= parts 16).toOption).getD []
  let ctx := (inputFacts.map (·.concl)).filter fun p => !(p matches .forall ..)
  let sizes := terms.filterMap fun t => do
    let .app (.const "String.length" _) (.app (.app (.const "String.pushChar" _) (.strLit "")) c) := t | none
    let width <- (Thm.strCharWidth c).toOption
    let .eq formula _ := width.concl | none
    let bounds (w : HolTerm) := HolTerm.and (.lt (.intLit 0) w) (.le w (.intLit 4))
    let small <- (Thm.arithDecide [] (bounds formula)).toOption
    let eq <- (Thm.rewriteTerm width (bounds formula) (bounds t)).toOption
    (Thm.eqMp eq small).toOption
  -- Retain literal sizes as equations: a quantified byte agreement must
  -- keep its length expression intact until `strMatch` has consumed it.
  let lits := (hyps.foldl (fun ts h => collectSubterms 32 h ts) terms).filterMap fun t => do
    let .strLit s := t | none
    return Thm.strLitLen s
  let matched := lits ++ hits thy (lits.map (·.concl) ++ ctx) inputFacts ++ sizes
  let sources := terms.filterMap fun t => match t with
    | .app (.const "String.slice" _) s | .app (.const "StrSlice.trySub" _) s
    | .app (.const "String.isBoundary" _) s => some s
    | _ => none
  let ends := sources.flatMap fun s => [true, false].filterMap fun last => (Thm.strEndpoint s last).toOption
  let all := inputFacts ++ matched ++ ends
  let facts := all.foldl (fun (acc : List Thm) th =>
    if hyps.any (alphaEq 256 th.concl) || acc.any (fun t => alphaEq 256 th.concl t.concl) then acc
    else acc ++ [th]) []
  let ext := ctx ++ (matched ++ ends).map (·.concl)
  let rw := terms.filterMap fun t => (conversion thy ext all t).toOption
  return (facts, rw)

end Xylem.Core.HolStrings
