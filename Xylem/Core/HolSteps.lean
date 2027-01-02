import Xylem.Core.HolStrings

namespace Xylem.Core

/-! The induction and sequence path of `grind`. Take one program step, then
    reason about that step, rather than repeatedly inlining a recursive call
    inside an undecided branch. This module has no access to `Thm.mk`. -/

/-- Collect all constant names referenced in `t` (fail-closed: returns `fallback` at fuel 0). -/
def termConstRefsChecked (fallback : List String) (fuel : Nat) (t : HolTerm) : List String :=
  match fuel with
  | 0 => fallback
  | fuel' + 1 =>
    match t with
    | .const n _ => [n]
    | .app f a => termConstRefsChecked fallback fuel' f ++ termConstRefsChecked fallback fuel' a
    | .lam _ _ b | .forall _ _ b | .exists _ _ b | .not b | .neg b =>
      termConstRefsChecked fallback fuel' b
    | .eq l r | .and l r | .or l r | .imp l r
    | .add l r | .sub l r | .mul l r | .ediv l r | .emod l r
    | .lt l r | .le l r =>
      termConstRefsChecked fallback fuel' l ++ termConstRefsChecked fallback fuel' r
    | .ite c t1 t2 =>
      termConstRefsChecked fallback fuel' c ++ termConstRefsChecked fallback fuel' t1
        ++ termConstRefsChecked fallback fuel' t2
    | .ctorApp _ _ es _ =>
      es.foldl (fun acc e => acc ++ termConstRefsChecked fallback fuel' e) []
    | .matchCtor s _ brs _ =>
      brs.foldl (fun acc (_, _, b) => acc ++ termConstRefsChecked fallback fuel' b)
        (termConstRefsChecked fallback fuel' s)
    | .var _ _ | .intLit _ | .boolLit _ | .charLit _ | .strLit _ | .floatLit _ _ => []

namespace HolSteps

/-- A strong IH often reads `∀ k. smaller k → ∀ acc. valid k acc → ...`.
    Look through *alternating* binders and guards to find the trigger. -/
def conclusion : Nat -> HolTerm -> List (String × HolTy) × HolTerm
  | n+1, .forall v t p => let (vs, q) := conclusion n p; ((v, t) :: vs, q)
  | n+1, .imp _ p => conclusion n p
  | _, p => ([], p)

/-- Elimination can lose a disequality when it eliminates one of its variables.
    Prove integer equality by antisymmetry instead, using only arithmetic and cut. -/
private def antisymm (ctx : List HolTerm) (l r : HolTerm) : Except String Thm := do
  let lp <- Thm.arithDecide ctx (.le l r)
  let rp <- Thm.arithDecide ctx (.le r l)
  cutDerivedThms [lp, rp] (<- Thm.arithDecide [lp.concl, rp.concl] (.eq l r))

/-- Congruence lifts arithmetic equalities (e.g. `i = j` at the push point)
    through arbitrary functions, including `Array.get` and user callbacks. -/
private def congr (ctx : List HolTerm) : Nat -> HolTerm -> HolTerm -> Except String Thm
  | 0, _, _ => .error "grind: congruence depth exceeded"
  | n+1, l, r => do
    if alphaEq 1024 l r then return <- Thm.refl l
    if let .ok h := Thm.arithDecide ctx (.eq l r) then return h
    if l matches .boolLit _ then return <- Thm.sym (<- Thm.arithDecide ctx (.eq r l))
    if holTermTy? 128 l == some .int then
      if let .ok h := antisymm ctx l r then return h
    if (l matches .app ..) || (r matches .app ..) then
      if let .ok h := Thm.bitEq l r >>= dischargeExtraHyps ctx then return h
    -- Byte extraction is often (f i / d) % 256. Arithmetic alone sees
    -- f i and f j as unrelated atoms, even when it proves i = j.
    match l, r with
    | .ediv x d, .ediv y e | .emod x d, .emod y e =>
      if alphaEq 256 d e then return <- Thm.rewriteTerm (<- congr ctx n x y) l r
    | _, _ => pure ()
    -- Lift equalities through the payload of e.g. `Just` or `Ok`.
    if let .ctorApp _ _ [x] _ := l then
      if let .ctorApp _ _ [y] _ := r then return <- Thm.rewriteTerm (<- congr ctx n x y) l r
    let .app f x := l | throw "grind: not an application"
    let .app g y := r | throw "grind: not an application"
    let h1 <- Thm.rewriteTerm (<- congr ctx n f g) l (.app g x)
    let h2 <- Thm.rewriteTerm (<- congr ctx n x y) (.app g x) r
    Thm.trans h1 h2

private def proveGuard (hyps : List HolTerm) (eqs : List Thm) (p : HolTerm) : Except String Thm := do
  if hyps.any (alphaEq 1024 p) then return <- Thm.assume p
  let ctx := hyps.filter fun h => !(h matches .forall ..)
  if let .ok h := Thm.arithDecide ctx p then return h
  if let .app (.app (.const "String.isBoundary" _) s) i := p then
    if i matches .intLit 0 then return <- Thm.strEndpoint s false
    if alphaEq 256 i (.strLen s) then return <- Thm.strEndpoint s true
  if let .and a b := p then
    return <- Thm.conjIntro (<- proveGuard hyps eqs a) (<- proveGuard hyps eqs b)
  -- The observation may have come from an equivalent but differently
  -- indexed call (e.g. searching n positions rather than n - 0).
  if let .eq call@(.app ..) value@(.ctorApp ..) := p then
    for h in ctx do
      let .eq old@(.app ..) result := h | continue
      if !alphaEq 256 result value then continue
      if let .ok link := congr ctx 32 call old then return <- Thm.trans link (<- Thm.assume h)
  if !eqs.isEmpty then
    if let .ok h := Thm.arithDecide (ctx ++ eqs.map (·.concl)) p then
      return <- cutDerivedThms eqs h
  let (p', rw) <- rewriteTermWithThms 32 ctx eqs false p
  let (q, red) <- reduceArrayWithProof 32 ctx p'
  Thm.eqMp (<- Thm.sym (<- Thm.trans rw red)) (<- Thm.arithDecide ctx q)

/-- Matching is only a hint. Replay each elimination, in the original order,
    including guards on the smaller index and any *new* accumulator. -/
private def specialize (prove : HolTerm -> Except String Thm) (args : List HolTerm) :
    Nat -> Thm -> Except String Thm
  | 0, _ => .error "grind: quantifier depth exceeded"
  | n+1, th => do
    match th.concl with
    | .forall _ _ _ =>
      let x :: rest := args | throw "grind: missing argument"
      specialize prove rest n (<- Thm.forallElim x th)
    | .imp p _ => specialize prove args n (<- Thm.mp th (<- prove p))
    | _ => return th

private def trigger : HolTerm -> HolTerm
  -- A result record can expose all its numeric fields together. Match
  -- the producer, not just the first projection: the caller might only
  -- need (normalize v).z.
  | .and (.le _ (.matchCtor call@(.app ..) ..)) _
  | .and (.app (.const "Float.isFinite" _) (.matchCtor call@(.app ..) ..)) _
  | .and (.app (.const "Float32.isFinite" _) (.matchCtor call@(.app ..) ..)) _ => call
  -- On specialization both the endpoint and the bounded term may be
  -- applications. Keep matching the middle of a two-sided float range.
  | .and (.app (.app (.const "Float.le" _) _) r) (.app (.app (.const "Float.le" _) _) _)
  | .and (.app (.app (.const "Float32.le" _) _) r) (.app (.app (.const "Float32.le" _) _) _) => r
  | .app (.const "Float.isFinite" _) x | .app (.const "Float32.isFinite" _) x => x
  | .and p _ => trigger p
  | .le l r | .lt l r => if l matches .app .. then l else r
  | .app (.app (.const "Float.le" _) l) r | .app (.app (.const "Float32.le" _) l) r =>
    if l matches .app .. then l else r
  -- For absence characterizations match the recursive call, then rewrite
  -- the entire negated observation with the specialized equivalence.
  | .eq (.not call@(.app ..)) _ => call
  | .eq l _ => l
  | t => t

-- A sum can relate several recursive calls; matching just one of them
-- would leave the other accumulators uninstantiated.
private def canTrigger : HolTerm -> Bool
  -- Rewrite a record field on a computed result before splitting the
  -- record into unknown fields. matchHolTerm checks the entire projection.
  | .matchCtor (.app ..) _ [(_, _, .var ..)] _ => true
  | .app .. | .add .. | .sub .. | .eq (.app ..) (.ctorApp ..) => true
  | _ => false

/-- Match a polymorphic library lemma at the client's argument types. A
    local rule (in particular an IH) must retain its original hypotheses. -/
private def atTypes (rule : Thm) (pat t : HolTerm) : Option Thm := do
  if !rule.hyps.isEmpty then return rule
  let types <- matchTermTypes 64 [] pat t
  if types.isEmpty then return rule
  (Thm.typeInst types rule).toOption

private def instanceAt (thy : HolTheory) (ctx : List HolTerm) (facts rules : List Thm) (rule : Thm) (t : HolTerm) : Option Thm := do
  let (_, body) := conclusion 24 rule.concl
  let pat := trigger body
  guard (canTrigger pat)
  let typed <- atTypes rule pat t
  let (vars, goal) := conclusion 24 typed.concl
  let env <- matchHolTerm 64 vars (trigger goal) t []
  -- A transition law can name outputs (e.g. the next model and command)
  -- only in a premise. Complete the substitution from one observed result,
  -- never guessing values. `specialize` still proves every premise below.
  let env <- if env.length == vars.length then some env else do
    let (ps, _) := peelImps 8 (peelForalls 24 typed.concl).2
    ps.findSome? fun p => do
      guard (p matches .eq (.app ..) (.ctorApp ..))
      ctx.findSome? fun obs => do
        let args <- matchHolTerm 64 vars p obs env
        guard (args.length == vars.length)
        return args
  -- Earlier substitutions may freshen later binders, so remember positions.
  let args <- vars.mapM (fun (v, _) => env.lookup v)
  -- A higher-order rule may ask for the *whole* law about the
  -- supplied function, rather than a single pointwise instance.
  let prove (p : HolTerm) := do
    if p matches .forall .. then
      if let some th := rules.find? (fun h => alphaEq 1024 p h.concl) then return th
    if p matches .not .. then
      -- A proved postcondition may be exactly the guard of another rule.
      for h in rules do
        let (bs, pat) := conclusion 24 h.concl
        let some subst := matchHolTerm 64 bs pat p [] | continue
        let some args := bs.mapM (fun (v, _) => subst.lookup v) | continue
        if let .ok pr := specialize (proveGuard ctx facts) args 24 h then
          if alphaEq 256 pr.concl p then return pr
    -- Instantiating a record argument with a constructor can introduce
    -- fresh matches into the guard, e.g. finite ((Vec3 x y z).x).
    if (collectSubterms 32 p []).any (· matches .matchCtor (.ctorApp ..) ..) then
      let (q, step) <- reduceTermWithProof 32 thy p
      if !alphaEq 256 p q then return <- Thm.eqMp (<- Thm.sym step) (<- proveGuard ctx facts q)
    proveGuard ctx facts p
  let result <- (specialize prove args 24 typed).toOption
  guard (alphaEq 1024 (trigger result.concl) t)
  if result.concl matches .le .. | .lt .. then
    let (_, red) <- (reduceArrayWithProof 48 ctx result.concl).toOption
    return <- (Thm.eqMp red result).toOption
  return result

/-- Inner calls first: for `get (map (map xs f) g) j`, a size theorem on the
    inner map can justify a read of the outer map. Include the lengths needed
    for those reads even if the goal itself mentions only `get`. -/
private def instances (thy : HolTheory) (ctx : List HolTerm) (rules : List Thm) (goal : HolTerm) : List Thm :=
  let terms := collectSubterms 48 goal []
  let lengths := (ctx.foldl (fun ts h => collectSubterms 32 h ts) terms).filterMap fun t => do
    guard (t matches .app ..)
    match <- holTermTy? 128 t with
    | .array et => return HolTerm.arrLen et t
    | .string => return HolTerm.strLen t
    | _ => none
  (lengths ++ terms).foldl (fun facts t =>
    if !canTrigger t then facts else
    rules.foldl (fun acc rule =>
      if acc.length >= 32 then acc else
      match instanceAt thy ctx acc rules rule t with
      | some th => if acc.any (fun h => alphaEq 256 h.concl th.concl) then acc else acc ++ [th]
      | none => acc) facts) []

private def close (ctx : List HolTerm) (g : HolTerm) : Except String Thm := do
  if let .eq l r := g then return <- congr ctx 32 l r
  -- The same array cell may be written with different cursor arithmetic
  -- in a guarded invariant, e.g. dst[j + (k - i)] at k = i.
  if let .app (.const name _) _ := g then
    if (name == "Float.isFinite" || name == "Float32.isFinite") &&
        (termConstRefsChecked [] 32 g).contains "Array.get" then
      for p in ctx do
        let .app (.const pred _) _ := p | continue
        if name != pred then continue
        if let .ok eq := congr ctx 24 p g then return <- Thm.eqMp eq (<- Thm.assume p)
  if let .app (.app (.const "String.isBoundary" _) s) i := g then
    for h in ctx do
      let .app (.app (.const "String.isBoundary" _) r) j := h | continue
      if !alphaEq 256 s r then continue
      if let .ok eq := congr ctx 16 j i then return <- Thm.eqMp (<- Thm.rewriteTerm eq h g) (<- Thm.assume h)
  Thm.arithDecide ctx g

private def pop? (t : HolTerm) : Option (HolTy × HolTerm) := do
  let .app (.const "Array.pop" (.arrow (.array et) _)) a := t | none
  return (et, a)

private abbrev Conversion := HolTerm -> Except String (HolTerm × Thm)

/-- When `j < length (f xs)` guards a read of `f xs`, the same step must
    reach both occurrences. Retain a proof of every changed assumption and
    cut it away on return. Never unfold inside a quantified IH. -/
private def transport (hyps : List HolTerm) (conv : Conversion) (g : HolTerm) (eq : Thm)
    (k : List HolTerm -> HolTerm -> Except String Thm) : Except String Thm := do
  let facts := hyps.filterMap fun p => do
    guard (!(p matches .forall ..))
    let (q, pq) <- (conv p).toOption
    guard (!alphaEq 1024 p q)
    let hp <- (Thm.assume p).toOption
    -- A summary can expose a primitive bound, e.g. length (swap xs i j),
    -- only in a hypothesis. Normalize it even if the goal is already reduced.
    let (_, qr) <- (reduceArrayWithProof 48 hyps q).toOption
    return (p, <- (Thm.eqMp (<- (Thm.trans pq qr).toOption) hp).toOption)
  let ctx := hyps.map fun p => match facts.find? (fun (a, _) => alphaEq 1024 p a) with
    | some (_, th) => th.concl
    | none => p
  let sub <- cutDerivedThms (facts.map Prod.snd) (<- k ctx g)
  Thm.eqMp (<- Thm.sym eq) sub

/-- Contract forwarding lambdas, including curried callbacks. `funExt`
    checks that the parameter does not occur free in the remaining head. -/
private def eta? : Nat -> HolTerm -> Option Thm
  | n+1, .lam v ty body => do
    let h <- (Thm.beta v ty body (.var v ty)).toOption
    let point <- match eta? n body with
      | some inner => (Thm.trans h inner).toOption
      | none => some h
    (Thm.funExt (<- (Thm.forallIntro v ty point).toOption)).toOption
  | _, _ => none

private def reduce (thy : HolTheory) (ctx : List HolTerm) : Conversion := fun t => do
  let (a, ha) <- reduceDecidableIteWithProof 48 ctx t
  let (b, hb) <- reduceTermWithProof 48 thy a
  let (c, hc) <- reduceArrayWithProof 48 ctx b
  let h <- Thm.trans (<- Thm.trans ha hb) hc
  let etas := (collectSubterms 48 c []).filterMap (eta? 16)
  if etas.isEmpty then return (c, h)
  let (d, hd) <- rewriteTermWithThms 48 ctx etas false c
  return (d, <- Thm.trans h hd)

/-- Apply a rule to the whole proposition, rather than rewriting a subterm.
    In particular, re-establish quantified invariants on the new state of a
    recursive call. The matching phase cannot add facts to the proof. -/
private def applyRule (hyps : List HolTerm) (facts : List Thm) (rule : Thm) (goal : HolTerm)
    (prove : HolTerm -> Except String Thm) : Except String Thm := do
  let some rule := atTypes rule (conclusion 24 rule.concl).2 goal | throw "no match"
  let (vars, pat) := conclusion 24 rule.concl
  let some env := matchHolTerm 64 vars pat goal [] | throw "no match"
  let args <- vars.mapM fun (name, ty) => do
    if let some arg := env.lookup name then return arg
    -- A generalized invariant can have a fixed parameter used only in its premises.
    if hyps.any (fun h => (freeVarNames 128 h).contains name) then return .var name ty
    throw "unbound parameter"
  let check (p : HolTerm) := do
    if let .ok th := proveGuard hyps facts p then return th
    if p matches .forall .. | .not .. then return <- prove p
    -- A strict comparison with itself is ruled out by asymmetry.
    if alphaEq 128 (.not p) goal then return <- Thm.assume p
    if rule.hyps.isEmpty && (p matches .and ..) &&
        (Thm.arithDecide (hyps.filter fun h => !(h matches .forall ..)) (.not p)).toOption.isNone then
      return <- Thm.assume p
    throw s!"missing guard {p.render}"
  let h <- specialize check args 24 rule
  unless alphaEq 1024 h.concl goal do throw "different conclusion"
  if let .not p := goal then
    if h.hyps.any (alphaEq 128 p) then
      let imp <- Thm.impIntro p h
      return <- cutThm imp (<- Thm.arithDecide [imp.concl] goal)
  return h

/-- A transitive rule has one parameter missing from the conclusion.
    Try intermediate values present in the branch, not arbitrary terms of
    the type. Require proofs of *both* edges; never infer an order law. -/
private def viaIntermediate (hyps : List HolTerm) (rules : List Thm) (goal : HolTerm) : Option Thm := do
  let ctx := hyps.filter fun h => !(h matches .forall ..)
  let prove (p : HolTerm) : Except String Thm := do
    if let .ok h := Thm.arithDecide ctx p then return h
    for rule in rules do
      let (vars, pat) := conclusion 16 rule.concl
      if let some env := matchHolTerm 64 vars pat p [] then
        if let some args := vars.mapM (fun (v, _) => env.lookup v) then
          if let .ok h := specialize (Thm.arithDecide ctx) args 16 rule then return h
    throw "missing edge"
  for rule in rules do
    let (vars, body) := peelForalls 16 rule.concl
    let .imp _ (.imp _ pat) := body | continue
    let some env := matchHolTerm 64 vars pat goal [] | continue
    let [(w, ty)] := vars.filter fun (v, _) => (env.lookup v).isNone | continue
    let terms := ctx.foldl (fun ts t => collectSubterms 32 t ts) []
    for t in terms do
      if holTermTy? 128 t != some ty || env.any (fun (_, e) => alphaEq 128 e t) then continue
      let some args := vars.mapM (fun (v, _) => ((w, t) :: env).lookup v) | continue
      if let .ok h := specialize prove args 16 rule then
        if alphaEq 1024 h.concl goal then return h
  none

private def strictBounds (ctx : List HolTerm) : List Thm := ctx.filterMap fun p => do
  let .not (.eq i j) := p | none
  guard (holTermTy? 128 i == some .int)
  let le <- (Thm.arithDecide ctx (.le i j)).toOption
  let lt <- (Thm.arithDecide [le.concl, p] (.lt i j)).toOption
  (cutThm le lt).toOption

-- A branch may compare a concrete element while the invariant mentions
-- an arbitrary index. Replace the latter only after proving equality.
private def readAliases (ctx : List HolTerm) (goal : HolTerm) : List Thm := Id.run do
  let mut result := []
  let bs := strictBounds ctx
  let candidates := ctx.foldl (fun ts h => collectSubterms 32 h ts) []
  for t in collectSubterms 32 goal [] do
    let .app f@(.app (.const "Array.get" _) _) k@(.var _ .int) := t | continue
    for x in candidates do
      let .app g i := x | continue
      if !alphaEq 128 f g then continue
      if alphaEq 128 i k then break
      if let .ok eq := antisymm (bs.map (·.concl) ++ ctx) k i >>= cutDerivedThms bs then
        if let .ok h := Thm.rewriteTerm eq t x then
          result := h :: result
          break
  return result

private def readSplit? (ctx : List HolTerm) (goal : HolTerm) : Option HolTerm := do
  let candidates := ctx.foldl (fun ts h => collectSubterms 32 h ts) []
  let reads := collectSubterms 32 goal []
  for x in candidates.reverse do
    let .app g i := x | continue
    for t in reads do
      let .app f@(.app (.const "Array.get" _) _) k@(.var _ .int) := t | continue
      if !alphaEq 128 f g || alphaEq 128 i k then continue
      let cond := HolTerm.eq k i
      if (Thm.arithDecide ctx (.not cond)).toOption.isNone && (antisymm ctx k i).toOption.isNone then
        return cond
  none

/-- Split a conjunction in the assumptions, with a derivation for each part. -/
private def conjuncts : Nat -> Thm -> Except String (List Thm)
  | n+1, th => do
    if th.concl matches .and .. then
      return (<- conjuncts n (<- Thm.conjLeft th)) ++ (<- conjuncts n (<- Thm.conjRight th))
    return [th]
  | _, th => pure [th]

-- A positive and a negative observation of the same predicate separate
-- their indices. This also works when the predicate itself is quantified.
private def separate (pos neg i j : HolTerm) : Except String Thm := do
  let e := HolTerm.eq i j
  let eq <- Thm.rewriteTerm (<- Thm.assume e) pos neg
  let hit <- Thm.eqMp eq (<- Thm.assume pos)
  let absurd <- cutThm hit (<- Thm.arithDecide [neg, .not neg] (.boolLit false))
  let imp <- Thm.impIntro e absurd
  cutThm imp (<- Thm.arithDecide [imp.concl] (.not e))

/-- If `read i ≠ x` but `read j = x`, use `i ≠ j` to tighten the
    induction interval. `separate` checks the entire predicate rewrite. -/
private def readDifferences (ctx : List HolTerm) : List Thm := Id.run do
  let mut facts := []
  for h in ctx do
    let .not q@(.eq (.app f i) _) := h | continue
    if holTermTy? 128 i != some .int then continue
    for p in ctx do
      let .eq (.app g j) _ := p | continue
      if !alphaEq 128 f g || alphaEq 128 i j then continue
      if let .ok ne := separate p q j i then
        if !ctx.any (alphaEq 256 ne.concl) then facts := ne :: facts
  return facts

/-- Use a guarded equation at an arithmetically equal index. -/
private def align (ctx : List HolTerm) (th : Thm) (target : HolTerm) : Except String Thm := do
  let .imp premise (.eq a b) := th.concl | throw "not a guarded equation"
  let .eq x y := target | throw "not an equation"
  unless alphaEq 128 x a || alphaEq 128 b y do throw "no shared side"
  let l <- congr (premise :: ctx) 16 x a
  let r <- congr (premise :: ctx) 16 b y
  let h <- Thm.mp th (<- Thm.assume premise)
  Thm.impIntro premise (<- Thm.trans (<- Thm.trans l h) r)

/-- A guarded universal over a singleton is just its value at that
    point. Prove both membership and uniqueness, even for symbolic bounds. -/
private def singleton (ctx : List HolTerm) (p : HolTerm) : Except String Thm := do
  let .forall v .int (.imp (.and (.le lo (.var _ _)) (.lt ..)) _) := p | throw "not an interval"
  let h <- Thm.forallElim lo (<- Thm.assume p)
  let .imp mem point := h.concl | throw "not guarded"
  let fwd <- Thm.impIntro p (<- Thm.mp h (<- Thm.arithDecide ctx mem))
  let w := freshAvoid v ((p :: ctx).flatMap (freeVarNames 256))
  let i := HolTerm.var w .int
  let .imp bounds body := (<- Thm.forallElim i (<- Thm.assume p)).concl | throw "not guarded"
  let only <- Thm.arithDecide (bounds :: ctx) (.eq lo i)
  let back <- Thm.eqMp (<- Thm.rewriteTerm only point body) (<- Thm.assume point)
  Thm.propExt fwd (<- Thm.impIntro point (<- Thm.forallIntro w .int (<- Thm.impIntro bounds back)))

/-- A universal over an empty range, e.g. comparing zero bytes, needs no
    observed point. Introduce a fresh index and prove the guarded formula. -/
private def vacuous (ctx : List HolTerm) (p : HolTerm) : Except String Thm := do
  let .forall v .int body@(.imp ..) := p | throw "not a guarded predicate"
  let w := freshAvoid v ((p :: ctx).flatMap (freeVarNames 256))
  let b <- substTermChecked 256 v (.var w .int) body
  Thm.forallIntro w .int (<- Thm.arithDecide ctx b)

-- Look for a single changed integer parameter, not every pair of subterms
-- in the sequent. The kernel checks the rewrite on the original, bound
-- formulas; the first-order match here is only a hint.
private def differingIndex (p q : HolTerm) : Option (HolTerm × HolTerm) := do
  let vars <- (freeVarTypesChecked 256 p).toOption
  let ints := vars.filter (·.2 == .int)
  let env <- matchHolTerm 48 ints (peelForalls 8 p).2 (peelForalls 8 q).2 []
  let [(v, t)] := env.filter (fun (v, t) => !alphaEq 128 (.var v .int) t) | none
  return (.var v .int, t)

/-- Instantiate a guarded observation only at points mentioned in the
    sequent. Keep the guard as an implication: sometimes it is the *failure*
    of the observation that tells us the point is outside the interval. -/
private def observations (ctx : List HolTerm) (goal : HolTerm) : List Thm := Id.run do
  let signed := ctx.map fun p => match p with
    | .not q => (false, q)
    | q => (true, q)
  let points := (signed.foldl (fun acc (_, q) => collectSubterms 32 q acc) []).filter fun t =>
    t matches .var _ .int | .intLit _ | .app (.const _ (.arrow _ .int)) _
  let mut facts := []
  for (positive, p) in signed do
    if !positive then continue
    if let .forall _ .int (.imp _ _) := p then
      for i in points do
        let .ok th := Thm.assume p >>= Thm.forallElim i | continue
        let .imp pre body := th.concl | continue
        let atom := match body with | .not q => q | q => q
        if signed.any (fun (_, q) => alphaEq 256 atom q) then facts := th :: facts
        else if let .not (.forall ..) := body then
          if (Thm.arithDecide ctx pre.not).toOption.isSome then continue
          if let .ok h := vacuous ctx atom then facts := h :: th :: facts
        else if let .ok eq := align ctx th goal then facts := eq :: facts
    if !(p matches .eq .. | .app .. | .forall ..) then continue
    for (polarity, q) in signed do
      if polarity || alphaEq 256 p q then continue
      if let some (i, j) := differingIndex p q then
        if let .ok ne := separate p q i j then facts := ne :: facts
  return facts

private def contradiction (ctx : List HolTerm) (g : HolTerm) : Except String Thm := do
  let opposite := match g with | .not p => p | _ => g.not
  let facts := observations (opposite :: ctx) g
  let all := opposite :: ctx ++ facts.map (·.concl)
  let absurd <- (Thm.arithDecide all (.boolLit false)).mapError fun _ =>
    s!"grind: could not discharge {g.render} from {all.tail.map HolTerm.render}"
  let imp <- Thm.impIntro opposite (<- cutDerivedThms facts absurd)
  cutThm imp (<- Thm.arithDecide [imp.concl] g)

/-- Prove equivalences of bounded predicates, including nested absence
    statements, with ordinary logical rules after a loop step. No induction
    hypothesis or quantifier instance is passed to arithmetic as an axiom. -/
private def logical (thy : HolTheory) : Nat -> List HolTerm -> HolTerm -> Except String Thm
  | 0, _, _ => .error "grind: logical depth exceeded"
  | fuel+1, hyps, g => do
    let parts <- hyps.flatMapM fun h => do conjuncts 16 (<- Thm.assume h)
    let mut facts := parts
    for th in parts do
      if let .eq l@(.ctorApp _ _ args _) r@(.ctorApp ..) := th.concl then
        if let .ok ne := Thm.ctorDistinct thy l r then
          return <- Thm.exFalso (<- cutDerivedThms [th, ne] (<- Thm.arithDecide [th.concl, ne.concl] (.boolLit false))) g
        else for i in [:args.length] do facts := facts ++ [<- Thm.ctorInjective thy th i]
      if let .not (.not p) := th.concl then facts := facts ++ [<- Thm.arithDecide [th.concl] p]
    let ctx := (facts.map (·.concl)).filter fun h => !(h matches .not (.not _) | .eq (.ctorApp ..) (.ctorApp ..))
    let next := logical thy fuel ctx
    let prove : Except String Thm := do
      if let .ok th := close ctx g then return th
      match g with
      | .and p q => Thm.conjIntro (<- next p) (<- next q)
      | .imp p q => Thm.impIntro p (<- logical thy fuel (p :: ctx) q)
      | .forall v ty body =>
        let w := freshAvoid v ((g :: ctx).flatMap (freeVarNames 256))
        let sub <- next (<- substTermChecked 1024 v (.var w ty) body)
        Thm.forallIntro w ty sub
      | .eq a b =>
        if holTermTy? 128 a == some .bool then
          return <- Thm.propExt (<- next (.imp a b)) (<- next (.imp b a))
        if let .ok ne := Thm.ctorDistinct thy a b then
          return <- cutThm ne (<- contradiction (ne.concl :: ctx) g)
        if let .ctorApp _ _ [x] _ := a then
          if let .ctorApp _ _ [y] _ := b then return <- Thm.rewriteTerm (<- next (.eq x y)) a b
        contradiction ctx g
      | .not (.eq a b) =>
        if let .ok ne := Thm.ctorDistinct thy a b then return ne
        contradiction ctx g
      | _ => contradiction ctx g
    cutDerivedThms facts (<- prove)

-- Decide the tests inside a guard before splitting the enclosing test.
-- Otherwise reduction can discard which alternative produced the value.
private def innerGuard : Nat -> HolTerm -> HolTerm
  | 0, p => p
  | n+1, p => match findFirstIteCond 48 p with
    | some c => innerGuard n c
    | none => p

def headName? : HolTerm -> Option String
  | .app f _ => headName? f
  | .const n _ => some n
  | _ => none

/-- A conjunction of finite observations of a returned record or vector. -/
def finiteProducer? (goal : HolTerm) : Option String := do
  match (conclusion 24 goal).2 with
  | .and (.app (.const "Float.isFinite" _) (.matchCtor a ..)) _
  | .and (.app (.const "Float32.isFinite" _) (.matchCtor a ..)) _ => headName? a
  | _ => none

/-- A result equation in a premise, e.g. `f x = Just y`, is an observation
    of the computation. Specialize the same summaries as for a goal. Split
    a guard in the summary, then recover payload equalities by injectivity. -/
private def observeResult (thy : HolTheory) (hyps : List HolTerm) (lemmas : List Thm)
    (p q : HolTerm) (next : List HolTerm -> HolTerm -> Except String Thm) : Except String Thm := do
  let rules := instances thy hyps lemmas p
  let (obs, eq) <- rewriteTermWithThms 48 hyps rules false p
  let test := findFirstIteCond 48 obs
  let guards := test.map (instances thy hyps lemmas) |>.getD []
  let (obs, eq') <- rewriteTermWithThms 48 hyps guards false obs
  let th <- Thm.eqMp (<- Thm.trans eq eq') (<- Thm.assume p)
  let branch (ctx : List HolTerm) : Except String Thm := do
    let (v, red) <- reduce thy ctx obs
    let result <- Thm.eqMp red th
    if let .eq a@(.ctorApp _ _ xs _) b@(.ctorApp ..) := v then
      if let .ok ne := Thm.ctorDistinct thy a b then
        return <- Thm.exFalso (<- cutDerivedThms [result, ne] (<- Thm.arithDecide [v, ne.concl] (.boolLit false))) q
      let fields <- (List.range xs.length).mapM (Thm.ctorInjective thy result)
      let rw := fields.filterMap fun f => (Thm.sym f).toOption
      let (goal, step) <- rewriteTermWithThms 48 ctx rw false q
      return <- cutDerivedThms fields (<- Thm.eqMp (<- Thm.sym step) (<- next (fields.map (·.concl) ++ ctx) goal))
    let facts <- conjuncts 16 result
    cutDerivedThms facts (<- next (facts.map (·.concl) ++ ctx) q)
  let ctx := p :: hyps
  if let some c := findFirstIteCond 48 obs then
    return <- Thm.byCases c (<- branch (c :: ctx)) (<- branch (.not c :: ctx))
  branch ctx

private def resultPost (payload : HolTerm) : HolTerm -> Bool
  | .and .. => true
  | .eq (.app (.const "Array.length" _) xs) _ => alphaEq 256 payload xs
  | _ => false

/-- A postcondition whose last guard binds a constructor payload. Unlike a
    length law, the trigger here is the *observed call*, not the conclusion. -/
private def resultGuard? : Nat -> HolTerm -> Option HolTerm
  | n+1, .forall _ _ p => resultGuard? n p
  | n+1, .imp p q =>
    if let .eq (.app ..) (.ctorApp _ _ [v@(.var ..)] _) := p then
      if resultPost v q then some p else resultGuard? n q
    else resultGuard? n q
  | _, _ => none

def resultRoot? (goal : HolTerm) : Option String := do
  let .eq call _ <- resultGuard? 32 goal | none
  headName? call

private def specializeResult (ctx : List HolTerm) (facts : List Thm) (rule : Thm) (obs : HolTerm) : Option Thm := do
  let pat <- resultGuard? 32 rule.concl
  let typed <- atTypes rule pat obs
  let vars := (conclusion 32 typed.concl).1
  let env <- matchHolTerm 64 vars (<- resultGuard? 32 typed.concl) obs []
  let args <- vars.mapM (fun (v, _) => env.lookup v)
  (specialize (proveGuard ctx facts) args 32 typed).toOption

/-- Step the producer in `f xs = Ok w -> ...`, not the projections in the
    consequent. Each branch derives a fresh observation by transitivity.
    The IH, including the smaller-index proof, is applied at that observation. -/
private def resultBranches (thy : HolTheory) (rules : List Thm) (q : HolTerm)
    (next : List HolTerm -> HolTerm -> Except String Thm) : Nat -> List HolTerm -> Thm -> Except String Thm
  | 0, _, _ => throw "grind: result branch budget exceeded"
  | n+1, ctx, obs => do
    let .eq lhs rhs@(.ctorApp ..) := obs.concl | throw "expected a constructor observation"
    if let .ite c _ _ := lhs then
      let (_, yes) <- reduceDecidableIteWithProof 1 [c] lhs
      let (_, no) <- reduceDecidableIteWithProof 1 [c.not] lhs
      let step := resultBranches thy rules q next n
      let left <- Thm.trans (<- Thm.sym yes) obs
      let right <- Thm.trans (<- Thm.sym no) obs
      return <- Thm.byCases c (<- step (c :: ctx) left) (<- step (c.not :: ctx) right)
    if lhs matches .ctorApp .. then
      return <- cutThm obs (<- observeResult thy ctx [] obs.concl q next)
    -- For a guarded IH, the next state may rely on both a helper's
    -- range and the range of its argument. Instantiate inner calls first.
    let bounds := rules.filter fun h => (conclusion 24 h.concl).2 matches .and (.le ..) _
    let facts := if bounds.isEmpty then [] else instances thy ctx bounds lhs
    for rule in rules do
      let some post := specializeResult (obs.concl :: ctx) facts rule obs.concl | continue
      if alphaEq 256 post.concl q then return <- cutThm obs post
      let facts <- conjuncts 16 post
      if let .ok h := next (facts.map (·.concl) ++ ctx) q then
        return <- cutThm obs (<- cutDerivedThms facts h)
    throw s!"grind: no matching postcondition for {lhs.render} = {rhs.render}"

/-- Cases on a computed scrutinee, retaining the observation `call = C xs`
    so that a checked result law may supply bounds on its payload. Prove
    ∀ r. call = r → goal by the kernel's ordinary ADT eliminator. -/
private def casesOnCall (thy : HolTheory) (hyps : List HolTerm) (goal call : HolTerm)
    (next : HolTerm -> Except String Thm) : Except String Thm := do
  let some ty@(.adt name args) := holTermTy? 256 call | throw "expected an ADT"
  let some adt := thy.findAdt name | throw "unknown ADT"
  let used := (goal :: hyps).flatMap (freeVarNames 1024)
  let v := freshAvoid "result" used
  let branches <- adt.ctors.mapM fun ctor => do
    let fields <- ctor.fieldTys.mapM (substHolTyChecked 64 (adt.typeParams.zip args))
    let vars := fields.zipIdx.map fun (t, i) => (freshAvoid s!"payload{i}" (v :: used), t)
    let rhs := HolTerm.ctorApp name ctor.name (vars.map fun (n, t) => .var n t) ty
    return (ctor.name, vars, <- next (.imp (.eq call rhs) goal))
  let all <- Thm.adtInduction thy name args v (.imp (.eq call (.var v ty)) goal) hyps branches
  Thm.mp (<- Thm.forallElim call all) (<- Thm.refl call)

/-- Project several observations of the same computation. Split its
    branches once, not once per field. Keep the producer equation and
    the constructor reduction as kernel-checked links for every field. -/
private def checkedFields (thy : HolTheory) (goal : HolTerm) (ctx : List HolTerm) (eq : Thm) :
    Except String Thm := do
  let .eq call value@(.ctorApp ..) := eq.concl | throw "expected a constructed record"
  let rec go : Nat → HolTerm → Except String Thm
    | 0, _ => throw "too many fields"
    | n+1, .and p q => do Thm.conjIntro (<- go n p) (<- go n q)
    | _+1, g@(.app pred (.matchCtor obj ty arms result)) => do
      unless alphaEq 256 obj call do throw "unrelated projection"
      let projection := HolTerm.matchCtor value ty arms result
      let reduce <- Thm.matchReduce thy projection
      let .eq _ rhs := reduce.concl | throw "expected projection equation"
      let h <- Thm.arithDecide ctx (.app pred rhs)
      let step <- Thm.rewriteTerm reduce (.app pred projection) (.app pred rhs)
      let first <- Thm.rewriteTerm eq g (.app pred projection)
      Thm.eqMp (<- Thm.sym (<- Thm.trans first step)) h
    | _, _ => throw "expected projected field"
  go 16 goal

private def fieldCases (thy : HolTheory) (goal : HolTerm) : Nat → List HolTerm → Thm → Except String Thm
  | 0, _, _ => throw "field branch budget exceeded"
  | n+1, ctx, eq => do
    let .eq _ value := eq.concl | throw "expected a producer equation"
    let .ite c _ _ := value | return <- checkedFields thy goal ctx eq
    let branch (p : HolTerm) := do
      let (_, step) <- reduceDecidableIteWithProof 1 [p] value
      fieldCases thy goal n (p :: ctx) (<- Thm.trans eq step)
    Thm.byCases c (<- branch c) (<- branch c.not)

/-- Reduce an inner record update before an observer copies the record
    into each of its projections. Give the remaining named helpers one
    step after exposing each call. Discharge all unfolding conditions
    in the original context. -/
private def observeUpdate (thy : HolTheory) (ctx : List HolTerm) (defs : List String)
    (lhs : HolTerm) : Except String (HolTerm × Thm) := do
  let some reader := headName? lhs | throw "no observer"
  let [writer] := (termConstRefsChecked [] 96 lhs).eraseDups.filter (fun n => n != reader && defs.contains n)
    | throw "not a single update"
  let helpers := defs.filter fun n => n != reader && n != writer
  unless defs.contains reader && !helpers.isEmpty do throw "no helper"
  let some arg := (collectSubterms 48 lhs []).find? fun term =>
    headName? term == some writer && (holTermTy? 64 term).any (· matches .adt ..)
    | throw "not a record argument"
  let expand (name : String) (t : HolTerm) := do
    let (a, ha) <- unfoldTermWithProof 48 thy [name] t
    let (b, hb) <- reduceTermWithProof 48 thy a
    let (c, hc) <- unfoldTermWithProof 48 thy helpers b
    -- The first pass can simplify the helper to a concrete index;
    -- the second decides a branch guarded by that index.
    let (d, hd) <- reduce thy ctx c
    let (e, he) <- reduce thy ctx d
    let th <- Thm.trans (<- Thm.trans (<- Thm.trans ha hb) hc) (<- Thm.trans hd he)
    return (e, <- dischargeExtraHyps ctx th)
  let (.ctorApp .., inner) <- expand writer arg | throw "unresolved update"
  let (l, rw) <- rewriteTermWithThms 48 ctx [inner] false lhs
  let (out, h) <- expand reader l
  return (out, <- Thm.trans rw h)

/-- Use all fields of a checked range or postcondition, including bounds
    for guards which disappear when taking a branch. -/
private def rangeFacts (thy : HolTheory) (hyps : List HolTerm) (rules : List Thm) (term : HolTerm) : List Thm :=
  let ranges := rules.filter fun h => (conclusion 24 h.concl).2 matches .and ..
  if ranges.isEmpty then [] else
    ((instances thy hyps ranges term).flatMap fun h => ((conjuncts 16 h).toOption).getD []).filter
      fun h => !hyps.any (alphaEq 256 h.concl)

/-- `budget` bounds branch depth separately from introductions and rewrites.
    An unfolding or rewrite is always transported back to the original goal. -/
private def solve (thy : HolTheory) (lemmas : List Thm) :
    Nat -> Nat -> List String -> List HolTerm -> HolTerm -> Except String Thm
  | 0, _, _, _, _ => .error "grind: step budget exceeded"
  | fuel+1, budget, defs, hyps, goal => do
    let next := solve thy lemmas fuel budget
    match goal with
    | .forall v ty p =>
      let used := hyps.flatMap (freeVarNames 1024)
      let w := if used.contains v then freshAvoid v (used ++ freeVarNames 1024 p) else v
      let body <- if w == v then pure p else substTermChecked 1024 v (.var w ty) p
      Thm.forallIntro w ty (<- next defs hyps body)
    | .imp p q =>
      if let .eq call@(.app ..) (.ctorApp _ _ [v@(.var ..)] _) := p then
        let localRules := hyps.filterMap fun h => if h matches .forall .. then (Thm.assume h).toOption else none
        let rules := (localRules ++ lemmas).filter (fun h => (resultRoot? h.concl).isSome)
        let step := resultPost v q && (headName? call).any defs.contains
        if step || !rules.isEmpty then
          let obs <- Thm.assume p
          let obs <- if step then do
            let (_, h) <- unfoldTermWithProof 48 thy defs call
            Thm.trans (<- Thm.sym (<- dischargeExtraHyps hyps h)) obs
          else pure obs
          let attempt := resultBranches thy (localRules ++ lemmas) q (next []) (budget+1) hyps obs
          if let .ok h := attempt then return <- Thm.impIntro p h
          if step then return <- attempt
      if (p matches .eq (.app ..) (.ctorApp ..) | .app ..) && !lemmas.isEmpty then
        return <- Thm.impIntro p (<- observeResult thy hyps lemmas p q (next defs))
      -- A loop contract may combine cursor bounds with a quantified
      -- invariant over the unread suffix. Make the latter a local rule.
      if p matches .and .. then
        let parts <- conjuncts 16 (<- Thm.assume p)
        if parts.any (fun h => h.concl matches .forall ..) then
          let sub <- next defs (parts.map (·.concl) ++ hyps) q
          return <- Thm.impIntro p (<- cutDerivedThms parts sub)
      -- In particular, the extensionality bound can be the length of
      -- a nested append/push. Normalize it before checking either read.
      let (p', eq) <- reduceArrayWithProof 48 hyps p
      let sub <- next defs (p' :: hyps) q
      if alphaEq 1024 p p' then Thm.impIntro p sub
      else Thm.impIntro p (<- cutThm (<- Thm.eqMp eq (<- Thm.assume p)) sub)
    | .and p q =>
      if lemmas.isEmpty && (finiteProducer? goal).any defs.contains then
        let quick : Except String Thm := do
          let call := trigger goal
          let (u, eq) <- unfoldTermWithProof 48 thy defs call
          let (v, helpers) <- unfoldTermWithProof 48 thy (defs.filter (some · != headName? call)) u
          let (_, red) <- reduceTermWithProof 48 thy v
          fieldCases thy goal 5 hyps (<- Thm.trans (<- Thm.trans eq helpers) red)
        if let .ok h := quick then return h
      Thm.conjIntro (<- next defs hyps p) (<- next defs hyps q)
    | _ =>
      let ctx := hyps.filter fun h => !(h matches .forall ..)
      if (findFirstIteCond 48 goal).isNone then
        if let .ok h := close ctx goal then return h
      if !defs.isEmpty then
        if let .eq lhs rhs@(.ctorApp ..) := goal then
          if defs.length >= 3 then
            if let .ok (value, proof) := observeUpdate thy ctx defs lhs then
              if let .ok rest := next [] hyps (.eq value rhs) then return <- Thm.trans proof rest
        let unfoldOne : Conversion := fun t => do
          let (u, hu) <- unfoldTermWithProof 48 thy defs t
          -- Strict preconditions can mention a derived size such as
          -- length (push xs x). Prove them just like a lemma guard.
          let h <- hu.hyps.foldlM (fun th p => do cutThm (<- proveGuard ctx [] p) th) hu
          return (u, h)
        -- In a one-step equation, the recursive continuation can also be
        -- under a guard. Unfolding it as well would overshoot the step.
        if let .eq l r := goal then
          if let some name := headName? l then
            if defs.contains name && (termConstRefsChecked [] 48 r).contains name then
              if let .ok (u, h) := unfoldOne l then
                if !alphaEq 1024 u l then
                  if let .ok rest := next [] hyps (.eq u r) then return <- Thm.trans h rest
          -- In a fusion equation `f (loop a x) b = loop (a+b) x`, the
          -- base branch can match the *unstepped* right side, whereas
          -- the induction branch needs both calls to step in lockstep.
          -- Split once at the left guard. Retain the usual path if the
          -- first call doesn't yield a useful branch or the proof fails.
          if let some worker := headName? r then
            if defs.contains worker && headName? l != some worker &&
                (termConstRefsChecked [] 48 l).contains worker && budget > 0 &&
                hyps.any (fun h => h matches .forall ..) then
              let fusion : Except String Thm := do
                let (u, h) <- unfoldOne l
                let (v, hv) <- reduce thy ctx u
                let some c := findFirstIteCond 48 v | throw "no branch"
                let bounds := rangeFacts thy hyps lemmas c
                let branch (p : HolTerm) := do
                  let sub := solve thy lemmas fuel (budget - 1) [] (p :: bounds.map (·.concl) ++ hyps)
                  if let .ok proof := sub (.eq v r) then return proof
                  let (w, hw) <- unfoldOne r
                  Thm.trans (<- sub (.eq v w)) (<- Thm.sym hw)
                cutDerivedThms bounds (<- Thm.trans (<- Thm.trans h hv) (<- Thm.byCases c (<- branch c) (<- branch c.not)))
              if let .ok th := fusion then return th
        let (u, h) <- unfoldOne goal
        -- Only transport assumptions about the same call. Expanding
        -- e.g. a proved bound on `f (n - 1)` while stepping `f n` would
        -- destroy exactly the fact needed after this unfolding.
        let calls := (collectSubterms 48 goal []).filter fun t =>
          (t matches .app ..) && (headName? t).any defs.contains
        let shared : Conversion := fun p => do
          unless (collectSubterms 48 p []).any (fun t => calls.any (alphaEq 256 t)) do
            throw "no shared call"
          unfoldOne p
        return <- transport hyps shared u h (next [])
      -- A guard rewritten to a universal proposition is still a branch
      -- test. Keep its positive branch fact, but don't reduce under the IH.
      let test := findFirstIteCond 48 goal
      let tests := hyps.filter fun p => !(p matches .forall ..) || test.any (alphaEq 256 p)
      let (c, h) <- reduce thy tests goal
      if !alphaEq 1024 goal c then return <- transport hyps (reduce thy ctx) c h (next [])
      -- Named intermediate results in a step equation may occur in
      -- several positions in its continuation (e.g. both an index and a
      -- pushed value). Try congruence before any further expansion. Keep
      -- the original goal if the aliases do not close it outright.
      if let .eq .. := goal then
        let aliases := ctx.filterMap fun p => do
          guard (p matches .eq (.app ..) (.var ..))
          (Thm.assume p).toOption
        if !aliases.isEmpty then
          let (g, eq) <- rewriteTermWithThms 48 ctx aliases false goal
          if let .eq l r := g then
            if alphaEq 1024 l r then return <- Thm.eqMp (<- Thm.sym eq) (<- Thm.refl l)
      -- A known result can reduce an otherwise stuck constructor match.
      let observations := ctx.filterMap fun p => do
        guard (p matches .eq (.app ..) (.ctorApp ..) | .eq (.app ..) (.strLit _))
        (Thm.assume p).toOption
      if !observations.isEmpty then
        let (g, eq) <- rewriteTermWithThms 48 ctx observations false goal
        if !alphaEq 1024 goal g then return <- Thm.eqMp (<- Thm.sym eq) (<- next [] hyps g)
      let terms := collectSubterms 48 goal []
      -- Small fixed buffers in a pointwise contract. Split only at an
      -- undecided integer boundary; every actual read still needs a
      -- proved concrete index and the kernel's literal selection rule.
      for t in terms do
        let .app f@(.app (.const "Array.get" _) (.ctorApp "_Array" "_Array" xs (.array et))) k := t | continue
        if (k matches .intLit _) || xs.length > 8 then continue
        for i in List.range xs.length do
          let j := HolTerm.intLit i
          let bound := HolTerm.le k j
          if (Thm.arithDecide ctx bound.not).toOption.isSome then continue
          if let .ok idx := antisymm ctx k j then
            let h <- Thm.trans (<- Thm.rewriteTerm idx t (.app f j)) (<- Thm.arrGetLiteral et xs i)
            let (g, eq) <- rewriteTermWithThms 48 ctx [h] false goal
            if !alphaEq 1024 g goal then return <- Thm.eqMp (<- Thm.sym eq) (<- next [] hyps g)
          if budget > 0 && (Thm.arithDecide ctx bound).toOption.isNone then
            let branch := solve thy lemmas fuel (budget - 1) []
            return <- Thm.byCases bound (<- branch (bound :: hyps) goal) (<- branch (bound.not :: hyps) goal)
          break
      if terms.any HolStrings.relevant || ctx.any (fun h => match h with
          | .eq (.app (.app (.const "String.byteAt" _) _) _) (.app (.const "Byte.lit" _) _) => true
          | .eq (.app ..) (.ctorApp ..) => (collectSubterms 16 h []).any (· matches .strLit _)
          | _ => false) then
        let (extra, rules) := HolStrings.derive thy hyps terms
        let extended := extra.map (·.concl) ++ hyps
        if !rules.isEmpty then
          let (u, eq) <- rewriteTermWithThms 48 extended rules false goal
          if !alphaEq 1024 goal u then
            let sub <- transport extended (rewriteTermWithThms 48 extended rules false) u eq (next [])
            return <- cutDerivedThms extra sub
        if !extra.isEmpty then return <- cutDerivedThms extra (<- next [] extended goal)
      let localRules := hyps.filterMap fun p =>
        if p matches .forall .. then (Thm.assume p).toOption else none
      -- A range summary gives several facts about the same result (e.g.
      -- bounds AND a boundary witness). Make each available before trying
      -- to read a slice or applying a further guarded lemma.
      let more := rangeFacts thy hyps (lemmas ++ localRules) goal
      if !more.isEmpty then return <- cutDerivedThms more (<- next [] (more.map (·.concl) ++ hyps) goal)
      if budget > 0 then
        if let some cond := findFirstIteCond 48 goal then
          let cond := innerGuard 8 cond
          -- A pointwise predicate equality can identify two branch tests.
          -- Rewrite it before splitting, avoiding inconsistent combinations.
          let guards := instances thy hyps (lemmas ++ localRules) cond
          if !guards.isEmpty then
            let rw := rewriteTermWithThms 48 ctx guards false
            let (g, eq) <- rw goal
            if !alphaEq 1024 g goal then return <- transport hyps rw g eq (next [])
          let branch := solve thy lemmas fuel (budget - 1) []
          if let .eq x y := cond then
            if let .ok h := antisymm ctx x y then return <- cutThm h (<- branch (cond :: hyps) goal)
          let yes <- branch (cond :: hyps) goal
          let no <- branch (.not cond :: hyps) goal
          return <- Thm.byCases cond yes no
        if let some (et, xs) := (collectSubterms 48 goal []).findSome? pop? then
          if let .app (.app (.const "Array.push" _) init) x := xs then
            let rw := rewriteTermWithThms 48 ctx [<- Thm.arrPopPush thy et init x] false
            let (g, eq) <- rw goal
            if !alphaEq 1024 g goal then return <- transport hyps rw g eq (next [])
          let ex <- dischargeExtraHyps ctx (<- Thm.arrPopNonempty thy et xs)
          let .exists v ty body := ex.concl | throw "grind: expected a pop witness"
          let w := freshAvoid v ((goal :: hyps).flatMap (freeVarNames 1024))
          let pair <- Thm.assume (<- substTermChecked 1024 v (.var w ty) body)
          let size <- Thm.conjLeft pair
          let result <- Thm.conjRight pair
          let reads <- Thm.conjLeft result
          let rw := rewriteTermWithThms 48 ctx [<- Thm.conjRight result] false
          let (g, eq) <- rw goal
          let sub <- transport (size.concl :: reads.concl :: hyps) rw g eq (solve thy lemmas fuel (budget - 1) [])
          return <- Thm.existsElim w ty ex (<- cutThm size (<- cutThm reads sub))
      let facts := instances thy hyps (lemmas ++ localRules) goal
      if !facts.isEmpty then
        -- Prefer an exact equation (or a two-link chain) to rewriting
        -- inside its arguments. Otherwise a lower-level summary can erase
        -- the trigger of a law about a composition, such as f (g x).
        if let some proof := facts.find? (fun th => alphaEq 1024 th.concl goal) then return proof
        if let .eq l r := goal then
          for h in facts do
            let .eq x y@(.app ..) := h.concl | continue
            if headName? x == headName? y then continue
            let .ok (mid, first) := rewriteTermWithThms 48 ctx [h] false l | continue
            if alphaEq 256 l mid then continue
            for rule in lemmas do
              let some k := instanceAt thy hyps facts lemmas rule mid | continue
              if alphaEq 1024 k.concl (.eq mid r) then return <- Thm.trans first k
        let (g, eq) <- rewriteTermWithThms 48 ctx facts false goal
        if !alphaEq 1024 g goal then
          return <- transport hyps (rewriteTermWithThms 48 ctx facts false) g eq (next [])
        let extended := ctx ++ facts.map (·.concl)
        if let .ok th := close extended goal then return <- cutDerivedThms facts th
        -- A newly proved length can justify a read without itself occurring
        -- in the goal, e.g. get (push (reverse xs) x) (length xs).
        let (g, eq) <- reduceArrayWithProof 48 extended goal
        if !alphaEq 1024 g goal then
          let sub <- transport hyps (reduceArrayWithProof 48 extended) g eq (next [])
          return <- cutDerivedThms facts sub
      if budget > 0 then
        for term in terms do
          let .matchCtor call@(.app ..) _ _ _ := term | continue
          if (pop? call).isSome then continue
          return <- casesOnCall thy hyps goal call (solve thy lemmas fuel (budget - 1) [] hyps)
      if let .not (.eq a b) := goal then
        if let .ok ne := Thm.ctorDistinct thy a b then return ne
      if let .not _ := goal then
        -- An observation already in scope can refute a quantified
        -- summary, e.g. one missing item refutes an occupied interval.
        -- Specialize at the observed point, retaining the interval guard.
        if goal matches .not (.forall _ .int (.imp ..)) then
          if let .ok h := contradiction ctx goal then return h
        -- A failed search excludes even a single-element match. Only
        -- instantiate at reads in this branch, with their bounds proved.
        for rule in localRules do
          unless rule.concl matches .forall _ _ (.imp _ (.not (.forall ..))) do continue
          for term in terms do
            let .app (.app (.const "String.byteAt" _) _) i := term | continue
            let .ok miss := specialize (proveGuard ctx []) [i] 4 rule | continue
            let .not pred := miss.concl | continue
            let .ok one := singleton ctx pred | continue
            let .eq _ point := one.concl | continue
            let .not pos := goal | continue
            if let .ok impl := next [] hyps (.imp pos point) then
              let neg <- Thm.eqMp (<- Thm.rewriteTerm one miss.concl point.not) miss
              let hs := [neg, impl]
              if let .ok th := Thm.arithDecide (hs.map (·.concl)) goal then return <- cutDerivedThms hs th
        let different := readDifferences ctx
        if !different.isEmpty then
          return <- cutDerivedThms different (<- next [] (different.map (·.concl) ++ hyps) goal)
        let mut msg := ""
        for rule in localRules ++ lemmas do
          let prove (p : HolTerm) :=
            if p matches .not .. then solve thy [] fuel budget [] hyps p
            else next [] hyps p
          match applyRule hyps facts rule goal prove with
          | .ok h =>
            match h.hyps.filter (fun p => !hyps.any (alphaEq 1024 p)) with
            | [] => return h
            | [cond] =>
              if budget > 0 then
                let other <- solve thy lemmas fuel (budget - 1) [] (.not cond :: hyps) goal
                return <- Thm.byCases cond h other
            | _ => pure ()
          | .error m => if m != "no match" && m != "unbound parameter" then msg := msg ++ "\n" ++ m
        let aliases := readAliases ctx goal
        if !aliases.isEmpty then
          let (g, eq) <- rewriteTermWithThms 48 ctx aliases false goal
          if !alphaEq 1024 g goal then return <- Thm.eqMp (<- Thm.sym eq) (<- next [] hyps g)
        if let some h := viaIntermediate hyps localRules goal then return h
        if budget > 0 && (findFirstIteCond 48 goal).isNone then
          if let some cond := readSplit? ctx goal then
            let branch := solve thy lemmas fuel (budget - 1) []
            return <- Thm.byCases cond (<- branch (cond :: hyps) goal) (<- branch (.not cond :: hyps) goal)
        -- In ¬(valid i ∧ read i = x), the guard justifies the read.
        -- Keep the whole statement as a trigger for a relational lemma.
        if let .not (.and p _) := goal then
          if budget > 0 && !hyps.any (alphaEq 256 p) then
            let no <- Thm.arithDecide [p.not] goal
            let yes <- solve thy lemmas fuel (budget - 1) [] (p :: hyps) goal
            return <- Thm.byCases p yes no
        if !msg.isEmpty then throw s!"goal: {goal.render} from {ctx.map HolTerm.render} {msg}"
      -- In a negative branch `i ≠ j`, linear elimination can lose the
      -- disequality. Recover a contradiction from the two weak bounds.
      for p in ctx do
        let .not (.eq i j) := p | continue
        if holTermTy? 128 i != some .int then continue
        if let .ok eq := antisymm ctx i j then
          return <- Thm.exFalso (<- cutThm eq (<- Thm.arithDecide [p, eq.concl] (.boolLit false))) goal
      -- A sequence argument (not just a result) can be characterized by
      -- its observations. In particular, all empty arrays are equal.
      if let .eq l@(.app f x) r@(.app g y) := goal then
        if alphaEq 128 f g && (holTermTy? 128 x).any (· matches .array _) then
          if let .ok eq := next defs hyps (.eq x y) then return <- Thm.rewriteTerm eq l r
      -- Keep whole arrays intact until the IH and sequence lemmas have had
      -- a chance to rewrite them. Only then reduce equality to observations.
      if let .eq l r := goal then
        if let some (.array et) := holTermTy? 128 l then
          let ext <- Thm.arrExt et l r
          return <- ext.hyps.foldlM (fun th p => do cutThm (<- next defs hyps p) th) ext
      if let .eq a _ := goal then
        if holTermTy? 128 a == some .bool then
          let points := terms.filterMap fun p => (singleton ctx p).toOption
          if !points.isEmpty then
            let (g, eq) <- rewriteTermWithThms 48 ctx points false goal
            if !alphaEq 1024 g goal then return <- Thm.eqMp (<- Thm.sym eq) (<- next [] hyps g)
          return <- logical thy 24 hyps goal
      throw s!"grind: could not discharge `{goal.render}` from {ctx.map HolTerm.render}"

def grind (thy : HolTheory) (defs : List String) (lemmas : List Thm) (hyps : List HolTerm) (goal : HolTerm) :=
  solve thy lemmas 48 8 defs hyps goal

/-- The names that must occur in a VC for this summary to be considered.
    Shared by strict proof search and the module dependency projection; a
    theorem with no trigger is only ever available by explicit name. -/
def rangeTrigger? (th : Thm) : Option (List String) := do
  guard th.hyps.isEmpty
  if let some name := resultRoot? th.concl then return [name]
  let (_, body) := conclusion 24 th.concl
  let pat <- match body with
    | .eq (.eq call (.ctorApp ..)) _ => some call
    -- Length equations (possibly guarded or proved by induction) can
    -- discharge bounds on a caller's next read or chained transformation.
    | .eq len@(.app (.const "Array.length" _) (.app ..)) _ => some len
    | .app (.const "Float.isFinite" _) (.app ..)
    | .app (.const "Float32.isFinite" _) (.app ..)
    | .and (.app (.const "Float.isFinite" _) (.matchCtor (.app ..) ..)) _
    | .and (.app (.const "Float32.isFinite" _) (.matchCtor (.app ..) ..)) _
    | .and (.le ..) _
    | .and (.app (.app (.const "Float.le" _) _) _) _
    | .and (.app (.app (.const "Float32.le" _) _) _) _ => some (trigger body)
    | _ => none
  let refs := termConstRefsChecked [] 128 pat
  guard (!refs.isEmpty)
  return refs

def rangeRule? (names : List String) (item : String × Thm) : Option Thm := do
  let refs ← rangeTrigger? item.2
  guard (refs.all names.contains)
  return item.2

/-- The only definitions the automatic strict pass can request by name. -/
def rangeDefinition (n : String) : Bool :=
  ["Vec2", "Vec3", "Vec4"].any fun v => n == v ++ ".length" || n == v ++ ".scale"

/-- The final strict pass may use already checked range and result laws,
    not arbitrary unfolding. Restrict instantiation to applications in the
    obligation. Never assume a safety VC currently being checked. -/
def proveRange (thy : HolTheory) (proved : List (String × Thm)) (goal : HolTerm) : Except String Thm := do
  let names := termConstRefsChecked [] 128 goal
  let rules := proved.filterMap (rangeRule? names)
  -- A projected field in a short-circuit float guard may require reducing
  -- a record match *before* arithmetic can refute the unreachable branch.
  -- This should not depend on an unrelated range law being in scope.
  let guardedFloat := ["Float", "Float32"].any fun ty =>
    names.contains (ty ++ ".isFinite") && (names.contains (ty ++ ".lt") || names.contains (ty ++ ".le") || names.contains "Array.get")
  if rules.isEmpty && !names.contains "String.isBoundary" && !guardedFloat then throw "no range summary"
  -- The guard and reciprocal name the vector primitive. Its checked HOL
  -- definition exposes the same sum of squares as the length check.
  let vec := names.filter rangeDefinition
  grind thy vec rules [] goal

def conclusionRefs (goal : HolTerm) := termConstRefsChecked [] 128 (conclusion 24 goal).2

/-- A quantified summary is useful as a rewrite, not as a premise for
    repeatedly enumerating instances in the general tableau. -/
def quantifiedEquation (goal : HolTerm) : Bool :=
  (conclusion 24 goal).2 matches .eq _ (.forall ..)

def relational (goal : HolTerm) : Bool := (conclusion 24 goal).2 matches .not ..

/-- The left side of a whole-sequence equation, through binders and guards. -/
def arrayLhs? (goal : HolTerm) : Option HolTerm := do
  let .eq l _ := (conclusion 32 goal).2 | none
  let .array _ <- holTermTy? 128 l | none
  return l

def stringEquation (goal : HolTerm) : Bool :=
  match (conclusion 24 goal).2 with
  | .eq l _ => holTermTy? 128 l == some .string
  | _ => false

/-- Sequence observations and strong induction goals benefit from one layer
    of unfolding. This is a search hint, never a reason to accept a proof. -/
def prefersSteps (goal : HolTerm) (hyps : List HolTerm) : Bool :=
  let body := (conclusion 24 goal).2
  -- Elimination may lose a disequality between quotient/remainder sums.
  -- The step tactic can prove both directions and use antisymmetry.
  (match body with
   | .eq l rhs =>
      -- A computation law mentions its own head on the right, even
      -- when the state is an opaque record rather than an array.
      ((headName? l).any fun n => (termConstRefsChecked [] 96 rhs).contains n) ||
        (holTermTy? 64 l == some .int && !(collectDivModTerms 32 body).isEmpty)
   | _ => false) ||
  (body matches .eq _ (.not (.eq _ (.ctorApp ..)))) ||
  (body matches .and (.le ..) (.le ..) | .and (.le _ (.matchCtor ..)) _) ||
  (finiteProducer? goal).isSome ||
  (resultRoot? goal).isSome || stringEquation goal || (arrayLhs? goal).isSome ||
    (termConstRefsChecked [] 128 goal).any (fun n => n.startsWith "Array." || n.startsWith "String." || n.startsWith "StrSlice." ||
      n.endsWith ".bitAnd" || n.endsWith ".bitOr" || n.endsWith ".lshr" || n.endsWith ".shl" ||
      n.endsWith ".wrappingFromInt" || n == "Int32.fromUInt32" || n == "UInt32.fromInt32") ||
    (goal matches .forall _ .int (.imp (.le _ (.var _ .int)) _)) ||
    hyps.any (fun h => h matches .forall _ .int (.imp (.and (.le ..) (.lt ..)) _))

def hasRecursiveDef (thy : HolTheory) (defs : List String) : Bool :=
  defs.any (fun n => (thy.findDef n).any fun d => (termConstRefsChecked [] 128 d.body).contains n)

/-- Preserve the ordinary constructor and propositional paths. In a symbolic
    recursive step, however, retrying with six rounds of recursive expansion
    builds a large term without making progress on the induction. -/
def grindWithSteps (thy : HolTheory) (defs : List String) (lemmas : List Thm)
    (hyps : List HolTerm) (goal : HolTerm) : Except String Thm :=
  if !prefersSteps goal hyps then tacticGrind thy defs lemmas hyps goal
  else
    match grind thy defs lemmas hyps goal with
    | .ok th => .ok th
    | .error msg =>
      if hasRecursiveDef thy defs then .error msg
      else (tacticGrind thy defs lemmas hyps goal).mapError (fun _ => msg)

end HolSteps
end Xylem.Core
