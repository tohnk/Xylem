import Xylem.Core.TypeCheck
import Xylem.Core.RecordUpdate

namespace Xylem.Core

/-!
Static Affine Ownership, First-Class Read-Only Lifetime (`&'a T`), & Linear Resource Checker
(SPEC.md Section 4). Pure and total (zero `partial`).

Enforces:
  1. Move-once semantics on affine & linear values (use-after-move error).
  2. Exact-once discharge of every `linear` value on all control-flow paths
     (no implicit drops, no `_` ignore, branch-agreement across `case` arms & guards).
  3. Closures may accept `linear` parameters but may NEVER capture `linear` values;
     captured affine values are moved into the closure environment and accessed read-only
     inside the closure body so closures remain safely callable any number of times.
  4. Multiple read-only borrows `&'a T` are conflict-free; an owner cannot be moved
     while any borrow referencing it is still live (NLL last-use release).
  5. No dangling borrows: borrows to local variables or owned params cannot escape
     their `let` scope or function return, cannot be stored in anything that outlives the
     owner (such as a channel), and returned param borrows must match the declared `'a`.
  6. `copy expr`, `==`/`!=`, calling a closure, and reading `Copy` fields borrow places
     without moving them (`copy` forbids `linear`).

One walk over each function does all of this. Every value carries an `RTy`: its type's shape with a
region at each place a borrow can sit. Borrowing a local variable records a *loan* at the new
region, parameter lifetimes are recorded the same way, and each use of a value adds flow edges.
"Does `x` still borrow `s`?" is then always the same question: can the loan on `s` reach a region
of `x`? Because channels connect their endpoints in both directions, a borrow sent through one
endpoint is seen by whoever holds the other.
-/

structure OwnershipError where
  file : String
  span : Span
  message : String
  deriving Repr, BEq

/-- Something a region can carry: a borrow of a local variable, or a named lifetime. -/
inductive BorrowOrigin where
  | localOwner (varName : String) (scopeId : Nat) (varSpan : Span)
  | paramLifetime (ltName : String)
  deriving Repr, BEq

inductive VarStatus where
  | live
  | moved (atSpan : Span) (intoLambda : Bool)
  deriving Repr, BEq

abbrev RegionId := Nat

/-- The shape of a value's type with a `RegionId` wherever a borrow or closure capture can sit.
    - Every `InferTy` constructor keeps its structure, so nothing is flattened together.
    - Every `.fn` carries a capture region `cap` and contravariant parameters; every nominal `.con`
      carries one region per lifetime parameter plus one per distinct set of lifetimes named by a
      closure stored inside it (`extraCaps`).
    - Channel endpoints are invariant: flow through them goes both ways. -/
inductive RTy where
  | scalar
  | borrow (r : RegionId) (inner : RTy)
  | array (elem : RTy)
  | slice (r : RegionId) (elem : RTy)
  | strSlice (r : RegionId)
  | box (elem : RTy)
  | arena (elem : RTy)
  | slotMap (elem : RTy)
  | compactSlotMap (elem : RTy)
  | secondaryMap (keyElem : RTy) (valElem : RTy)
  | compactSecondaryMap (keyElem : RTy) (valElem : RTy)
  | gcArena (elem : RTy)
  | sender (elem : RTy)
  | receiver (elem : RTy)
  | reply (elem : RTy)
  | awaiter (elem : RTy)
  | reqSender (req : RTy) (resp : RTy)
  | reqReceiver (req : RTy) (resp : RTy)
  | tuple (elems : List RTy)
  | con (name : String) (lts : List RegionId) (args : List RTy)
        (extraCaps : List (List Nat × RegionId))
  | fn (cap : RegionId) (params : List RTy) (ret : RTy)
       (capNeg : List RegionId := [])
       (negSkolems : List String := [])
  deriving Repr

structure VarSlot where
  name : String
  kind : OwnershipKind
  status : VarStatus
  scopeId : Nat
  rty : RTy -- where this variable's borrows can come from
  span : Span
  isCapturedReadOnly : Bool := false
  deriving Repr

abbrev OwnEnv := List VarSlot

/-- The loan taken when `slot` is borrowed. -/
def VarSlot.loan (slot : VarSlot) : BorrowOrigin :=
  .localOwner slot.name slot.scopeId slot.span

def lookupSlot (name : String) : OwnEnv -> Option VarSlot
  | [] => none
  | s :: rest => if s.name == name then some s else lookupSlot name rest

def lookupExactSlot (target : VarSlot) : OwnEnv -> Option VarSlot
  | [] => none
  | s :: rest =>
    if s.name == target.name && s.scopeId == target.scopeId && s.span == target.span then some s
    else lookupExactSlot target rest

def markMoved (name : String) (sp : Span) (intoLambda : Bool) : OwnEnv -> OwnEnv
  | [] => []
  | s :: rest =>
    if s.name == name then { s with status := .moved sp intoLambda } :: rest
    else s :: markMoved name sp intoLambda rest

/-- How to let `lambda` use the variable `name` without owning it. -/
def lendToLambdaHint (name lambda : String) : String :=
  let ref := ((name.splitOn ".").getLast?.getD name) ++ "Ref"
  s!"bind `let {ref} = &{name}` before {lambda} and use `{ref}` inside it, or bind a `copy {name}` if the lambda is returned or stored"

/-- Where `slot` was moved, and how to avoid it. A lambda takes ownership without a visible move, so
    that case is spelled out. -/
def movedReason (slot : VarSlot) (movedAt : Span) (intoLambda : Bool) : String :=
  let pos := s!"{movedAt.startPos.line}:{movedAt.startPos.col}"
  if intoLambda then
    s!"the lambda at {pos} owns it now: a lambda takes ownership of what it uses, even through `&{slot.name}`; {lendToLambdaHint slot.name "the lambda"}"
  else if slot.kind == .linear then s!"previously moved at {pos}"
  else s!"previously moved at {pos}; use `copy {slot.name}` or `&{slot.name}` there to keep it"

private def extractBorrowLifetimesChecked (fuel : Nat) (file : String) (sp : Span)
    (s : Subst) (t : InferTy) : Except OwnershipError (List String) :=
  match fuel with
  | 0 => .error { file := file, span := sp, message := "lifetime extraction recursion depth exceeded" }
  | fuel' + 1 =>
    match applySubst s t with
    | .borrow lt inner | .slice lt inner => do
      let rest <- extractBorrowLifetimesChecked fuel' file sp s inner
      .ok (lt :: rest)
    | .strSlice lt => .ok [lt]
    | .con _ lts args => do
      let argLts <- args.foldlM (fun acc e => do
        .ok (acc ++ (<- extractBorrowLifetimesChecked fuel' file sp s e))) []
      .ok (lts ++ argLts)
    | .tuple es =>
      es.foldlM (fun acc e => do
        .ok (acc ++ (<- extractBorrowLifetimesChecked fuel' file sp s e))) []
    | .array e | .box e | .arena e | .arenaId e | .slotMap e | .slotId e | .compactSlotMap e | .compactSlotId e | .gcArena e | .gcId e
    | .sender e | .receiver e | .reply e | .awaiter e => extractBorrowLifetimesChecked fuel' file sp s e
    | .reqSender q r | .reqReceiver q r | .secondaryMap q r | .compactSecondaryMap q r => do
      let lq <- extractBorrowLifetimesChecked fuel' file sp s q
      let lr <- extractBorrowLifetimesChecked fuel' file sp s r
      .ok (lq ++ lr)
    | .fn ps r hrLts => do
      let pLts <- ps.foldlM (fun acc e => do
        .ok (acc ++ (<- extractBorrowLifetimesChecked fuel' file sp s e))) []
      let rLts <- extractBorrowLifetimesChecked fuel' file sp s r
      .ok ((pLts ++ rLts).filter (fun l => !hrLts.contains l))
    | _ => .ok []

/-- Fail-closed helper: instantiate a type expression `ty` using `mapping` (for record/ADT field checking). -/
private def instFieldTyChecked (file : String) (sp : Span) (mapping : List (Nat × InferTy))
    (ty : InferTy) : Except OwnershipError InferTy :=
  let rec go (f : Nat) (t : InferTy) : Except OwnershipError InferTy :=
    match f with
    | 0 => .error { file := file, span := sp, message := "type instantiation recursion depth exceeded in ownership checker" }
    | f' + 1 => do
      match t with
      | .tVar id =>
        match mapping.find? (fun (k, _) => k == id) with
        | some (_, v) => .ok v
        | none => .ok (.tVar id)
      | .array e => .ok (.array (<- go f' e))
      | .slice lt e => .ok (.slice lt (<- go f' e))
      | .strSlice lt => .ok (.strSlice lt)
      | .box e => .ok (.box (<- go f' e))
      | .arena e => .ok (.arena (<- go f' e))
      | .arenaId e => .ok (.arenaId (<- go f' e))
      | .slotMap e => .ok (.slotMap (<- go f' e))
      | .slotId e => .ok (.slotId (<- go f' e))
      | .compactSlotMap e => .ok (.compactSlotMap (<- go f' e))
      | .compactSlotId e => .ok (.compactSlotId (<- go f' e))
      | .secondaryMap k v => .ok (.secondaryMap (<- go f' k) (<- go f' v))
      | .compactSecondaryMap k v => .ok (.compactSecondaryMap (<- go f' k) (<- go f' v))
      | .gcArena e => .ok (.gcArena (<- go f' e))
      | .gcId e => .ok (.gcId (<- go f' e))
      | .sender e => .ok (.sender (<- go f' e))
      | .receiver e => .ok (.receiver (<- go f' e))
      | .reply e => .ok (.reply (<- go f' e))
      | .awaiter e => .ok (.awaiter (<- go f' e))
      | .reqSender q r => .ok (.reqSender (<- go f' q) (<- go f' r))
      | .reqReceiver q r => .ok (.reqReceiver (<- go f' q) (<- go f' r))
      | .borrow lt e => .ok (.borrow lt (<- go f' e))
      | .tuple es => .ok (.tuple (<- es.mapM (go f')))
      | .con n ls as => .ok (.con n ls (<- as.mapM (go f')))
      | .fn ps r hrLts => .ok (.fn (<- ps.mapM (go f')) (<- go f' r) hrLts)
      | other => .ok other
  go 64 ty

/-- True iff resolved `InferTy` contains a `Scope` handle (directly or inside a container/ADT/record).
    Fails CLOSED (`true`) on `fuel = 0` or unknown nominal type. -/
def tyContainsScope (fuel : Nat) (file : String) (sp : Span)
    (tenv : TypeEnv) (visited : List String) (s : Subst) (t : InferTy) : Bool :=
  match fuel with
  | 0 => true
  | fuel' + 1 =>
    match applySubst s t with
    | .scope => true
    | .int | .int32 | .uint32 | .uint64 | .byte | .float | .float32 | .vec2 | .vec3 | .vec4
    | .bool | .char | .string | .strSlice _ | .unit | .console | .file
    | .arenaId _ | .slotId _ | .compactSlotId _ | .gcId _ => false
    | .tVar _ => false
    | .borrow _ inner | .slice _ inner | .array inner | .box inner | .arena inner | .slotMap inner | .compactSlotMap inner | .gcArena inner
    | .sender inner | .receiver inner | .reply inner | .awaiter inner =>
      tyContainsScope fuel' file sp tenv visited s inner
    | .reqSender q r | .reqReceiver q r | .secondaryMap q r | .compactSecondaryMap q r =>
      tyContainsScope fuel' file sp tenv visited s q || tyContainsScope fuel' file sp tenv visited s r
    | .tuple es => es.any (tyContainsScope fuel' file sp tenv visited s)
    | .fn ps r _ => ps.any (tyContainsScope fuel' file sp tenv visited s) || tyContainsScope fuel' file sp tenv visited s r
    | .con n _ args =>
      if args.any (tyContainsScope fuel' file sp tenv visited s) then true
      else if visited.contains n then false
      else
        let vis' := n :: visited
        match tenv.findAdt n with
        | some adt =>
          let mp := adt.typeParams.zip args
          adt.ctors.any fun ci =>
            ci.fieldTys.any fun fty =>
              match instFieldTyChecked file sp mp fty with
              | .ok inst => tyContainsScope fuel' file sp tenv vis' s inst
              | .error _ => true
        | none =>
          match tenv.findRecord n with
          | some r =>
            let mp := r.typeParams.zip args
            r.fields.any fun (_, fty) =>
              match instFieldTyChecked file sp mp fty with
              | .ok inst => tyContainsScope fuel' file sp tenv vis' s inst
              | .error _ => true
          | none => true

/-- Raw (unsubstituted) borrow-lifetime extractor: extracts ONLY the formal lifetime names
    written in a scheme-instantiated signature, without chasing `ctx.subst` into caller lifetimes. -/
private def extractBorrowLifetimesRawChecked (fuel : Nat) (file : String) (sp : Span)
    (t : InferTy) : Except OwnershipError (List String) :=
  match fuel with
  | 0 => .error { file := file, span := sp, message := "raw lifetime extraction recursion depth exceeded" }
  | fuel' + 1 =>
    match t with
    | .borrow lt inner | .slice lt inner => do
      let rest <- extractBorrowLifetimesRawChecked fuel' file sp inner
      .ok (lt :: rest)
    | .strSlice lt => .ok [lt]
    | .con _ lts args => do
      let argLts <- args.foldlM (fun acc e => do
        .ok (acc ++ (<- extractBorrowLifetimesRawChecked fuel' file sp e))) []
      .ok (lts ++ argLts)
    | .tuple es =>
      es.foldlM (fun acc e => do
        .ok (acc ++ (<- extractBorrowLifetimesRawChecked fuel' file sp e))) []
    | .array e | .box e | .arena e | .arenaId e | .slotMap e | .slotId e | .compactSlotMap e | .compactSlotId e | .gcArena e | .gcId e
    | .sender e | .receiver e | .reply e | .awaiter e => extractBorrowLifetimesRawChecked fuel' file sp e
    | .reqSender q r | .reqReceiver q r | .secondaryMap q r | .compactSecondaryMap q r => do
      let lq <- extractBorrowLifetimesRawChecked fuel' file sp q
      let lr <- extractBorrowLifetimesRawChecked fuel' file sp r
      .ok (lq ++ lr)
    | .fn ps r hrLts => do
      let pLts <- ps.foldlM (fun acc e => do
        .ok (acc ++ (<- extractBorrowLifetimesRawChecked fuel' file sp e))) []
      let rLts <- extractBorrowLifetimesRawChecked fuel' file sp r
      .ok ((pLts ++ rLts).filter (fun l => !hrLts.contains l))
    | _ => .ok []

/-- True iff resolved `InferTy` can carry an unlabeled closure or unresolved polymorphic value
    (`.fn` or `.tVar`), whose captured borrows are NOT indexed by explicit lifetime parameters.
    Fails CLOSED (`true`) on `fuel = 0` or unknown nominal type. -/
def tyContainsFnOrVar (fuel : Nat) (file : String) (sp : Span)
    (tenv : TypeEnv) (visited : List String) (s : Subst) (t : InferTy) : Bool :=
  match fuel with
  | 0 => true
  | fuel' + 1 =>
    match applySubst s t with
    | .fn _ _ _ | .tVar _ => true
    | .int | .int32 | .uint32 | .uint64 | .byte | .float | .float32 | .vec2 | .vec3 | .vec4
    | .bool | .char | .string | .strSlice _ | .unit | .console | .file | .scope
    | .arenaId _ | .slotId _ | .compactSlotId _ | .gcId _ => false
    | .borrow _ inner | .slice _ inner | .array inner | .box inner | .arena inner | .slotMap inner | .compactSlotMap inner | .gcArena inner
    | .sender inner | .receiver inner | .reply inner | .awaiter inner =>
      tyContainsFnOrVar fuel' file sp tenv visited s inner
    | .reqSender q r | .reqReceiver q r | .secondaryMap q r | .compactSecondaryMap q r =>
      tyContainsFnOrVar fuel' file sp tenv visited s q || tyContainsFnOrVar fuel' file sp tenv visited s r
    | .tuple es => es.any (tyContainsFnOrVar fuel' file sp tenv visited s)
    | .con n _ args =>
      if args.any (tyContainsFnOrVar fuel' file sp tenv visited s) then true
      else if visited.contains n then false
      else
        let vis' := n :: visited
        match tenv.findAdt n with
        | some adt =>
          let mp := adt.typeParams.zip args
          adt.ctors.any fun ci =>
            ci.fieldTys.any fun fty =>
              match instFieldTyChecked file sp mp fty with
              | .ok inst => tyContainsFnOrVar fuel' file sp tenv vis' s inst
              | .error _ => true
        | none =>
          match tenv.findRecord n with
          | some r =>
            let mp := r.typeParams.zip args
            r.fields.any fun (_, fty) =>
              match instFieldTyChecked file sp mp fty with
              | .ok inst => tyContainsFnOrVar fuel' file sp tenv vis' s inst
              | .error _ => true
          | none => true

private def collectPatNamesChecked (fuel : Nat) (file : String) (sp : Span) (p : TPat) :
    Except OwnershipError (List String) :=
  match fuel with
  | 0 => .error { file := file, span := sp, message := "pattern variable collection recursion depth exceeded" }
  | fuel' + 1 =>
    match p with
    | .wild _ _ | .boolLit _ _ | .intLit _ _ | .fixedIntLit _ _ _ | .charLit _ _ | .unitLit _ => .ok []
    | .var n _ _ => .ok [n]
    | .tuple es _ _ =>
      es.foldlM (fun a sub => do .ok (a ++ (<- collectPatNamesChecked fuel' file sp sub))) []
    | .ctor _ _ _ args _ _ =>
      args.foldlM (fun a sub => do .ok (a ++ (<- collectPatNamesChecked fuel' file sp sub))) []
    | .record _ _ fs _ _ _ =>
      fs.foldlM (fun a (_, _, sub) => do .ok (a ++ (<- collectPatNamesChecked fuel' file sp sub))) []

private def texprSpan : TExpr -> Span
  | .intLit _ sp | .int32Lit _ sp | .uint32Lit _ sp | .uint64Lit _ sp | .byteLit _ sp
  | .floatLit _ sp | .float32Lit _ sp | .boolLit _ sp | .charLit _ sp | .stringLit _ sp
  | .unitLit sp | .localVar _ _ sp | .topRef _ _ _ sp | .foreignRef _ _ _ sp
  | .builtinRef _ _ _ sp | .derivedCompareRef _ _ _ sp | .derivedDebugRef _ _ _ sp | .ctorVal _ _ _ _ _ sp
  | .tupleLit _ _ sp | .arrayLit _ _ _ sp | .recordLit _ _ _ _ sp
  | .fieldAccess _ _ _ _ _ _ _ sp | .recordUpdate _ _ _ _ _ sp
  | .borrow _ _ sp | .copyExpr _ _ _ sp | .lambda _ _ _ sp
  | .call _ _ _ sp | .unary _ _ _ sp | .binary _ _ _ _ _ sp
  | .letIn _ _ _ sp | .caseOf _ _ _ _ _ sp | .caseGuards _ _ sp => sp

/-- Fail-closed check that no free local variable in `e` carries a function value or opaque type variable
    (used by `Trap.catchPure` to forbid smuggling `shell` closures via captured borrows). -/
private def checkNoFnFreeVarsChecked (fuel : Nat) (file : String) (tenv : TypeEnv) (subst : Subst) (sp : Span)
    (bound : List String) (e : TExpr) : Except OwnershipError Unit :=
  match fuel with
  | 0 => .error { file := file, span := sp, message := "`Trap.catchPure` capture scan recursion depth exceeded" }
  | fuel' + 1 =>
    let walkList (xs : List TExpr) : Except OwnershipError Unit :=
      xs.forM (checkNoFnFreeVarsChecked fuel' file tenv subst sp bound)
    match e with
    | .intLit _ _ | .int32Lit _ _ | .uint32Lit _ _ | .uint64Lit _ _ | .byteLit _ _
    | .floatLit _ _ | .float32Lit _ _ | .boolLit _ _ | .charLit _ _ | .stringLit _ _ | .unitLit _
    | .topRef _ _ _ _ | .foreignRef _ _ _ _ | .builtinRef _ _ _ _ | .derivedCompareRef _ _ _ _ | .derivedDebugRef _ _ _ _ => .ok ()
    | .localVar n ty vsp =>
      if bound.contains n then .ok ()
      else if tyContainsFnOrVar 64 file vsp tenv [] subst ty then
        .error { file := file, span := vsp, message := s!"`Trap.catchPure` callback cannot capture function value or opaque type variable `{n}` (could smuggle `shell` effects)" }
      else .ok ()
    | .ctorVal _ _ _ args _ _ | .tupleLit args _ _ | .arrayLit args _ _ _ => walkList args
    | .recordLit _ _ fs _ _ => walkList (fs.map Prod.snd)
    | .fieldAccess t _ _ _ _ _ _ _ | .borrow t _ _ | .copyExpr t _ _ _ | .unary _ t _ _ =>
      checkNoFnFreeVarsChecked fuel' file tenv subst sp bound t
    | .recordUpdate b _ _ us _ _ => do
      checkNoFnFreeVarsChecked fuel' file tenv subst sp bound b
      walkList (us.map Prod.snd)
    | .lambda ps body _ lsp => do
      let pNames <- ps.foldlM (fun a (p, _) => do
        .ok (a ++ (<- collectPatNamesChecked 128 file lsp p))) []
      checkNoFnFreeVarsChecked fuel' file tenv subst lsp (pNames ++ bound) body
    | .call callee args _ _ => do
      checkNoFnFreeVarsChecked fuel' file tenv subst sp bound callee
      walkList args
    | .binary _ l r _ _ _ => do
      checkNoFnFreeVarsChecked fuel' file tenv subst sp bound l
      checkNoFnFreeVarsChecked fuel' file tenv subst sp bound r
    | .letIn binds body _ lsp => do
      let curBound <- binds.foldlM (fun cb b => do
        checkNoFnFreeVarsChecked fuel' file tenv subst lsp cb b.rhs
        let pn <- collectPatNamesChecked 128 file lsp b.pat
        .ok (pn ++ cb)) bound
      checkNoFnFreeVarsChecked fuel' file tenv subst lsp curBound body
    | .caseOf scr _ _ arms _ csp => do
      checkNoFnFreeVarsChecked fuel' file tenv subst csp bound scr
      arms.forM fun arm => do
        let pNames <- collectPatNamesChecked 128 file csp arm.pat
        let ab := pNames ++ bound
        arm.guards.forM fun g => do
          match g.cond with | some c => checkNoFnFreeVarsChecked fuel' file tenv subst csp ab c | none => .ok ()
          checkNoFnFreeVarsChecked fuel' file tenv subst csp ab g.body
        match arm.body with | some b => checkNoFnFreeVarsChecked fuel' file tenv subst csp ab b | none => .ok ()
    | .caseGuards gs _ gsp =>
      gs.forM fun g => do
        match g.cond with | some c => checkNoFnFreeVarsChecked fuel' file tenv subst gsp bound c | none => .ok ()
        checkNoFnFreeVarsChecked fuel' file tenv subst gsp bound g.body

/-- Fail-closed collector of all local variable names referenced in a `TExpr`
    (for NLL borrow liveness and closure capture). -/
private def collectUsedVarsChecked (fuel : Nat) (file : String) (sp : Span)
    (bound : List String) (e : TExpr) : Except OwnershipError (List String) :=
  match fuel with
  | 0 => .error { file := file, span := sp, message := "ownership liveness scan recursion depth exceeded" }
  | fuel' + 1 =>
    let addIfFree (n : String) : List String := if bound.contains n then [] else [n]
    let walkList (xs : List TExpr) : Except OwnershipError (List String) :=
      xs.foldlM (fun a x => do .ok (a ++ (<- collectUsedVarsChecked fuel' file sp bound x))) []
    match e with
    | .intLit _ _ | .int32Lit _ _ | .uint32Lit _ _ | .uint64Lit _ _ | .byteLit _ _
    | .floatLit _ _ | .float32Lit _ _ | .boolLit _ _ | .charLit _ _ | .stringLit _ _ | .unitLit _
    | .topRef _ _ _ _ | .foreignRef _ _ _ _ | .builtinRef _ _ _ _ | .derivedCompareRef _ _ _ _ | .derivedDebugRef _ _ _ _ => .ok []
    | .localVar n _ _ => .ok (addIfFree n)
    | .ctorVal _ _ _ args _ _ | .tupleLit args _ _ | .arrayLit args _ _ _ => walkList args
    | .recordLit _ _ fs _ _ => walkList (fs.map Prod.snd)
    | .fieldAccess t _ _ _ _ _ _ _ | .borrow t _ _ | .copyExpr t _ _ _ | .unary _ t _ _ =>
      collectUsedVarsChecked fuel' file sp bound t
    | .recordUpdate b _ _ us _ _ => do
      let bu <- collectUsedVarsChecked fuel' file sp bound b
      let uu <- walkList (us.map Prod.snd)
      .ok (bu ++ uu)
    | .lambda ps body _ lsp => do
      let pNames <- ps.foldlM (fun a (p, _) => do
        .ok (a ++ (<- collectPatNamesChecked 128 file lsp p))) []
      collectUsedVarsChecked fuel' file lsp (pNames ++ bound) body
    | .call callee args _ _ => do
      let cu <- collectUsedVarsChecked fuel' file sp bound callee
      let au <- walkList args
      .ok (cu ++ au)
    | .binary _ l r _ _ _ => do
      let lu <- collectUsedVarsChecked fuel' file sp bound l
      let ru <- collectUsedVarsChecked fuel' file sp bound r
      .ok (lu ++ ru)
    | .letIn binds body _ lsp => do
      let (curBound, bAcc) <- binds.foldlM (fun (st : List String × List String) b => do
        let (cb, acc) := st
        let u <- collectUsedVarsChecked fuel' file lsp cb b.rhs
        let pn <- collectPatNamesChecked 128 file lsp b.pat
        .ok (pn ++ cb, acc ++ u)) (bound, [])
      let bodyU <- collectUsedVarsChecked fuel' file lsp curBound body
      .ok (bAcc ++ bodyU)
    | .caseGuards gs _ _ =>
      gs.foldlM (fun a g => do
        let cu <- match g.cond with
          | some c => collectUsedVarsChecked fuel' file sp bound c
          | none => .ok []
        let bu <- collectUsedVarsChecked fuel' file sp bound g.body
        .ok (a ++ cu ++ bu)) []
    | .caseOf scrut _ _ arms _ csp => do
      let su <- collectUsedVarsChecked fuel' file csp bound scrut
      arms.foldlM (fun a arm => do
        let pNames <- collectPatNamesChecked 128 file csp arm.pat
        let b2 := pNames ++ bound
        let au <-
          match arm.body with
          | some b => collectUsedVarsChecked fuel' file csp b2 b
          | none =>
            arm.guards.foldlM (fun ga g => do
              let cu <- match g.cond with
                | some c => collectUsedVarsChecked fuel' file csp b2 c
                | none => .ok []
              let bu <- collectUsedVarsChecked fuel' file csp b2 g.body
              .ok (ga ++ cu ++ bu)) []
        .ok (a ++ au)) su

/-- `env` paired with whether each variable's value can still hold the loan being checked. Rejects the
    move if a variable that is used later does. -/
def checkEnvNotBorrowing (file : String) (sp : Span) (slotName : String) (liveAfter : List String) :
    List (VarSlot × Bool) -> Except OwnershipError Unit
  | [] => .ok ()
  | (s, holdsLoan) :: rest =>
    if s.status == .live && holdsLoan && liveAfter.contains s.name then
      .error { file := file, span := sp, message := s!"cannot move `{slotName}` while borrow `{s.name}` is still live" }
    else
      checkEnvNotBorrowing file sp slotName liveAfter rest

/-- Check whether moving `slot` is blocked by a borrow held elsewhere in the same expression, or by
    any variable that still holds the loan and is referenced in `liveAfter` (NLL). -/
def checkNotBorrowed (file : String) (sp : Span) (slot : VarSlot) (liveAfter : List String)
    (heldInExpr : Bool) (holders : List (VarSlot × Bool)) : Except OwnershipError Unit :=
  if heldInExpr then
    .error { file := file, span := sp, message := s!"cannot move `{slot.name}` while it is borrowed in the same expression" }
  else
    checkEnvNotBorrowing file sp slot.name liveAfter holders

/-- Create a slot at `scopeId` for every variable of `pat`, taking each one's borrows from `rtys`, and
    reject `_` and omitted `..` fields on linear values (under final resolved `s`). -/
private def bindTPatSlots (file : String) (tenv : TypeEnv) (linVars : List Nat) (s : Subst)
    (scopeId : Nat) (viaBorrow : Bool) (rtys : List (String × RTy)) (pat : TPat) :
    Except OwnershipError (List VarSlot) := do
  let rec go (fuel : Nat) (inBorrow : Bool) (p : TPat) : Except OwnershipError (List VarSlot) := do
    match fuel with
    | 0 =>
      throw { file := file, span := Span.point { offset := 0, line := 1, col := 1 }, message := "pattern binding recursion depth exceeded" }
    | fuel' + 1 =>
      match p with
      | .wild pty sp =>
        if !inBorrow && classifyOwnership tenv linVars s pty == .linear then
          throw { file := file, span := sp, message := "cannot ignore a `linear` value with `_`; it must be bound and explicitly discharged" }
        return []
      | .var name pty sp =>
        let k := classifyOwnership tenv linVars s pty
        if k == .linear && name.startsWith "_" then
          throw { file := file, span := sp, message := s!"cannot ignore linear binding `{name}` with leading `_`; linear values must be explicitly discharged" }
        match rtys.find? (fun (n, _) => n == name) with
        | some (_, rty) =>
          return [{ name := name, kind := k, status := .live, scopeId := scopeId, rty := rty, span := sp }]
        | none =>
          throw { file := file, span := sp, message := s!"internal ownership error: no region shape for `{name}`" }
      | .boolLit _ _ | .intLit _ _ | .fixedIntLit _ _ _ | .charLit _ _ | .unitLit _ => return []
      | .tuple es pty _ | .ctor _ _ _ es pty _ =>
        let subBorrow := inBorrow || match applySubst s pty with | .borrow _ _ => true | _ => false
        let mut out : List VarSlot := []
        for e in es do out := (<- go fuel' subBorrow e) ++ out
        return out
      | .record rname rargs fs omittedIndices pty sp =>
        let subBorrow := inBorrow || match applySubst s pty with | .borrow _ _ => true | _ => false
        if !subBorrow && !omittedIndices.isEmpty then
          if let some rinfo := tenv.findRecord rname then
            let mapping := rinfo.typeParams.zip rargs
            for oi in omittedIndices do
              if let some (rfName, rawFty) := rinfo.fields[oi]? then
                let instFty <- instFieldTyChecked file sp mapping rawFty
                if classifyOwnership tenv linVars s instFty == .linear then
                  throw { file := file, span := sp, message := s!"cannot ignore linear field `{rfName}` with `..` in record pattern `{rinfo.displayName}`" }
        let mut out : List VarSlot := []
        for (_, _, fp) in fs do out := (<- go fuel' subBorrow fp) ++ out
        return out
  go 128 viaBorrow pat

/-- Ensure every `linear` slot declared at `scopeId` has been moved/discharged before scope exit. -/
def checkLinearDischarged (file : String) (scopeId : Nat) : OwnEnv -> Except OwnershipError Unit
  | [] => .ok ()
  | slot :: rest =>
    if slot.scopeId == scopeId && slot.kind == .linear then
      match slot.status with
      | .live =>
        .error { file := file, span := slot.span, message := s!"linear value `{slot.name}` must be explicitly discharged before scope exit" }
      | .moved _ _ => checkLinearDischarged file scopeId rest
    else
      checkLinearDischarged file scopeId rest

/-- Ensure no returned borrow origin references a local variable declared at `scopeId`. -/
def checkNoEscapingScopeBorrow (file : String) (sp : Span) (scopeId : Nat) :
    List BorrowOrigin -> Except OwnershipError Unit
  | [] => .ok ()
  | o :: rest =>
    match o with
    | .localOwner vname sid _ =>
      if sid == scopeId then
        .error { file := file, span := sp, message := s!"cannot return borrow referencing local variable `{vname}` (would dangle after scope exit)" }
      else
        checkNoEscapingScopeBorrow file sp scopeId rest
    | .paramLifetime _ => checkNoEscapingScopeBorrow file sp scopeId rest

def mergeOneSlot (file : String) (sp : Span) (branchEnvs : List OwnEnv) (baseSlot : VarSlot) :
    Except OwnershipError VarSlot :=
  let statuses := branchEnvs.map fun benv =>
    match lookupExactSlot baseSlot benv with
    | some s => s.status
    | none => baseSlot.status
  let anyMoved := statuses.any (fun st => st != .live)
  let allMoved := statuses.all (fun st => st != .live)
  if baseSlot.kind == .linear && anyMoved && !allMoved then
    .error { file := file, span := sp, message := s!"linear value `{baseSlot.name}` is discharged in some branches but left live in others" }
  else
    let finalStatus :=
      if anyMoved then
        match statuses.find? (fun st => st != .live) with
        | some st => st
        | none => .moved sp false
      else
        .live
    .ok { baseSlot with status := finalStatus }

def mergeBranchSlots (file : String) (sp : Span) (branchEnvs : List OwnEnv) :
    OwnEnv -> Except OwnershipError OwnEnv
  | [] => .ok []
  | s :: rest =>
    match mergeOneSlot file sp branchEnvs s with
    | .error e => .error e
    | .ok s' =>
      match mergeBranchSlots file sp branchEnvs rest with
      | .error e => .error e
      | .ok rest' => .ok (s' :: rest')

/-- Merge post-branch environments across exhaustive branches (`case` arms / guards).
    Enforces linear branch-agreement (must be discharged in ALL or NONE of the branches). -/
def mergeBranchEnvs (file : String) (sp : Span) (baseEnv : OwnEnv)
    (branchEnvs : List OwnEnv) : Except OwnershipError OwnEnv :=
  match branchEnvs with
  | [] => .ok baseEnv
  | _ :: _ => mergeBranchSlots file sp branchEnvs baseEnv

structure OwnCtx where
  file : String
  tenv : TypeEnv
  subst : Subst
  linVars : List Nat
  nextScope : Nat
  taskScopeBarrier : Option Nat := none
  inTrapCatchPure : Bool := false
  loopSelf : Option String := none

def isPlaceExpr : TExpr -> Bool
  | .localVar _ _ _ => true
  | .fieldAccess t _ _ _ _ _ _ _ => isPlaceExpr t
  | .borrow t _ _ => isPlaceExpr t
  | _ => false

/-! ### Region graph -/

structure RegionSink where
  region : RegionId
  allowedLts : List String
  isFnCap : Bool
  allowOuterNonHrtb : Bool := false
  forbiddenLts : List String := []
  onlyForbid : Bool := false
  /-- Set for values handed to a spawned task: loans on variables at this scope or deeper may never
      arrive, not even later through a channel, because the task can outlive them. -/
  taskBarrier? : Option Nat := none
  /-- A back edge cannot hold a loan of the iteration frame it replaces. -/
  recur : Bool := false
  span : Span
  deriving Repr

structure RegionState where
  succs : Array (List RegionId) := #[] -- flow edges, indexed by source region
  sources : List (RegionId × BorrowOrigin) := []
  sinks : List RegionSink := []

/-- Regions are numbered by their row in `succs`, so every region has one. -/
def RegionState.nextId (st : RegionState) : RegionId := st.succs.size

private abbrev RegionM := StateT RegionState (Except OwnershipError)

private def liftRegion {α : Type} (x : Except OwnershipError α) : RegionM α :=
  fun st => match x with | .ok v => .ok (v, st) | .error e => .error e

private def freshRegion : RegionM RegionId :=
  modifyGet fun st => (st.nextId, { st with succs := st.succs.push [] })

private def addEdge (src dst : RegionId) : RegionM Unit := do
  if src == dst then pure ()
  else modify fun st => { st with succs := st.succs.modify src (dst :: ·) }

private def addOrigin (r : RegionId) (o : BorrowOrigin) : RegionM Unit :=
  modify fun st => { st with sources := (r, o) :: st.sources }

private def addSource (r : RegionId) (lt : String) : RegionM Unit :=
  addOrigin r (.paramLifetime lt)

private def addSink (sink : RegionSink) : RegionM Unit :=
  modify fun st => { st with sinks := sink :: st.sinks }

/-- Queue `r` unless it is out of range or already marked. -/
def enqueueRegion (n : Nat) (acc : List RegionId × Array Bool) (r : RegionId) : List RegionId × Array Bool :=
  if r < n && !acc.2.getD r true then (r :: acc.1, acc.2.set! r true) else acc

def reachLoop (st : RegionState) (fuel : Nat) (queue : List RegionId) (vis : Array Bool) : Array Bool :=
  match fuel, queue with
  | _, [] => vis
  | 0, _ :: _ => Array.replicate st.nextId true
  | fuel' + 1, r :: rest =>
    let next := (st.succs.getD r []).foldl (enqueueRegion st.nextId) (rest, vis)
    reachLoop st fuel' next.1 next.2

/-- Every region that `starts` can flow into, as a membership table. Each region is queued at most
    once, so `nextId + 1` steps always suffice; running out would answer "everything" (fail closed).
    `reachFrom_sound` proves that no reachable region is ever missed. -/
def reachFrom (st : RegionState) (starts : List RegionId) : Array Bool :=
  let init := starts.foldl (enqueueRegion st.nextId) ([], Array.replicate st.nextId false)
  reachLoop st (st.nextId + 1) init.1 init.2

private def insertSortedNat (x : Nat) : List Nat -> List Nat
  | [] => [x]
  | y :: ys =>
    if x == y then y :: ys
    else if x < y then x :: y :: ys
    else y :: insertSortedNat x ys

private def normalizeNatSet (xs : List Nat) : List Nat :=
  xs.foldl (fun acc x => insertSortedNat x acc) []

private def addUniqueNatSet (acc : List (List Nat)) (s : List Nat) : List (List Nat) :=
  if acc.contains s then acc else acc ++ [s]

private def mergeUniqueNatSets (a b : List (List Nat)) : List (List Nat) :=
  b.foldl addUniqueNatSet a

mutual
  /-- Collect all distinct normalized subsets of `formalLts` indices declared by monomorphic `.fn`
      types occurring anywhere inside `t` (including transitive nominal fields).
      Strictly fail-closed on fuel exhaustion and guarded by `visited` for recursive ADTs. -/
  private def collectTyFnSubsets (fuel : Nat) (ctx : OwnCtx) (sp : Span)
      (visited : List String) (formalLts : List String) (t : InferTy) :
      Except OwnershipError (List (List Nat)) :=
    match fuel with
    | 0 => .error { file := ctx.file, span := sp, message := "nominal closure-subset scan exceeded maximum type depth" }
    | fuel' + 1 =>
      match t with
      | .fn ps r hrLts => do
        let ltsInFn <- extractBorrowLifetimesRawChecked 256 ctx.file sp (.fn ps r hrLts)
        let idxs := normalizeNatSet (ltsInFn.filterMap (fun lt => formalLts.findIdx? (· == lt)))
        let pSubs <- ps.foldlM (fun acc p => do
          .ok (mergeUniqueNatSets acc (<- collectTyFnSubsets fuel' ctx sp visited formalLts p))) [idxs]
        let rSubs <- collectTyFnSubsets fuel' ctx sp visited formalLts r
        .ok (mergeUniqueNatSets pSubs rSubs)
      | .borrow _ e | .slice _ e | .array e | .box e | .arena e | .slotMap e | .compactSlotMap e | .gcArena e
      | .sender e | .receiver e | .reply e | .awaiter e =>
        collectTyFnSubsets fuel' ctx sp visited formalLts e
      | .reqSender q r | .reqReceiver q r | .secondaryMap q r | .compactSecondaryMap q r => do
        let sq <- collectTyFnSubsets fuel' ctx sp visited formalLts q
        let sr <- collectTyFnSubsets fuel' ctx sp visited formalLts r
        .ok (mergeUniqueNatSets sq sr)
      | .tuple es =>
        es.foldlM (fun acc e => do
          .ok (mergeUniqueNatSets acc (<- collectTyFnSubsets fuel' ctx sp visited formalLts e))) []
      | .con subName subLts subArgs => do
        let argSubs <- subArgs.foldlM (fun acc a => do
          .ok (mergeUniqueNatSets acc (<- collectTyFnSubsets fuel' ctx sp visited formalLts a))) []
        if visited.contains subName then
          .ok argSubs
        else
          let subNomSubs <- monoFnLifetimeSubsets fuel' ctx sp (subName :: visited) subName
          let mapped := subNomSubs.map fun subIdxs =>
            normalizeNatSet (subIdxs.filterMap fun j =>
              match subLts[j]? with
              | some slt => formalLts.findIdx? (· == slt)
              | none => none)
          .ok (mergeUniqueNatSets argSubs mapped)
      | _ => .ok []

  private def monoFnLifetimeSubsets (fuel : Nat) (ctx : OwnCtx) (sp : Span)
      (visited : List String) (tyName : String) : Except OwnershipError (List (List Nat)) :=
    match fuel with
    | 0 => .error { file := ctx.file, span := sp, message := "nominal closure-subset scan exceeded maximum type depth" }
    | fuel' + 1 =>
      match ctx.tenv.findRecord tyName with
      | some rinfo =>
        rinfo.fields.foldlM (fun acc (_, rawFty) => do
          .ok (mergeUniqueNatSets acc
            (<- collectTyFnSubsets fuel' ctx sp (tyName :: visited) rinfo.lifetimeParams rawFty))) []
      | none =>
        match ctx.tenv.findAdt tyName with
        | some adt =>
          adt.ctors.foldlM (fun acc cinfo =>
            cinfo.fieldTys.foldlM (fun acc2 rawFty => do
              .ok (mergeUniqueNatSets acc2
                (<- collectTyFnSubsets fuel' ctx sp (tyName :: visited) cinfo.lifetimeParams rawFty))) acc) []
        -- Every shape of a named type is built through here, so an unregistered one is always refused:
        -- its fields, and therefore the borrows it can hold, are not known.
        | none => .error { file := ctx.file, span := sp, message := s!"internal ownership error: unknown nominal type `{tyName}`" }
end

/-- True iff nominal type `tyName` (or one of its monomorphic fields) contains a concurrent
    channel endpoint (`Sender`/`Receiver`/`Reply`/`Awaiter`/`ReqSender`/`ReqReceiver`). -/
private def tyContainsMonoChannel (fuel : Nat) (ctx : OwnCtx) (sp : Span)
    (visited : List String) (t : InferTy) : Except OwnershipError Bool :=
  match fuel with
  | 0 => .error { file := ctx.file, span := sp, message := "channel-containment scan exceeded maximum type depth" }
  | fuel' + 1 =>
    match t with
    | .sender _ | .receiver _ | .reply _ | .awaiter _ | .reqSender _ _ | .reqReceiver _ _ => .ok true
    | .borrow _ e | .slice _ e | .array e | .box e | .arena e | .slotMap e | .compactSlotMap e | .gcArena e =>
      tyContainsMonoChannel fuel' ctx sp visited e
    | .secondaryMap _ v | .compactSecondaryMap _ v =>
      tyContainsMonoChannel fuel' ctx sp visited v
    | .tuple es =>
      es.foldlM (fun acc e => if acc then .ok true else tyContainsMonoChannel fuel' ctx sp visited e) false
    | .con subName _ subArgs => do
      let argHas <- subArgs.foldlM (fun acc a =>
        if acc then .ok true else tyContainsMonoChannel fuel' ctx sp visited a) false
      if argHas then .ok true
      else if visited.contains subName then .ok false
      else
        let vis' := subName :: visited
        match ctx.tenv.findRecord subName with
        | some rinfo =>
          rinfo.fields.foldlM (fun acc (_, rawFty) =>
            if acc then .ok true else tyContainsMonoChannel fuel' ctx sp vis' rawFty) false
        | none =>
          match ctx.tenv.findAdt subName with
          | some adt =>
            adt.ctors.foldlM (fun acc c =>
              if acc then .ok true
              else c.fieldTys.foldlM (fun acc2 rawFty =>
                if acc2 then .ok true else tyContainsMonoChannel fuel' ctx sp vis' rawFty) false) false
          | none => .ok true
    | _ => .ok false

private def conContainsMonoChannel (ctx : OwnCtx) (sp : Span) (tyName : String) :
    Except OwnershipError Bool :=
  match ctx.tenv.findRecord tyName with
  | some rinfo =>
    rinfo.fields.foldlM (fun acc (_, rawFty) =>
      if acc then .ok true else tyContainsMonoChannel 128 ctx sp [tyName] rawFty) false
  | none =>
    match ctx.tenv.findAdt tyName with
    | some adt =>
      adt.ctors.foldlM (fun acc c =>
        if acc then .ok true
        else c.fieldTys.foldlM (fun acc2 rawFty =>
          if acc2 then .ok true else tyContainsMonoChannel 128 ctx sp [tyName] rawFty) false) false
    | none => .ok true

/-- Pair every lifetime name written in `t` with the region standing for it in `rty`. -/
private def lifetimeRegions (fuel : Nat) (file : String) (sp : Span) (s : Subst) (t : InferTy) (rty : RTy) :
    Except OwnershipError (List (String × RegionId)) :=
  match fuel with
  | 0 => .error { file := file, span := sp, message := "region-flow lifetime pairing exceeded maximum type depth" }
  | fuel' + 1 =>
    let pairs (ts : List InferTy) (rs : List RTy) : Except OwnershipError (List (String × RegionId)) :=
      (ts.zip rs).foldlM (fun acc (t, r) => do .ok (acc ++ (<- lifetimeRegions fuel' file sp s t r))) []
    match applySubst s t, rty with
    | .borrow lt inner, .borrow r ri | .slice lt inner, .slice r ri => do
      .ok ((lt, r) :: (<- lifetimeRegions fuel' file sp s inner ri))
    | .strSlice lt, .strSlice r => .ok [(lt, r)]
    | .array e, .array r | .box e, .box r | .arena e, .arena r | .slotMap e, .slotMap r
    | .compactSlotMap e, .compactSlotMap r | .gcArena e, .gcArena r | .sender e, .sender r
    | .receiver e, .receiver r | .reply e, .reply r | .awaiter e, .awaiter r => lifetimeRegions fuel' file sp s e r
    | .secondaryMap k v, .secondaryMap rk rv | .compactSecondaryMap k v, .compactSecondaryMap rk rv
    | .reqSender k v, .reqSender rk rv | .reqReceiver k v, .reqReceiver rk rv => pairs [k, v] [rk, rv]
    | .tuple es, .tuple rs => pairs es rs
    | .con _ lts args, .con _ rs rargs _ => do .ok (lts.zip rs ++ (<- pairs args rargs))
    | .fn ps r _, .fn _ rps rr _ _ => pairs (ps ++ [r]) (rps ++ [rr])
    | _, _ => .ok []

/-- Allocate a fresh structural `RTy` matching resolved `ty`, with fresh `RegionId`s for every
    borrow, closure capture, nominal lifetime, and nominal monomorphic closure subset. -/
private def freshRTy (fuel : Nat) (ctx : OwnCtx) (sp : Span) (ty : InferTy) : RegionM RTy := do
  match fuel with
  | 0 => throw { file := ctx.file, span := sp, message := "region-flow analysis exceeded maximum type depth" }
  | fuel' + 1 =>
    match applySubst ctx.subst ty with
    | .int | .int32 | .uint32 | .uint64 | .byte | .float | .float32 | .vec2 | .vec3 | .vec4
    | .bool | .char | .string | .unit | .console | .file | .scope
    | .arenaId _ | .slotId _ | .compactSlotId _ | .gcId _ | .tVar _ => pure .scalar
    | .borrow _ inner => pure (.borrow (<- freshRegion) (<- freshRTy fuel' ctx sp inner))
    | .array e => pure (.array (<- freshRTy fuel' ctx sp e))
    | .slice _ e => pure (.slice (<- freshRegion) (<- freshRTy fuel' ctx sp e))
    | .strSlice _ => pure (.strSlice (<- freshRegion))
    | .box e => pure (.box (<- freshRTy fuel' ctx sp e))
    | .arena e => pure (.arena (<- freshRTy fuel' ctx sp e))
    | .slotMap e => pure (.slotMap (<- freshRTy fuel' ctx sp e))
    | .compactSlotMap e => pure (.compactSlotMap (<- freshRTy fuel' ctx sp e))
    | .secondaryMap k v => pure (.secondaryMap (<- freshRTy fuel' ctx sp k) (<- freshRTy fuel' ctx sp v))
    | .compactSecondaryMap k v => pure (.compactSecondaryMap (<- freshRTy fuel' ctx sp k) (<- freshRTy fuel' ctx sp v))
    | .gcArena e => pure (.gcArena (<- freshRTy fuel' ctx sp e))
    | .sender e => pure (.sender (<- freshRTy fuel' ctx sp e))
    | .receiver e => pure (.receiver (<- freshRTy fuel' ctx sp e))
    | .reply e => pure (.reply (<- freshRTy fuel' ctx sp e))
    | .awaiter e => pure (.awaiter (<- freshRTy fuel' ctx sp e))
    | .reqSender q r => pure (.reqSender (<- freshRTy fuel' ctx sp q) (<- freshRTy fuel' ctx sp r))
    | .reqReceiver q r => pure (.reqReceiver (<- freshRTy fuel' ctx sp q) (<- freshRTy fuel' ctx sp r))
    | .tuple es => pure (.tuple (<- es.mapM (freshRTy fuel' ctx sp)))
    | .con name lts args =>
      let rLts <- lts.mapM (fun _ => freshRegion)
      let argRTys <- args.mapM (freshRTy fuel' ctx sp)
      let subsets <- liftRegion (monoFnLifetimeSubsets 128 ctx sp [] name)
      let extraCaps <- subsets.mapM (fun idxs => do pure (idxs, <- freshRegion))
      pure (.con name rLts argRTys extraCaps)
    | .fn ps r hrLts =>
      let cap <- freshRegion
      let pRTys <- ps.mapM (freshRTy fuel' ctx sp)
      let rRTy <- freshRTy fuel' ctx sp r
      -- Nothing is known about this closure's body, so assume its result may hold what it was given.
      let paramRs <- liftRegion (lifetimeRegions 256 ctx.file sp ctx.subst (.tuple ps) (.tuple pRTys))
      let retRs <- liftRegion (lifetimeRegions 256 ctx.file sp ctx.subst r rRTy)
      for (rLt, rR) in retRs do
        let same := paramRs.filter (fun (pLt, _) => pLt == rLt)
        let isDeclared := !rLt.startsWith "_" && !hrLts.contains rLt
        for (_, pR) in (if same.isEmpty && !isDeclared then paramRs else same) do addEdge pR rR
      pure (.fn cap pRTys rRTy)

/-- Seed a function's parameter (`isSink = false`) or return (`isSink = true`) signature into an `RTy`,
    adding sources on positive positions, sinks on negative positions (flipping polarity on `.fn` params),
    both sources + sinks inside invariant channel endpoints, and skolemizing / re-instantiating HRTB `hrLts`. -/
private def namedRTy (fuel : Nat) (ctx : OwnCtx) (sp : Span)
    (isSink : Bool) (isInv : Bool) (enclosingFnRetLts : List String) (inFnParam : Bool)
    (ty : InferTy) (skolemMap : List (String × String) := [])
    (freshMap : List (String × RegionId) := []) : RegionM RTy := do
  match fuel with
  | 0 => throw { file := ctx.file, span := sp, message := "region-flow signature seeding exceeded maximum type depth" }
  | fuel' + 1 =>
    let resTy := applySubst ctx.subst ty
    let resolveAndSeed (lt : String) (effInv : Bool) : RegionM RegionId := do
      match freshMap.find? (fun (k, _) => k == lt) with
      | some (_, rExisting) => pure rExisting
      | none =>
        let r <- freshRegion
        let effLt := match skolemMap.find? (fun (k, _) => k == lt) with | some (_, sk) => sk | none => lt
        let isSk := effLt.startsWith "_hrtb_"
        if effInv then
          addSource r effLt
          if !(inFnParam && lt.startsWith "_elid" && !isSk && !enclosingFnRetLts.contains lt) then
            addSink { region := r, allowedLts := [effLt], isFnCap := false, allowOuterNonHrtb := isSk, span := sp }
        else if !isSink then
          addSource r effLt
        else if !(inFnParam && lt.startsWith "_elid" && !isSk && !enclosingFnRetLts.contains lt) then
          addSink { region := r, allowedLts := [effLt], isFnCap := false, allowOuterNonHrtb := isSk, span := sp }
        pure r
    match resTy with
    | .int | .int32 | .uint32 | .uint64 | .byte | .float | .float32 | .vec2 | .vec3 | .vec4
    | .bool | .char | .string | .unit | .console | .file | .scope
    | .arenaId _ | .slotId _ | .compactSlotId _ | .gcId _ | .tVar _ => pure .scalar
    | .borrow lt inner =>
      let r <- resolveAndSeed lt isInv
      pure (.borrow r (<- namedRTy fuel' ctx sp isSink isInv enclosingFnRetLts inFnParam inner skolemMap freshMap))
    | .slice lt elem =>
      let r <- resolveAndSeed lt isInv
      pure (.slice r (<- namedRTy fuel' ctx sp isSink isInv enclosingFnRetLts inFnParam elem skolemMap freshMap))
    | .strSlice lt =>
      let r <- resolveAndSeed lt isInv
      pure (.strSlice r)
    | .array e => pure (.array (<- namedRTy fuel' ctx sp isSink isInv enclosingFnRetLts inFnParam e skolemMap freshMap))
    | .box e => pure (.box (<- namedRTy fuel' ctx sp isSink isInv enclosingFnRetLts inFnParam e skolemMap freshMap))
    | .arena e => pure (.arena (<- namedRTy fuel' ctx sp isSink isInv enclosingFnRetLts inFnParam e skolemMap freshMap))
    | .slotMap e => pure (.slotMap (<- namedRTy fuel' ctx sp isSink isInv enclosingFnRetLts inFnParam e skolemMap freshMap))
    | .compactSlotMap e => pure (.compactSlotMap (<- namedRTy fuel' ctx sp isSink isInv enclosingFnRetLts inFnParam e skolemMap freshMap))
    | .secondaryMap k v =>
      pure (.secondaryMap (<- namedRTy fuel' ctx sp isSink isInv enclosingFnRetLts inFnParam k skolemMap freshMap)
                          (<- namedRTy fuel' ctx sp isSink isInv enclosingFnRetLts inFnParam v skolemMap freshMap))
    | .compactSecondaryMap k v =>
      pure (.compactSecondaryMap (<- namedRTy fuel' ctx sp isSink isInv enclosingFnRetLts inFnParam k skolemMap freshMap)
                                 (<- namedRTy fuel' ctx sp isSink isInv enclosingFnRetLts inFnParam v skolemMap freshMap))
    | .gcArena e => pure (.gcArena (<- namedRTy fuel' ctx sp isSink isInv enclosingFnRetLts inFnParam e skolemMap freshMap))
    | .sender e => pure (.sender (<- namedRTy fuel' ctx sp isSink true enclosingFnRetLts inFnParam e skolemMap freshMap))
    | .receiver e => pure (.receiver (<- namedRTy fuel' ctx sp isSink true enclosingFnRetLts inFnParam e skolemMap freshMap))
    | .reply e => pure (.reply (<- namedRTy fuel' ctx sp isSink true enclosingFnRetLts inFnParam e skolemMap freshMap))
    | .awaiter e => pure (.awaiter (<- namedRTy fuel' ctx sp isSink true enclosingFnRetLts inFnParam e skolemMap freshMap))
    | .reqSender q r =>
      pure (.reqSender (<- namedRTy fuel' ctx sp isSink true enclosingFnRetLts inFnParam q skolemMap freshMap)
                       (<- namedRTy fuel' ctx sp isSink true enclosingFnRetLts inFnParam r skolemMap freshMap))
    | .reqReceiver q r =>
      pure (.reqReceiver (<- namedRTy fuel' ctx sp isSink true enclosingFnRetLts inFnParam q skolemMap freshMap)
                         (<- namedRTy fuel' ctx sp isSink true enclosingFnRetLts inFnParam r skolemMap freshMap))
    | .tuple es =>
      pure (.tuple (<- es.mapM (fun e => namedRTy fuel' ctx sp isSink isInv enclosingFnRetLts inFnParam e skolemMap freshMap)))
    | .con name lts args =>
      let hasChan <- liftRegion (conContainsMonoChannel ctx sp name)
      let effInv := isInv || hasChan
      let rLts <- lts.mapM fun lt => resolveAndSeed lt effInv
      let argRTys <- args.mapM (fun a => namedRTy fuel' ctx sp isSink effInv enclosingFnRetLts inFnParam a skolemMap freshMap)
      let subsets <- liftRegion (monoFnLifetimeSubsets 128 ctx sp [] name)
      let extraCaps <- subsets.mapM fun idxs => do
        let capR <- freshRegion
        let allowed := idxs.filterMap (fun i => lts[i]?)
        if !isSink || effInv then
          for lt in allowed do
            let effLt := match skolemMap.find? (fun (k, _) => k == lt) with | some (_, sk) => sk | none => lt
            addSource capR effLt
        if isSink || effInv then
          let mappedAllowed := allowed.map fun lt =>
            match skolemMap.find? (fun (k, _) => k == lt) with | some (_, sk) => sk | none => lt
          addSink { region := capR, allowedLts := mappedAllowed, isFnCap := true, span := sp }
        pure (idxs, capR)
      pure (.con name rLts argRTys extraCaps)
    | .fn ps r hrLts =>
      let cap <- freshRegion
      let declLts <- liftRegion (extractBorrowLifetimesChecked 256 ctx.file sp ctx.subst resTy)
      let mappedDecl := declLts.map fun lt =>
        match skolemMap.find? (fun (k, _) => k == lt) with | some (_, sk) => sk | none => lt
      if !isSink || isInv then
        for lt in mappedDecl do
          addSource cap lt
      if isSink || isInv then
        addSink { region := cap, allowedLts := mappedDecl, isFnCap := true, span := sp }
      let retLts <- liftRegion (extractBorrowLifetimesChecked 256 ctx.file sp ctx.subst r)
      if !hrLts.isEmpty then
        if !isSink && !isInv then
          let mut fm := freshMap
          for h in hrLts do
            let rh <- freshRegion
            fm := (h, rh) :: fm
          let pRTys <- ps.mapM (fun p => namedRTy fuel' ctx sp (!isSink) isInv retLts true p skolemMap fm)
          let rRTy <- namedRTy fuel' ctx sp isSink isInv enclosingFnRetLts false r skolemMap fm
          pure (.fn cap pRTys rRTy)
        else
          let mut skm := skolemMap
          let mut newSks : List String := []
          for h in hrLts do
            let skId <- freshRegion
            let skName := s!"_hrtb_{skId}"
            skm := (h, skName) :: skm
            newSks := skName :: newSks
          let pRTys <- ps.mapM (fun p => namedRTy fuel' ctx sp (!isSink) isInv retLts true p skm freshMap)
          let rRTy <- namedRTy fuel' ctx sp isSink isInv enclosingFnRetLts false r skm freshMap
          pure (.fn cap pRTys rRTy [] newSks)
      else
        let pRTys <- ps.mapM (fun p => namedRTy fuel' ctx sp (!isSink) isInv retLts true p skolemMap freshMap)
        let rRTy <- namedRTy fuel' ctx sp isSink isInv enclosingFnRetLts false r skolemMap freshMap
        pure (.fn cap pRTys rRTy)

/-- Collect all `RegionId`s at positive (`pos = true`) polarity in an `RTy`, flipping polarity
    across contravariant `.fn` params (so calling a closure param never pollutes a capturing lambda
    with past arguments passed to that param!). -/
private def collectRegionsAtPolarity (fuel : Nat) (file : String) (sp : Span)
    (pos : Bool) (rty : RTy) : Except OwnershipError (List RegionId) :=
  match fuel with
  | 0 => .error { file := file, span := sp, message := "region-capture collection exceeded maximum type depth" }
  | fuel' + 1 =>
    match rty with
    | .scalar => .ok []
    | .borrow r inner | .slice r inner => do
      let rest <- collectRegionsAtPolarity fuel' file sp pos inner
      .ok (if pos then r :: rest else rest)
    | .strSlice r => .ok (if pos then [r] else [])
    | .array e | .box e | .arena e | .slotMap e | .compactSlotMap e | .gcArena e =>
      collectRegionsAtPolarity fuel' file sp pos e
    | .secondaryMap _ v | .compactSecondaryMap _ v =>
      collectRegionsAtPolarity fuel' file sp pos v
    | .sender e | .receiver e | .reply e | .awaiter e =>
      collectRegionsAtPolarity fuel' file sp true e
    | .reqSender q r | .reqReceiver q r => do
      let rq <- collectRegionsAtPolarity fuel' file sp true q
      let rr <- collectRegionsAtPolarity fuel' file sp true r
      .ok (rq ++ rr)
    | .tuple es =>
      es.foldlM (fun acc e => do .ok (acc ++ (<- collectRegionsAtPolarity fuel' file sp pos e))) []
    | .con _ lts args extraCaps => do
      let argRs <- args.foldlM (fun acc a => do
        .ok (acc ++ (<- collectRegionsAtPolarity fuel' file sp pos a))) []
      let capRs := extraCaps.map Prod.snd
      .ok (if pos then lts ++ capRs ++ argRs else argRs)
    | .fn cap ps r _ _ => do
      let pRs <- ps.foldlM (fun acc p => do
        .ok (acc ++ (<- collectRegionsAtPolarity fuel' file sp (!pos) p))) []
      let rRs <- collectRegionsAtPolarity fuel' file sp pos r
      .ok (if pos then cap :: (pRs ++ rRs) else (pRs ++ rRs))

/-- Collect all negative or invariant `RegionId`s reachable inside `rty`, including nominal types
    containing monomorphic channels (used to prevent HRTB skolems from escaping into captured state). -/
private def collectNegativeAndInvRegions (fuel : Nat) (ctx : OwnCtx) (sp : Span)
    (pos : Bool) (rty : RTy) : Except OwnershipError (List RegionId) :=
  match fuel with
  | 0 => .error { file := ctx.file, span := sp, message := "region-capture collection exceeded maximum type depth" }
  | fuel' + 1 =>
    match rty with
    | .scalar => .ok []
    | .borrow r inner | .slice r inner => do
      let rest <- collectNegativeAndInvRegions fuel' ctx sp pos inner
      .ok (if pos then r :: rest else rest)
    | .strSlice r => .ok (if pos then [r] else [])
    | .array e | .box e | .arena e | .slotMap e | .compactSlotMap e | .gcArena e =>
      collectNegativeAndInvRegions fuel' ctx sp pos e
    | .secondaryMap _ v | .compactSecondaryMap _ v =>
      collectNegativeAndInvRegions fuel' ctx sp pos v
    | .sender e | .receiver e | .reply e | .awaiter e =>
      collectNegativeAndInvRegions fuel' ctx sp true e
    | .reqSender q r | .reqReceiver q r => do
      let rq <- collectNegativeAndInvRegions fuel' ctx sp true q
      let rr <- collectNegativeAndInvRegions fuel' ctx sp true r
      .ok (rq ++ rr)
    | .tuple es =>
      es.foldlM (fun acc e => do .ok (acc ++ (<- collectNegativeAndInvRegions fuel' ctx sp pos e))) []
    | .con name lts args extraCaps => do
      let hasChan <- conContainsMonoChannel ctx sp name
      let effPos := pos || hasChan
      let argRs <- args.foldlM (fun acc a => do
        .ok (acc ++ (<- collectNegativeAndInvRegions fuel' ctx sp effPos a))) []
      let capRs := extraCaps.map Prod.snd
      .ok (if effPos then lts ++ capRs ++ argRs else argRs)
    | .fn cap ps r capNeg _ => do
      let pRs <- ps.foldlM (fun acc p => do
        .ok (acc ++ (<- collectNegativeAndInvRegions fuel' ctx sp (!pos) p))) []
      let rRs <- collectNegativeAndInvRegions fuel' ctx sp pos r
      .ok (if pos then cap :: (pRs ++ rRs) else (capNeg ++ pRs ++ rRs))

/-- Directed structural subtyping constraint `src <: dst` in the region-flow graph.
    Covariant on data & `.fn` returns, contravariant on `.fn` params, invariant on channels. -/
private def addSubFlow (fuel : Nat) (ctx : OwnCtx) (sp : Span) (src dst : RTy) : RegionM Unit := do
  match fuel with
  | 0 => throw { file := ctx.file, span := sp, message := "region-flow constraint generation exceeded maximum type depth" }
  | fuel' + 1 =>
    match src, dst with
    | .scalar, .scalar => pure ()
    | .borrow r1 i1, .borrow r2 i2 | .slice r1 i1, .slice r2 i2 =>
      addEdge r1 r2
      addSubFlow fuel' ctx sp i1 i2
    | .strSlice r1, .strSlice r2 =>
      addEdge r1 r2
    | .array e1, .array e2 | .box e1, .box e2 | .arena e1, .arena e2
    | .slotMap e1, .slotMap e2 | .compactSlotMap e1, .compactSlotMap e2 | .gcArena e1, .gcArena e2 =>
      addSubFlow fuel' ctx sp e1 e2
    | .secondaryMap k1 v1, .secondaryMap k2 v2
    | .compactSecondaryMap k1 v1, .compactSecondaryMap k2 v2 =>
      addSubFlow fuel' ctx sp k1 k2
      addSubFlow fuel' ctx sp v1 v2
    | .sender e1, .sender e2 | .receiver e1, .receiver e2
    | .reply e1, .reply e2 | .awaiter e1, .awaiter e2 =>
      addSubFlow fuel' ctx sp e1 e2
      addSubFlow fuel' ctx sp e2 e1
    | .reqSender q1 r1, .reqSender q2 r2 | .reqReceiver q1 r1, .reqReceiver q2 r2 =>
      addSubFlow fuel' ctx sp q1 q2
      addSubFlow fuel' ctx sp q2 q1
      addSubFlow fuel' ctx sp r1 r2
      addSubFlow fuel' ctx sp r2 r1
    | .tuple es1, .tuple es2 =>
      if es1.length != es2.length then
        throw { file := ctx.file, span := sp, message := "internal region-flow tuple arity mismatch" }
      for (e1, e2) in es1.zip es2 do
        addSubFlow fuel' ctx sp e1 e2
    | .con n1 l1 a1 c1, .con n2 l2 a2 c2 =>
      if n1 != n2 || l1.length != l2.length || a1.length != a2.length then
        throw { file := ctx.file, span := sp, message := s!"internal region-flow nominal type mismatch (`{n1}` vs `{n2}`)" }
      let isInv <- liftRegion (conContainsMonoChannel ctx sp n1)
      for (x, y) in l1.zip l2 do
        addEdge x y
        if isInv then addEdge y x
      for (x, y) in a1.zip a2 do
        addSubFlow fuel' ctx sp x y
        if isInv then addSubFlow fuel' ctx sp y x
      for (k1, r1) in c1 do
        match c2.find? (fun (k2, _) => k2 == k1) with
        | some (_, r2) =>
          addEdge r1 r2
          if isInv then addEdge r2 r1
        | none =>
          throw { file := ctx.file, span := sp, message := s!"internal region-flow closure-subset mismatch on `{n1}`" }
    | .fn cap1 ps1 r1 capNeg1 _, .fn cap2 ps2 r2 _ negSks2 =>
      if ps1.length != ps2.length then
        throw { file := ctx.file, span := sp, message := "internal region-flow function arity mismatch" }
      addEdge cap1 cap2
      if !negSks2.isEmpty then
        for rNeg in capNeg1 do
          addSink { region := rNeg, allowedLts := [], forbiddenLts := negSks2, onlyForbid := true, isFnCap := false, span := sp }
      for (p1, p2) in ps1.zip ps2 do
        addSubFlow fuel' ctx sp p2 p1
      addSubFlow fuel' ctx sp r1 r2
    | _, _ =>
      throw { file := ctx.file, span := sp, message := "internal region-flow structural shape mismatch" }

/-- Instantiate a nominal record/ADT field's raw `InferTy` into an `RTy` wired directly into
    the enclosing `.con`'s lifetime `RegionId`s (`ltMap`), type-arg `RTy`s (`tvMap`), and
    monomorphic closure capture slots (`extraCaps`). -/
private def instFieldRTy (fuel : Nat) (ctx : OwnCtx) (sp : Span)
    (formalLts : List String) (ltMap : List (String × RegionId))
    (tvMap : List (Nat × RTy)) (extraCaps : List (List Nat × RegionId))
    (rawFty : InferTy) : RegionM RTy := do
  match fuel with
  | 0 => throw { file := ctx.file, span := sp, message := "region-flow field instantiation exceeded maximum type depth" }
  | fuel' + 1 =>
    match rawFty with
    | .int | .int32 | .uint32 | .uint64 | .byte | .float | .float32 | .vec2 | .vec3 | .vec4
    | .bool | .char | .string | .unit | .console | .file | .scope
    | .arenaId _ | .slotId _ | .compactSlotId _ | .gcId _ => pure .scalar
    | .tVar id =>
      match tvMap.find? (fun (k, _) => k == id) with
      | some (_, rty) => pure rty
      | none => freshRTy fuel' ctx sp (.tVar id)
    | .borrow lt inner =>
      let r <- match ltMap.find? (fun (k, _) => k == lt) with
        | some (_, r0) => pure r0
        | none => freshRegion
      pure (.borrow r (<- instFieldRTy fuel' ctx sp formalLts ltMap tvMap extraCaps inner))
    | .slice lt elem =>
      let r <- match ltMap.find? (fun (k, _) => k == lt) with
        | some (_, r0) => pure r0
        | none => freshRegion
      pure (.slice r (<- instFieldRTy fuel' ctx sp formalLts ltMap tvMap extraCaps elem))
    | .strSlice lt =>
      let r <- match ltMap.find? (fun (k, _) => k == lt) with
        | some (_, r0) => pure r0
        | none => freshRegion
      pure (.strSlice r)
    | .array e => pure (.array (<- instFieldRTy fuel' ctx sp formalLts ltMap tvMap extraCaps e))
    | .box e => pure (.box (<- instFieldRTy fuel' ctx sp formalLts ltMap tvMap extraCaps e))
    | .arena e => pure (.arena (<- instFieldRTy fuel' ctx sp formalLts ltMap tvMap extraCaps e))
    | .slotMap e => pure (.slotMap (<- instFieldRTy fuel' ctx sp formalLts ltMap tvMap extraCaps e))
    | .compactSlotMap e => pure (.compactSlotMap (<- instFieldRTy fuel' ctx sp formalLts ltMap tvMap extraCaps e))
    | .secondaryMap k v =>
      pure (.secondaryMap (<- instFieldRTy fuel' ctx sp formalLts ltMap tvMap extraCaps k)
                          (<- instFieldRTy fuel' ctx sp formalLts ltMap tvMap extraCaps v))
    | .compactSecondaryMap k v =>
      pure (.compactSecondaryMap (<- instFieldRTy fuel' ctx sp formalLts ltMap tvMap extraCaps k)
                                 (<- instFieldRTy fuel' ctx sp formalLts ltMap tvMap extraCaps v))
    | .gcArena e => pure (.gcArena (<- instFieldRTy fuel' ctx sp formalLts ltMap tvMap extraCaps e))
    | .sender e => pure (.sender (<- instFieldRTy fuel' ctx sp formalLts ltMap tvMap extraCaps e))
    | .receiver e => pure (.receiver (<- instFieldRTy fuel' ctx sp formalLts ltMap tvMap extraCaps e))
    | .reply e => pure (.reply (<- instFieldRTy fuel' ctx sp formalLts ltMap tvMap extraCaps e))
    | .awaiter e => pure (.awaiter (<- instFieldRTy fuel' ctx sp formalLts ltMap tvMap extraCaps e))
    | .reqSender q r =>
      pure (.reqSender (<- instFieldRTy fuel' ctx sp formalLts ltMap tvMap extraCaps q)
                       (<- instFieldRTy fuel' ctx sp formalLts ltMap tvMap extraCaps r))
    | .reqReceiver q r =>
      pure (.reqReceiver (<- instFieldRTy fuel' ctx sp formalLts ltMap tvMap extraCaps q)
                         (<- instFieldRTy fuel' ctx sp formalLts ltMap tvMap extraCaps r))
    | .tuple es =>
      pure (.tuple (<- es.mapM (instFieldRTy fuel' ctx sp formalLts ltMap tvMap extraCaps)))
    | .fn ps r hrLts =>
      let ltsInFn <- liftRegion (extractBorrowLifetimesRawChecked 256 ctx.file sp (.fn ps r hrLts))
      let idxs := normalizeNatSet (ltsInFn.filterMap (fun lt => formalLts.findIdx? (· == lt)))
      let cap <- match extraCaps.find? (fun (k, _) => k == idxs) with
        | some (_, c) => pure c
        | none => freshRegion
      -- A higher-ranked lifetime links the closure's own parameters and result.
      let mut ltMap := ltMap
      for h in hrLts do ltMap := (h, <- freshRegion) :: ltMap
      let pRTys <- ps.mapM (instFieldRTy fuel' ctx sp formalLts ltMap tvMap extraCaps)
      let rRTy <- instFieldRTy fuel' ctx sp formalLts ltMap tvMap extraCaps r
      pure (.fn cap pRTys rRTy)
    | .con subName subLts subArgs =>
      let rLts <- subLts.mapM fun slt =>
        match ltMap.find? (fun (k, _) => k == slt) with
        | some (_, r0) => pure r0
        | none => freshRegion
      let argRTys <- subArgs.mapM (instFieldRTy fuel' ctx sp formalLts ltMap tvMap extraCaps)
      let subSubsets <- liftRegion (monoFnLifetimeSubsets 128 ctx sp [] subName)
      let subExtraCaps <- subSubsets.mapM fun subIdxs => do
        let parentIdxs := normalizeNatSet (subIdxs.filterMap fun j =>
          match subLts[j]? with
          | some slt => formalLts.findIdx? (· == slt)
          | none => none)
        let cap <- match extraCaps.find? (fun (k, _) => k == parentIdxs) with
          | some (_, c) => pure c
          | none => freshRegion
        pure (subIdxs, cap)
      pure (.con subName rLts argRTys subExtraCaps)

private structure CallInstLocal where
  ltMap : List (String × RegionId) := []
  tvMap : List (Nat × RTy) := []
  inCaps : List (RegionId × List String) := []
  outCaps : List (RegionId × List String) := []

/-- Instantiate a scheme-instantiated global (`.topRef`/`.builtinRef`/`.foreignRef`/
    `.derivedCompareRef`) into an `RTy` with fresh local `ltMap` and `tvMap`, routing monomorphic
    input closure/tvar captures to output closures whenever `L_pos(F_in) ⊆ L_all(F_out)`. -/
private def instCallRTy (fuel : Nat) (ctx : OwnCtx) (sp : Span) (rawTy : InferTy) : RegionM RTy := do
  let rec go (f : Nat) (isOut : Bool) (isInv : Bool) (skDepth : Nat) (skMap : List (String × String × Nat)) (t : InferTy) (loc : CallInstLocal) :
      RegionM (RTy × CallInstLocal) := do
    let allSks := skMap.map (fun (_, sk, _) => sk)
    let resolveCallLt (flt : String) (effInv : Bool) (curLoc : CallInstLocal) : RegionM (RegionId × CallInstLocal) := do
      match skMap.find? (fun (k, _, _) => k == flt) with
      | some (_, sk, d) =>
        let r <- freshRegion
        if isOut || effInv then
          addSource r sk
        if !isOut || effInv then
          let forbid := skMap.filterMap (fun (_, sk', d') => if d' >= d && sk' != sk then some sk' else none)
          addSink { region := r, allowedLts := [], forbiddenLts := forbid, onlyForbid := true, isFnCap := false, span := sp }
        pure (r, curLoc)
      | none =>
        let (r, nextLoc) <-
          match curLoc.ltMap.find? (fun (k, _) => k == flt) with
          | some (_, existing) => pure (existing, curLoc)
          | none =>
            let fr <- freshRegion
            pure (fr, { curLoc with ltMap := (flt, fr) :: curLoc.ltMap })
        if (!isOut || effInv) && !allSks.isEmpty then
          addSink { region := r, allowedLts := [], forbiddenLts := allSks, onlyForbid := true, isFnCap := false, span := sp }
        pure (r, nextLoc)
    match f with
    | 0 => throw { file := ctx.file, span := sp, message := "region-flow call instantiation exceeded maximum type depth" }
    | f' + 1 =>
      match t with
      | .int | .int32 | .uint32 | .uint64 | .byte | .float | .float32 | .vec2 | .vec3 | .vec4
      | .bool | .char | .string | .unit | .console | .file | .scope
      | .arenaId _ | .slotId _ | .compactSlotId _ | .gcId _ => pure (.scalar, loc)
      | .tVar id =>
        let (rty, loc1) <-
          match loc.tvMap.find? (fun (k, _) => k == id) with
          | some (_, existing) => pure (existing, loc)
          | none =>
            let fresh <- freshRTy 256 ctx sp (.tVar id)
            pure (fresh, { loc with tvMap := (id, fresh) :: loc.tvMap })
        if !isOut || isInv then
          let posRs <- liftRegion (collectRegionsAtPolarity 256 ctx.file sp true rty)
          if !allSks.isEmpty then
            for rPos in posRs do
              addSink { region := rPos, allowedLts := [], forbiddenLts := allSks, onlyForbid := true, isFnCap := false, span := sp }
          if !isOut then
            let extraIn := posRs.map (fun r => (r, ([] : List String)))
            pure (rty, { loc1 with inCaps := extraIn ++ loc1.inCaps })
          else
            pure (rty, loc1)
        else
          pure (rty, loc1)
      | .borrow flt inner =>
        let (r, loc1) <- resolveCallLt flt isInv loc
        let (iRTy, loc2) <- go f' isOut isInv skDepth skMap inner loc1
        pure (.borrow r iRTy, loc2)
      | .slice flt elem =>
        let (r, loc1) <- resolveCallLt flt isInv loc
        let (eRTy, loc2) <- go f' isOut isInv skDepth skMap elem loc1
        pure (.slice r eRTy, loc2)
      | .strSlice flt =>
        let (r, loc1) <- resolveCallLt flt isInv loc
        pure (.strSlice r, loc1)
      | .array e =>
        let (er, l1) <- go f' isOut isInv skDepth skMap e loc; pure (.array er, l1)
      | .box e =>
        let (er, l1) <- go f' isOut isInv skDepth skMap e loc; pure (.box er, l1)
      | .arena e =>
        let (er, l1) <- go f' isOut isInv skDepth skMap e loc; pure (.arena er, l1)
      | .slotMap e =>
        let (er, l1) <- go f' isOut isInv skDepth skMap e loc; pure (.slotMap er, l1)
      | .compactSlotMap e =>
        let (er, l1) <- go f' isOut isInv skDepth skMap e loc; pure (.compactSlotMap er, l1)
      | .secondaryMap k v =>
        let (kr, l1) <- go f' isOut isInv skDepth skMap k loc
        let (vr, l2) <- go f' isOut isInv skDepth skMap v l1
        pure (.secondaryMap kr vr, l2)
      | .compactSecondaryMap k v =>
        let (kr, l1) <- go f' isOut isInv skDepth skMap k loc
        let (vr, l2) <- go f' isOut isInv skDepth skMap v l1
        pure (.compactSecondaryMap kr vr, l2)
      | .gcArena e =>
        let (er, l1) <- go f' isOut isInv skDepth skMap e loc; pure (.gcArena er, l1)
      | .sender e =>
        let (er, l1) <- go f' isOut true skDepth skMap e loc; pure (.sender er, l1)
      | .receiver e =>
        let (er, l1) <- go f' isOut true skDepth skMap e loc; pure (.receiver er, l1)
      | .reply e =>
        let (er, l1) <- go f' isOut true skDepth skMap e loc; pure (.reply er, l1)
      | .awaiter e =>
        let (er, l1) <- go f' isOut true skDepth skMap e loc; pure (.awaiter er, l1)
      | .reqSender q r =>
        let (qr, l1) <- go f' isOut true skDepth skMap q loc
        let (rr, l2) <- go f' isOut true skDepth skMap r l1
        pure (.reqSender qr rr, l2)
      | .reqReceiver q r =>
        let (qr, l1) <- go f' isOut true skDepth skMap q loc
        let (rr, l2) <- go f' isOut true skDepth skMap r l1
        pure (.reqReceiver qr rr, l2)
      | .tuple es =>
        let mut cur := loc
        let mut out : List RTy := []
        for e in es do
          let (er, l1) <- go f' isOut isInv skDepth skMap e cur
          cur := l1
          out := out ++ [er]
        pure (.tuple out, cur)
      | .con name flts fargs =>
        let hasChan <- liftRegion (conContainsMonoChannel ctx sp name)
        let effInv := isInv || hasChan
        let mut cur := loc
        let mut rLts : List RegionId := []
        for flt in flts do
          let (fr, l1) <- resolveCallLt flt effInv cur
          cur := l1
          rLts := rLts ++ [fr]
        let mut argRTys : List RTy := []
        for fa in fargs do
          let (ar, l1) <- go f' isOut effInv skDepth skMap fa cur
          cur := l1
          argRTys := argRTys ++ [ar]
        let subsets <- liftRegion (monoFnLifetimeSubsets 128 ctx sp [] name)
        let mut extraCaps : List (List Nat × RegionId) := []
        for idxs in subsets do
          let capR <- freshRegion
          let subLts := idxs.filterMap (fun i => flts[i]?)
          if !isOut then
            cur := { cur with inCaps := (capR, subLts) :: cur.inCaps }
          else
            -- A returned nominal value's monomorphic closure field may already capture any
            -- lifetime declared on that field (exact dual of `namedRTy`!).
            for i in idxs do
              if let some rLt := rLts[i]? then
                addEdge rLt capR
            cur := { cur with outCaps := (capR, subLts) :: cur.outCaps }
          extraCaps := extraCaps ++ [(idxs, capR)]
        pure (.con name rLts argRTys extraCaps, cur)
      | .fn ps r hrLts =>
        let cap <- freshRegion
        let mut cur := loc
        let allLts <- liftRegion (extractBorrowLifetimesRawChecked 256 ctx.file sp (.fn ps r hrLts))
        if !isOut then
          cur := { cur with inCaps := (cap, allLts) :: cur.inCaps }
          if !allSks.isEmpty then
            let forbidCap := skMap.filterMap (fun (orig, sk, _) => if allLts.contains orig then none else some sk)
            if !forbidCap.isEmpty then
              addSink { region := cap, allowedLts := [], forbiddenLts := forbidCap, onlyForbid := true, isFnCap := false, span := sp }
        else
          cur := { cur with outCaps := (cap, allLts) :: cur.outCaps }
        let mut skMap' := skMap
        let mut nextDepth := skDepth
        let mut newNegSks : List String := []
        if !isOut && !hrLts.isEmpty then
          nextDepth := skDepth + 1
          for h in hrLts do
            let skId <- freshRegion
            let skName := s!"_hrtb_{skId}"
            skMap' := (h, skName, nextDepth) :: skMap'
            newNegSks := skName :: newNegSks
        let mut pRTys : List RTy := []
        for p in ps do
          let (pr, l1) <- go f' (!isOut) isInv nextDepth skMap' p cur
          cur := l1
          pRTys := pRTys ++ [pr]
        let (rRTy, curEnd) <- go f' isOut isInv nextDepth skMap' r cur
        if isOut then
          -- A returned closure may already capture any lifetime declared in its own signature!
          for flt in allLts do
            if let some (_, rLt) := curEnd.ltMap.find? (fun (k, _) => k == flt) then
              addEdge rLt cap
        pure (.fn cap pRTys rRTy [] newNegSks, curEnd)
  match rawTy with
  | .fn paramTys retTy _ =>
    let topCap <- freshRegion
    let mut cur : CallInstLocal := {}
    let mut pRTys : List RTy := []
    for p in paramTys do
      let (pr, l1) <- go fuel false false 0 [] p cur
      cur := l1
      pRTys := pRTys ++ [pr]
    let (rRTy, curEnd) <- go fuel true false 0 [] retTy cur
    for (cIn, lIn) in curEnd.inCaps do
      for (cOut, lOut) in curEnd.outCaps do
        if lIn.all (fun lt => lOut.contains lt) then
          addEdge cIn cOut
    pure (.fn topCap pRTys rRTy)
  | other =>
    let (rty, _) <- go fuel true false 0 [] other {}
    pure rty

private def peelRTyBorrows (fuel : Nat) (rty : RTy) : Option RegionId × RTy :=
  match fuel with
  | 0 => (none, rty)
  | fuel' + 1 =>
    match rty with
    | .borrow r inner =>
      let (innerR?, base) := peelRTyBorrows fuel' inner
      (match innerR? with | some r' => some r' | none => some r, base)
    | other => (none, other)

private def rtyBorrowDepth : RTy -> Nat
  | .borrow _ inner => 1 + rtyBorrowDepth inner
  | _ => 0

private def inferTyBorrowDepth (fuel : Nat) (s : Subst) (t : InferTy) : Nat :=
  match fuel with
  | 0 => 0
  | fuel' + 1 =>
    match applySubst s t with
    | .borrow _ inner => 1 + inferTyBorrowDepth fuel' s inner
    | _ => 0

private def tpatTy? : TPat -> Option InferTy
  | .wild t _ | .var _ t _ | .tuple _ t _ | .ctor _ _ _ _ t _ | .record _ _ _ _ t _ => some t
  | _ => none

private def wrapIfBorrowedProj (ctx : OwnCtx) (effR? : Option RegionId)
    (targetTy : InferTy) (baseRTy : RTy) : RTy :=
  match effR? with
  | none => baseRTy
  | some r =>
    if inferTyBorrowDepth 64 ctx.subst targetTy > rtyBorrowDepth baseRTy then
      .borrow r baseRTy
    else
      baseRTy

/-- Bind pattern variables of `pat` against `val : RTy`, faithfully mirroring `TypeCheck.checkPat`'s
    auto-deref borrow projection (`wrapIfBorrowedProj`). Strictly fail-closed on fuel/shape error. -/
private def bindTPatRTy (fuel : Nat) (ctx : OwnCtx) (sp : Span)
    (inBorrowR? : Option RegionId) (pat : TPat) (val : RTy) :
    RegionM (List (String × RTy)) := do
  match fuel with
  | 0 => throw { file := ctx.file, span := sp, message := "region-flow pattern binding exceeded maximum pattern depth" }
  | fuel' + 1 =>
    let (peeledR?, matchVal) := peelRTyBorrows 64 val
    let effR? := match peeledR? with | some r => some r | none => inBorrowR?
    match pat with
    | .wild _ _ | .boolLit _ _ | .intLit _ _ | .fixedIntLit _ _ _ | .charLit _ _ | .unitLit _ => pure []
    | .var name _ _ => pure [(name, val)]
    | .tuple ps _ _ =>
      match matchVal with
      | .tuple es =>
        if ps.length != es.length then
          throw { file := ctx.file, span := sp, message := "internal region-flow tuple pattern arity mismatch" }
        let mut out : List (String × RTy) := []
        for (p, eRTy) in ps.zip es do
          let subVal := match tpatTy? p with
            | some pty => wrapIfBorrowedProj ctx effR? pty eRTy
            | none => eRTy
          out := (<- bindTPatRTy fuel' ctx sp effR? p subVal) ++ out
        pure out
      | _ => throw { file := ctx.file, span := sp, message := "internal region-flow tuple pattern shape mismatch" }
    | .ctor cname typeName _ ps _ _ =>
      match matchVal with
      | .con an lts args extraCaps =>
        if an != typeName then
          throw { file := ctx.file, span := sp, message := s!"internal region-flow constructor pattern type mismatch (`{an}` vs `{typeName}`)" }
        match ctx.tenv.findAdt typeName with
        | none => throw { file := ctx.file, span := sp, message := s!"internal region-flow unknown ADT `{typeName}`" }
        | some adt =>
          match adt.ctors.find? (fun c => c.name == cname) with
          | none => throw { file := ctx.file, span := sp, message := s!"internal region-flow unknown constructor `{cname}`" }
          | some cinfo =>
            if ps.length != cinfo.fieldTys.length then
              throw { file := ctx.file, span := sp, message := s!"internal region-flow constructor `{cname}` arity mismatch" }
            let ltMap := cinfo.lifetimeParams.zip lts
            let tvMap := cinfo.typeParams.zip args
            let mut out : List (String × RTy) := []
            for (p, rawFty) in ps.zip cinfo.fieldTys do
              let fRTy <- instFieldRTy 256 ctx sp cinfo.lifetimeParams ltMap tvMap extraCaps rawFty
              let subVal := match tpatTy? p with
                | some pty => wrapIfBorrowedProj ctx effR? pty fRTy
                | none => fRTy
              out := (<- bindTPatRTy fuel' ctx sp effR? p subVal) ++ out
            pure out
      | _ => throw { file := ctx.file, span := sp, message := "internal region-flow constructor pattern shape mismatch" }
    | .record rname _ fs _ _ _ =>
      match matchVal with
      | .con rn lts args extraCaps =>
        if rn != rname then
          throw { file := ctx.file, span := sp, message := s!"internal region-flow record pattern type mismatch (`{rn}` vs `{rname}`)" }
        match ctx.tenv.findRecord rname with
        | none => throw { file := ctx.file, span := sp, message := s!"internal region-flow unknown record `{rname}`" }
        | some rinfo =>
          let ltMap := rinfo.lifetimeParams.zip lts
          let tvMap := rinfo.typeParams.zip args
          let mut out : List (String × RTy) := []
          for (_, fidx, fpat) in fs do
            match rinfo.fields[fidx]? with
            | none => throw { file := ctx.file, span := sp, message := s!"internal region-flow invalid field index {fidx} on `{rname}`" }
            | some (_, rawFty) =>
              let fRTy <- instFieldRTy 256 ctx sp rinfo.lifetimeParams ltMap tvMap extraCaps rawFty
              let subVal := match tpatTy? fpat with
                | some pty => wrapIfBorrowedProj ctx effR? pty fRTy
                | none => fRTy
              out := (<- bindTPatRTy fuel' ctx sp effR? fpat subVal) ++ out
          pure out
      | _ => throw { file := ctx.file, span := sp, message := "internal region-flow record pattern shape mismatch" }

/-- Recursively apply arbitrary-depth record updates (`{ o | a.b.c = val }`) in region-flow space:
    overwritten leaf fields take ONLY the new value's regions (allowing valid un-swaps!),
    unmodified fields copy from the base record, and partially updated sub-records recurse cleanly. -/
private def applyRecordUpdatesRTy (fuel : Nat) (ctx : OwnCtx) (sp : Span)
    (curRTy : RTy) (curRecName : String) (curTy : InferTy)
    (upds : List (List ResolvedFieldStep × RTy)) : RegionM RTy := do
  match fuel with
  | 0 => throw { file := ctx.file, span := sp, message := "region-flow nested record update exceeded maximum depth" }
  | fuel' + 1 =>
    if (vecDim? curRecName).isSome then return .scalar
    let newRTy <- freshRTy 256 ctx sp curTy
    match curRTy, newRTy with
    | .con rn1 lts1 args1 caps1, .con rn2 lts2 args2 caps2 =>
      if rn1 != curRecName || rn2 != curRecName then
        throw { file := ctx.file, span := sp, message := s!"internal region-flow record update type mismatch (`{curRecName}`)" }
      match ctx.tenv.findRecord curRecName with
      | none => throw { file := ctx.file, span := sp, message := s!"internal region-flow unknown record `{curRecName}`" }
      | some rinfo =>
        let ltMap1 := rinfo.lifetimeParams.zip lts1
        let tvMap1 := rinfo.typeParams.zip args1
        let ltMap2 := rinfo.lifetimeParams.zip lts2
        let tvMap2 := rinfo.typeParams.zip args2
        for (fname, rawFty) in rinfo.fields do
          let dstFieldRTy <- instFieldRTy 256 ctx sp rinfo.lifetimeParams ltMap2 tvMap2 caps2 rawFty
          let matching := upds.filter (fun (steps, _) =>
            match steps with | s :: _ => s.fieldName == fname | [] => false)
          match matching with
          | [] =>
            let srcFieldRTy <- instFieldRTy 256 ctx sp rinfo.lifetimeParams ltMap1 tvMap1 caps1 rawFty
            addSubFlow 256 ctx sp srcFieldRTy dstFieldRTy
          | [([_], valRTy)] =>
            addSubFlow 256 ctx sp valRTy dstFieldRTy
          | _ =>
            let srcFieldRTy <- instFieldRTy 256 ctx sp rinfo.lifetimeParams ltMap1 tvMap1 caps1 rawFty
            let subTy :=
              match matching with
              | (s :: _, _) :: _ => s.fieldTy
              | _ => rawFty
            let subRecName <-
              match applySubst ctx.subst subTy with
              | .con srn _ _ => pure srn
              | .vec2 => pure "$Vec2"
              | .vec3 => pure "$Vec3"
              | .vec4 => pure "$Vec4"
              | _ => throw { file := ctx.file, span := sp, message := s!"internal region-flow nested record update expected record field `{fname}`" }
            let subUpds := matching.filterMap (fun (steps, v) =>
              match steps with | _ :: rest => if rest.isEmpty then none else some (rest, v) | [] => none)
            let updatedSub <- applyRecordUpdatesRTy fuel' ctx sp srcFieldRTy subRecName subTy subUpds
            addSubFlow 256 ctx sp updatedSub dstFieldRTy
        pure newRTy
    | _, _ => throw { file := ctx.file, span := sp, message := "internal region-flow record update shape mismatch" }

/-! ### Loans: who still borrows what -/

/-- True iff a region in `vis` reaches a position where `rty` holds a borrow. Contravariant positions
    are skipped: they describe what may be passed *to* a closure, not what the value holds. -/
private def rtyReached (ctx : OwnCtx) (sp : Span) (vis : Array Bool) (rty : RTy) :
    Except OwnershipError Bool := do
  .ok ((<- collectRegionsAtPolarity 256 ctx.file sp true rty).any (fun r => vis.getD r true))

private def isLoanFrom (minScope : Nat) (o : BorrowOrigin) : Bool :=
  match o with
  | .localOwner _ sid _ => sid >= minScope
  | .paramLifetime _ => false

/-- Reject moving `slot` while its loan can reach a value in `held` (operands already evaluated in the
    same expression) or a variable that is used later. -/
private def checkMovable (ctx : OwnCtx) (sp : Span) (slot : VarSlot) (env : OwnEnv)
    (liveAfter : List String) (held : List RTy) : RegionM Unit := do
  let st <- get
  let loanRs := st.sources.filterMap (fun (r, o) => if o == slot.loan then some r else none)
  if loanRs.isEmpty then pure () else
  let vis := reachFrom st loanRs
  let heldInExpr <- liftRegion (held.anyM (rtyReached ctx sp vis))
  let holders <- env.mapM fun s => do
    let relevant := s.status == .live && liveAfter.contains s.name
    if relevant then pure (s, <- liftRegion (rtyReached ctx sp vis s.rty)) else pure (s, false)
  liftRegion (checkNotBorrowed ctx.file sp slot liveAfter heldInExpr holders)

/-- Leaving `scopeId`: no loan on one of its variables may reach the scope's result, nor any variable
    outside the scope. The second case is a borrow stored through a channel; it counts even when the
    outer endpoint has been moved, because the other end may still be read. -/
private def checkScopeExit (ctx : OwnCtx) (sp : Span) (scopeId : Nat) (result : RTy) (outer : OwnEnv) :
    RegionM Unit := do
  let st <- get
  let loans := st.sources.filter fun (_, o) =>
    match o with | .localOwner _ sid _ => sid == scopeId | .paramLifetime _ => false
  if loans.isEmpty then pure () else
  let vis := reachFrom st (loans.map Prod.fst)
  if <- liftRegion (rtyReached ctx sp vis result) then
    let escaping <- loans.filterMapM fun (r, o) => do
      if <- liftRegion (rtyReached ctx sp (reachFrom st [r]) result) then pure (some o) else pure none
    liftRegion (checkNoEscapingScopeBorrow ctx.file sp scopeId escaping)
  for s in outer do
    if <- liftRegion (rtyReached ctx sp vis s.rty) then
      for (r, o) in loans do
        if let .localOwner vname _ _ := o then
          if <- liftRegion (rtyReached ctx sp (reachFrom st [r]) s.rty) then
            throw { file := ctx.file, span := sp, message := s!"borrow of local variable `{vname}` is stored in `{s.name}`, which outlives it" }

private def taskBorrowError (file : String) (sp : Span) (barrier : Nat) (vname : String) : OwnershipError :=
  if barrier == 0 then
    { file := file, span := sp
    , message := s!"spawned task cannot borrow local variable `{vname}` inside a `Scope`-receiving function (pass it as a `&'a` parameter from outside `Task.scope` or move it via the task payload)" }
  else
    { file := file, span := sp
    , message := s!"spawned task cannot borrow local variable `{vname}` declared inside `Task.scope` (declare it outside `Task.scope` or move it via the task payload)" }

/-- `rtys` are handed to a task that runs until `Task.scope` joins it, so they may never hold a loan on
    a variable declared inside that scope. The sink also covers borrows sent to the task afterwards. -/
private def forbidTaskBorrows (ctx : OwnCtx) (sp : Span) (rtys : List RTy) : RegionM Unit := do
  let barrier := ctx.taskScopeBarrier.getD 0
  let regions <- liftRegion (rtys.foldlM (fun acc t => do
    .ok (acc ++ (<- collectRegionsAtPolarity 256 ctx.file sp true t))) [])
  for r in regions do
    addSink { region := r, allowedLts := [], isFnCap := false, onlyForbid := true, taskBarrier? := some barrier, span := sp }
  let st <- get
  for (r, o) in st.sources do
    if let .localOwner vname _ _ := o then
      if isLoanFrom barrier o && regions.any (fun t => (reachFrom st [r]).getD t true) then
        throw (taskBorrowError ctx.file sp barrier vname)

/-! ### Reading and borrowing places -/

/-- The region shape of `target.field`, wrapped in the borrow it was reached through if there is one. -/
private def projectFieldRTy (ctx : OwnCtx) (sp : Span) (targetRTy : RTy) (viaBorrow : Bool)
    (recName : String) (fieldIdx : Nat) (ty : InferTy) : RegionM RTy := do
  if recName == "$Vec2" || recName == "$Vec3" || recName == "$Vec4" then
    pure .scalar
  else
    let (peeledR?, baseRTy) := peelRTyBorrows 64 targetRTy
    match baseRTy with
    | .con rn lts args extraCaps =>
      if rn != recName then
        throw { file := ctx.file, span := sp, message := s!"internal region-flow field access record mismatch (`{rn}` vs `{recName}`)" }
      match ctx.tenv.findRecord recName with
      | none => throw { file := ctx.file, span := sp, message := s!"internal region-flow unknown record `{recName}`" }
      | some rinfo =>
        match rinfo.fields[fieldIdx]? with
        | none => throw { file := ctx.file, span := sp, message := s!"internal region-flow invalid field index {fieldIdx} on `{recName}`" }
        | some (_, rawFty) =>
          let ltMap := rinfo.lifetimeParams.zip lts
          let tvMap := rinfo.typeParams.zip args
          let fRTy <- instFieldRTy 256 ctx sp rinfo.lifetimeParams ltMap tvMap extraCaps rawFty
          pure (if viaBorrow then wrapIfBorrowedProj ctx peeledR? ty fRTy else fRTy)
    | _ => throw { file := ctx.file, span := sp, message := "internal region-flow field access shape mismatch" }

private def isBorrowTy (ctx : OwnCtx) (t : InferTy) : Bool :=
  match applySubst ctx.subst t with
  | .borrow _ _ => true
  | _ => false

mutual
  /-- Read a place without moving it (`copy x`, `x == y`, `f` in `f x`, a `Copy` field). It must be live. -/
  private def readPlace (fuel : Nat) (ctx : OwnCtx) (env : OwnEnv) (e : TExpr) : RegionM RTy := do
    match fuel with
    | 0 => throw { file := ctx.file, span := texprSpan e, message := "borrow place recursion depth exceeded" }
    | fuel' + 1 =>
      match e with
      | .localVar name _ sp =>
        match lookupSlot name env with
        | none => throw { file := ctx.file, span := sp, message := s!"internal ownership error: `{name}` is not in scope" }
        | some slot =>
          match slot.status with
          | .moved msp intoLambda =>
            throw { file := ctx.file, span := sp, message := s!"cannot borrow moved value `{name}` ({movedReason slot msp intoLambda})" }
          | .live => pure slot.rty
      | .fieldAccess target viaBorrow recName _ _ fieldIdx ty sp =>
        projectFieldRTy ctx sp (<- readPlace fuel' ctx env target) viaBorrow recName fieldIdx ty
      | .borrow target _ sp => borrowPlace fuel' ctx env target sp
      | _ => throw { file := ctx.file, span := texprSpan e, message := "internal ownership error: expected a place expression" }

  /-- `&place`. Borrowing through an existing borrow keeps its region; otherwise the owner lends. -/
  private def borrowPlace (fuel : Nat) (ctx : OwnCtx) (env : OwnEnv) (target : TExpr) (sp : Span) : RegionM RTy := do
    match fuel with
    | 0 => throw { file := ctx.file, span := sp, message := "borrow place recursion depth exceeded" }
    | fuel' + 1 =>
      let targetRTy <- readPlace fuel' ctx env target
      if isBorrowTy ctx (TExpr.ty target) then
        pure targetRTy
      else
        let r <- freshRegion
        lendPlace fuel' ctx env target r
        pure (.borrow r targetRTy)

  /-- Record what a new borrow `r` of `place` depends on: the nearest borrow on the way to it (so
      `&p.count` with `p : &'a P` lives for `'a`), or a loan on the variable that owns it. -/
  private def lendPlace (fuel : Nat) (ctx : OwnCtx) (env : OwnEnv) (place : TExpr) (r : RegionId) : RegionM Unit := do
    match fuel with
    | 0 => throw { file := ctx.file, span := texprSpan place, message := "borrow place recursion depth exceeded" }
    | fuel' + 1 =>
      let dependOn (rty : RTy) : RegionM Unit :=
        match peelRTyBorrows 64 rty with
        | (some r0, _) => addEdge r0 r
        | (none, _) => throw { file := ctx.file, span := texprSpan place, message := "internal ownership error: borrowed place has no borrow region" }
      match place with
      | .localVar name ty sp =>
        match lookupSlot name env with
        | none => throw { file := ctx.file, span := sp, message := s!"internal ownership error: `{name}` is not in scope" }
        | some slot => if isBorrowTy ctx ty then dependOn slot.rty else addOrigin r slot.loan
      | .fieldAccess target _ _ _ _ _ _ _ =>
        if isBorrowTy ctx (TExpr.ty target) then dependOn (<- readPlace fuel' ctx env target)
        else lendPlace fuel' ctx env target r
      | .borrow target _ _ => lendPlace fuel' ctx env target r
      | _ => throw { file := ctx.file, span := texprSpan place, message := "internal ownership error: expected a place expression" }
end

/-! ### Calling closure values -/

/-- Every region in `rty`, at any polarity. -/
private def allRegions (fuel : Nat) (file : String) (sp : Span) (rty : RTy) : Except OwnershipError (List RegionId) :=
  match fuel with
  | 0 => .error { file := file, span := sp, message := "region-flow closure instantiation exceeded maximum type depth" }
  | fuel' + 1 =>
    let go := allRegions fuel' file sp
    let goAll (ts : List RTy) : Except OwnershipError (List RegionId) :=
      ts.foldlM (fun acc t => do .ok (acc ++ (<- go t))) []
    match rty with
    | .scalar => .ok []
    | .borrow r i | .slice r i => do .ok (r :: (<- go i))
    | .strSlice r => .ok [r]
    | .array e | .box e | .arena e | .slotMap e | .compactSlotMap e | .gcArena e
    | .sender e | .receiver e | .reply e | .awaiter e => go e
    | .secondaryMap k v | .compactSecondaryMap k v | .reqSender k v | .reqReceiver k v => goAll [k, v]
    | .tuple es => goAll es
    | .con _ lts args caps => do .ok (lts ++ caps.map Prod.snd ++ (<- goAll args))
    | .fn cap ps r capNeg _ => do .ok (cap :: capNeg ++ (<- goAll (ps ++ [r])))

/-- Apply `f` to every region of `rty`. -/
private def mapRegionsM (fuel : Nat) (file : String) (sp : Span) (f : RegionId -> RegionM RegionId) (rty : RTy) :
    RegionM RTy := do
  match fuel with
  | 0 => throw { file := file, span := sp, message := "region-flow closure instantiation exceeded maximum type depth" }
  | fuel' + 1 =>
    let go := mapRegionsM fuel' file sp f
    match rty with
    | .scalar => pure .scalar
    | .borrow r i => pure (.borrow (<- f r) (<- go i))
    | .slice r i => pure (.slice (<- f r) (<- go i))
    | .strSlice r => pure (.strSlice (<- f r))
    | .array e => pure (.array (<- go e))
    | .box e => pure (.box (<- go e))
    | .arena e => pure (.arena (<- go e))
    | .slotMap e => pure (.slotMap (<- go e))
    | .compactSlotMap e => pure (.compactSlotMap (<- go e))
    | .gcArena e => pure (.gcArena (<- go e))
    | .sender e => pure (.sender (<- go e))
    | .receiver e => pure (.receiver (<- go e))
    | .reply e => pure (.reply (<- go e))
    | .awaiter e => pure (.awaiter (<- go e))
    | .secondaryMap k v => pure (.secondaryMap (<- go k) (<- go v))
    | .compactSecondaryMap k v => pure (.compactSecondaryMap (<- go k) (<- go v))
    | .reqSender q r => pure (.reqSender (<- go q) (<- go r))
    | .reqReceiver q r => pure (.reqReceiver (<- go q) (<- go r))
    | .tuple es => pure (.tuple (<- es.mapM go))
    | .con n lts args caps => pure (.con n (<- lts.mapM f) (<- args.mapM go) (<- caps.mapM (fun (k, r) => do pure (k, <- f r))))
    | .fn cap ps r capNeg sks => pure (.fn (<- f cap) (<- ps.mapM go) (<- go r) (<- capNeg.mapM f) sks)

/-- Copy a closure's parameter and result shape for one call. Each copied region starts with what the
    original holds (captured borrows), flows to the copy of every region the original flows to, and
    keeps the original's sinks. -/
private def instantiateClosure (ctx : OwnCtx) (sp : Span) (params : List RTy) (ret : RTy) : RegionM (List RTy × RTy) := do
  let originals := (<- liftRegion (allRegions 256 ctx.file sp (.tuple (ret :: params)))).eraseDups
  if originals.isEmpty then pure (params, ret) else
  let copies <- originals.mapM (fun r => do pure (r, <- freshRegion))
  let st <- get
  for (r, r') in copies do
    addEdge r r'
    let vis := reachFrom st [r]
    for (d, d') in copies do
      if d != r && vis.getD d true then addEdge r' d'
    for sink in st.sinks do
      if sink.region == r then addSink { sink with region := r' }
  let rename (r : RegionId) : RegionM RegionId := pure (((copies.find? (fun (o, _) => o == r)).map Prod.snd).getD r)
  pure (<- params.mapM (mapRegionsM 256 ctx.file sp rename), <- mapRegionsM 256 ctx.file sp rename ret)

/-! ### The walk -/

/-- Bind `pat` against a value of shape `val`, producing one slot per variable at `scopeId`. -/
private def bindPattern (ctx : OwnCtx) (sp : Span) (scopeId : Nat) (viaBorrow : Bool)
    (inBorrowR? : Option RegionId) (pat : TPat) (val : RTy) : RegionM (List VarSlot) := do
  let rtys <- bindTPatRTy 256 ctx sp inBorrowR? pat val
  liftRegion (bindTPatSlots ctx.file ctx.tenv ctx.linVars ctx.subst scopeId viaBorrow rtys pat)

private def usedVars (ctx : OwnCtx) (sp : Span) (bound : List String) (e : TExpr) : RegionM (List String) :=
  liftRegion (collectUsedVarsChecked 1024 ctx.file sp bound e)

private def guardUses (ctx : OwnCtx) (sp : Span) (bound : List String) (g : TGuardBranch) : RegionM (List String) := do
  let cu <- match g.cond with | some c => usedVars ctx sp bound c | none => pure []
  pure (cu ++ (<- usedVars ctx sp bound g.body))

/-- Walk operands left to right. Each one sees the later operands as still needed, and the values of the
    earlier ones as held. -/
private def walkOperands (walk : OwnEnv -> List String -> List RTy -> TExpr -> RegionM (OwnEnv × RTy))
    (ctx : OwnCtx) (sp : Span) (env : OwnEnv) (liveAfter : List String) (held : List RTy) :
    List TExpr -> RegionM (OwnEnv × List RTy)
  | [] => pure (env, [])
  | e :: rest => do
    let mut later := liveAfter
    for x in rest do later := later ++ (<- usedVars ctx sp [] x)
    let (env1, rty) <- walk env later held e
    let (envN, rtys) <- walkOperands walk ctx sp env1 liveAfter (held ++ [rty]) rest
    pure (envN, rty :: rtys)

/-- Walk `e`: apply its moves to `env`, record its borrows and flows in the region graph, and return the
    region shape of its value. `liveAfter` names variables used later; `held` are operand values the
    enclosing expression is still holding. Every subexpression is visited, even scalar ones, so flow
    into a channel is never missed. -/
private def walkExpr (fuel : Nat) (ctx : OwnCtx) (env : OwnEnv) (liveAfter : List String)
    (held : List RTy) (e : TExpr) : RegionM (OwnEnv × RTy) := do
  match fuel with
  | 0 => throw { file := ctx.file, span := texprSpan e, message := "ownership checker recursion depth exceeded" }
  | fuel' + 1 =>
    let sp := texprSpan e
    match e with
    | .intLit _ _ | .int32Lit _ _ | .uint32Lit _ _ | .uint64Lit _ _ | .byteLit _ _
    | .floatLit _ _ | .float32Lit _ _ | .boolLit _ _ | .charLit _ _ | .stringLit _ _ | .unitLit _ =>
      return (env, .scalar)
    | .topRef _ _ ty _ | .foreignRef _ _ ty _ | .builtinRef _ _ ty _ | .derivedCompareRef _ _ ty _ | .derivedDebugRef _ _ ty _ =>
      return (env, <- instCallRTy 256 ctx sp ty)
    | .localVar name _ _ =>
      match lookupSlot name env with
      | none => throw { file := ctx.file, span := sp, message := s!"internal ownership error: `{name}` is not in scope" }
      | some slot =>
        match slot.status with
        | .moved msp intoLambda =>
          throw { file := ctx.file, span := sp, message := s!"use of moved value `{name}` ({movedReason slot msp intoLambda})" }
        | .live =>
          match slot.kind with
          | .copy => return (env, slot.rty)
          | .affine | .linear =>
            if slot.isCapturedReadOnly then
              throw { file := ctx.file, span := sp, message := s!"cannot move captured variable `{name}` out of closure (borrow `&{name}` or use `copy {name}`)" }
            checkMovable ctx sp slot env liveAfter held
            return (markMoved name sp false env, slot.rty)
    | .borrow target _ _ =>
      if isPlaceExpr target then
        return (env, <- borrowPlace fuel' ctx env target sp)
      else
        let (env1, targetRTy) <- walkExpr fuel' ctx env liveAfter held target
        if isBorrowTy ctx (TExpr.ty target) then return (env1, targetRTy)
        else
          let r <- freshRegion
          addOrigin r (.localOwner "_temp" ctx.nextScope sp)
          return (env1, .borrow r targetRTy)
    | .copyExpr target srcIsBorrow ty _ =>
      if classifyOwnership ctx.tenv ctx.linVars ctx.subst ty == .linear then
        throw { file := ctx.file, span := sp, message := s!"cannot `copy` linear type `{ty.render}`" }
      if srcIsBorrow then
        -- The copy no longer needs the borrow it was read through, only whatever borrows it contains.
        let (env1, targetRTy) <- walkExpr fuel' ctx env liveAfter held target
        match targetRTy with
        | .borrow _ inner => return (env1, inner)
        | _ => throw { file := ctx.file, span := sp, message := "internal region-flow `copy` expected borrow operand" }
      else if isPlaceExpr target then
        return (env, <- readPlace fuel' ctx env target)
      else
        walkExpr fuel' ctx env liveAfter held target
    | .fieldAccess target viaBorrow recName recArgs fieldName fieldIdx ty _ =>
      let readOnly := !viaBorrow && classifyOwnership ctx.tenv ctx.linVars ctx.subst ty == .copy && isPlaceExpr target
      -- Reject owned field extraction (or rvalue field projection) that would drop a linear sibling field!
      if !viaBorrow && !readOnly then
        if let some rinfo := ctx.tenv.findRecord recName then
          let mapping := rinfo.typeParams.zip recArgs
          for (idx, (sibName, rawFty)) in (List.range rinfo.fields.length).zip rinfo.fields do
            if idx != fieldIdx then
              let instFty <- liftRegion (instFieldTyChecked ctx.file sp mapping rawFty)
              if classifyOwnership ctx.tenv ctx.linVars ctx.subst instFty == .linear then
                throw { file := ctx.file, span := sp, message := s!"cannot extract field `.{fieldName}` from linear record `{rinfo.displayName}` because sibling field `{sibName}` is linear and would be dropped (destructure the record explicitly instead)" }
      let (env1, targetRTy) <-
        if readOnly then do pure (env, <- readPlace fuel' ctx env target)
        else walkExpr fuel' ctx env liveAfter held target
      return (env1, <- projectFieldRTy ctx sp targetRTy viaBorrow recName fieldIdx ty)
    | .tupleLit elems _ _ =>
      let (env1, rtys) <- walkOperands (walkExpr fuel' ctx) ctx sp env liveAfter held elems
      return (env1, .tuple rtys)
    | .arrayLit elems elemTy _ _ =>
      let (env1, rtys) <- walkOperands (walkExpr fuel' ctx) ctx sp env liveAfter held elems
      let eRTy <- freshRTy 256 ctx sp elemTy
      for r in rtys do addSubFlow 256 ctx sp r eRTy
      return (env1, .array eRTy)
    | .recordLit rname _ fields ty _ =>
      let (env1, rtys) <- walkOperands (walkExpr fuel' ctx) ctx sp env liveAfter held (fields.map Prod.snd)
      let resRTy <- freshRTy 256 ctx sp ty
      match resRTy, ctx.tenv.findRecord rname with
      | .con rn lts args extraCaps, some rinfo =>
        if rn != rname then
          throw { file := ctx.file, span := sp, message := s!"internal region-flow record literal mismatch (`{rn}` vs `{rname}`)" }
        let ltMap := rinfo.lifetimeParams.zip lts
        let tvMap := rinfo.typeParams.zip args
        for ((fname, _), feRTy) in fields.zip rtys do
          match rinfo.fields.find? (fun (n, _) => n == fname) with
          | none => throw { file := ctx.file, span := sp, message := s!"internal region-flow unknown field `{fname}` on `{rname}`" }
          | some (_, rawFty) =>
            addSubFlow 256 ctx sp feRTy (<- instFieldRTy 256 ctx sp rinfo.lifetimeParams ltMap tvMap extraCaps rawFty)
        return (env1, resRTy)
      | _, _ => throw { file := ctx.file, span := sp, message := s!"internal region-flow record literal shape mismatch on `{rname}`" }
    | .recordUpdate base rname rargs updates ty _ =>
      if let some split := splitRecordUpdate? ctx.tenv ctx.subst base rname rargs updates ty sp then
        return (<- walkExpr fuel' ctx env liveAfter held split)
      -- Update values are evaluated BEFORE `base` moves (so `{ s | x = s.x + 1 }` works!).
      let (env1, rtys) <- walkOperands (walkExpr fuel' ctx) ctx sp env liveAfter held (updates.map Prod.snd ++ [base])
      match rtys.getLast? with
      | some baseRTy =>
        return (env1, <- applyRecordUpdatesRTy 128 ctx sp baseRTy rname ty ((updates.map Prod.fst).zip rtys.dropLast))
      | none => throw { file := ctx.file, span := sp, message := "internal region-flow record update without a base" }
    | .ctorVal cname typeName _ args ty _ =>
      let (env1, rtys) <- walkOperands (walkExpr fuel' ctx) ctx sp env liveAfter held args
      let resRTy <- freshRTy 256 ctx sp ty
      match resRTy, (ctx.tenv.findAdt typeName).bind (fun adt => adt.ctors.find? (fun c => c.name == cname)) with
      | .con an lts argRTys extraCaps, some cinfo =>
        if an != typeName || rtys.length != cinfo.fieldTys.length then
          throw { file := ctx.file, span := sp, message := s!"internal region-flow constructor `{cname}` mismatch" }
        let ltMap := cinfo.lifetimeParams.zip lts
        let tvMap := cinfo.typeParams.zip argRTys
        for (aRTy, rawFty) in rtys.zip cinfo.fieldTys do
          addSubFlow 256 ctx sp aRTy (<- instFieldRTy 256 ctx sp cinfo.lifetimeParams ltMap tvMap extraCaps rawFty)
        return (env1, resRTy)
      | _, _ => throw { file := ctx.file, span := sp, message := s!"internal region-flow unknown constructor `{cname}`" }
    | .unary _ arg _ _ =>
      let (env1, _) <- walkExpr fuel' ctx env liveAfter held arg
      return (env1, .scalar)
    | .binary op lhs rhs _ _ _ =>
      let rhsUsed <- usedVars ctx sp [] rhs
      -- Built-in `==` / `!=` borrow place operands read-only without moving them!
      let walkSide (env : OwnEnv) (later : List String) (held : List RTy) (side : TExpr) : RegionM (OwnEnv × RTy) := do
        if (op == .eq || op == .neq) && isPlaceExpr side then pure (env, <- borrowPlace fuel' ctx env side sp)
        else walkExpr fuel' ctx env later held side
      let (env1, lRTy) <- walkSide env (rhsUsed ++ liveAfter) held lhs
      let (env2, _) <- walkSide env1 liveAfter (held ++ [lRTy]) rhs
      -- Short-circuiting: the right side only runs conditionally, so its moves merge like a branch.
      if op == .and || op == .or then
        return (<- liftRegion (mergeBranchEnvs ctx.file sp env1 [env1, env2]), .scalar)
      else return (env2, .scalar)
    | .call callee args _ _ =>
      let mut argsUsed := liveAfter
      for a in args do argsUsed := argsUsed ++ (<- usedVars ctx sp [] a)
      -- Calling a closure place (`f x`) borrows `f` for the duration of the call without moving it.
      let (env0, calRTy) <-
        if isPlaceExpr callee then do pure (env, <- borrowPlace fuel' ctx env callee sp)
        else walkExpr fuel' ctx env argsUsed held callee
      let isScopeCall :=
        match callee with
        | .builtinRef .taskScope _ _ _ | .builtinRef .taskScopeWith _ _ _ => true
        | _ => false
      let argCtx :=
        match callee with
        | .builtinRef .taskScope _ _ _ =>
          match args with
          | [.lambda _ _ _ _] => { ctx with taskScopeBarrier := some (ctx.nextScope + 2) }
          | _ => { ctx with taskScopeBarrier := some (ctx.nextScope + 1) }
        | .builtinRef .taskScopeWith _ _ _ =>
          -- `env` parameter is bound at `lamScope = ctx.nextScope + 1` and dropped before
          -- `xylem_scope_join_and_free`, so forbid spawned tasks from borrowing it or inner locals!
          { ctx with taskScopeBarrier := some (ctx.nextScope + 1) }
        | .builtinRef .trapCatchPure _ _ _ =>
          { ctx with inTrapCatchPure := true }
        | _ => ctx
      if let .builtinRef .trapCatchPure _ _ _ := callee then
        if let envArg :: _ := args then
          if tyContainsFnOrVar 64 ctx.file sp ctx.tenv [] ctx.subst (TExpr.ty envArg) then
            throw { file := ctx.file, span := sp, message := "`Trap.catchPure` environment cannot contain function values or opaque type variables (could smuggle `shell` effects)" }
      let (env1, argRTys) <- walkOperands (walkExpr fuel' argCtx) ctx sp env0 liveAfter (held ++ [calRTy]) args
      if let .topRef name .. := callee then
        if ctx.loopSelf == some name then
          for arg in argRTys do
            for r in ← liftRegion (collectRegionsAtPolarity 256 ctx.file sp true arg) do
              addSink { region := r, allowedLts := [], isFnCap := false, onlyForbid := true, recur := true, span := sp }
      -- Structured concurrency safety: spawned tasks join when `Task.scope` exits, so
      -- `Task.spawn` (and any helper receiving a `Scope` handle) may NEVER borrow locals
      -- declared inside the scope (or any local inside a separate `Scope`-taking helper).
      let isSpawn := match callee with | .builtinRef .taskSpawn _ _ _ => true | _ => false
      let passesScope := !isScopeCall && args.any (fun a => tyContainsScope 64 ctx.file sp ctx.tenv [] ctx.subst (TExpr.ty a))
      let (_, fnRTy) := peelRTyBorrows 64 calRTy
      if isSpawn || passesScope then
        forbidTaskBorrows ctx sp (fnRTy :: argRTys)
      match fnRTy with
      | .fn _ paramRTys retRTy _ _ =>
        -- A global's signature was instantiated when it was named; a closure value is reused, so each
        -- call gets its own copy and borrows passed to one call cannot appear in another's result.
        let isGlobal := match callee with
          | .topRef _ _ _ _ | .foreignRef _ _ _ _ | .builtinRef _ _ _ _ | .derivedCompareRef _ _ _ _ | .derivedDebugRef _ _ _ _ => true
          | _ => false
        let (paramRTys, retRTy) <-
          if isGlobal then pure (paramRTys, retRTy) else instantiateClosure ctx sp paramRTys retRTy
        if paramRTys.length != argRTys.length then
          throw { file := ctx.file, span := sp, message := "internal region-flow call arity mismatch" }
        for (aRTy, pRTy) in argRTys.zip paramRTys do
          addSubFlow 256 ctx sp aRTy pRTy
        return (env1, retRTy)
      | _ => throw { file := ctx.file, span := sp, message := "internal region-flow call target is not a function" }
    | .lambda params body _ _ =>
      -- 1. Check all captured outer variables: FORBID capturing `linear` values (SPEC.md Section 3)!
      let lamScope := ctx.nextScope + 1
      let mut paramNames : List String := []
      for (p, _) in params do paramNames := paramNames ++ (<- liftRegion (collectPatNamesChecked 128 ctx.file sp p))
      let cap <- freshRegion
      let mut capNeg : List RegionId := []
      let mut curEnv := env
      let mut capturedEnv : OwnEnv := []
      for vname in (<- usedVars ctx sp paramNames body).eraseDups do
        if let some slot := lookupSlot vname curEnv then
          match slot.status, slot.kind with
          | .moved msp intoLambda, _ =>
            throw { file := ctx.file, span := sp, message := s!"closure captures already-moved value `{vname}` ({movedReason slot msp intoLambda})" }
          | .live, .linear =>
            throw { file := ctx.file, span := sp, message := s!"closures may not capture linear value `{vname}` (pass it as a lambda parameter instead)" }
          | .live, .affine =>
            if ctx.inTrapCatchPure then
              throw { file := ctx.file, span := sp, message := s!"`Trap.catchPure` callback cannot capture owned affine value `{vname}` by move (bind `let {vname}Ref = &{vname}` outside the lambda, or pass it via `env`)" }
            if slot.isCapturedReadOnly then
              throw { file := ctx.file, span := sp, message := s!"nested closure cannot move outer captured variable `{vname}` ({lendToLambdaHint vname "the inner lambda"})" }
            try checkMovable ctx sp slot curEnv liveAfter held
            catch e => throw { e with message := s!"{e.message} (a lambda takes ownership of what it uses, even through `&{vname}`; {lendToLambdaHint vname "the lambda"})" }
            curEnv := markMoved vname sp true curEnv
          | .live, .copy => pure ()
          for r in (<- liftRegion (collectRegionsAtPolarity 256 ctx.file sp true slot.rty)) do addEdge r cap
          capNeg := (<- liftRegion (collectNegativeAndInvRegions 256 ctx sp false slot.rty)) ++ capNeg
          -- The closure now owns its captures, so they are scoped to the lambda: the body cannot
          -- return `&vname`, which would dangle once the closure is dropped.
          capturedEnv := capturedEnv ++ [{ slot with scopeId := lamScope, isCapturedReadOnly := slot.kind == .affine }]
      if ctx.inTrapCatchPure then
        liftRegion (checkNoFnFreeVarsChecked 512 ctx.file ctx.tenv ctx.subst sp paramNames body)
      -- 2. Check lambda body with lambda params (which MAY be `linear`!) + captured non-linear vars.
      let lamCtx := { ctx with nextScope := lamScope, inTrapCatchPure := false }
      let mut paramRTys : List RTy := []
      let mut paramSlots : OwnEnv := []
      for (pp, pty) in params do
        let pRTy <- freshRTy 256 ctx sp pty
        paramRTys := paramRTys ++ [pRTy]
        paramSlots := (<- bindPattern ctx sp lamScope false none pp pRTy) ++ paramSlots
      let (endEnv, bodyRTy) <- walkExpr fuel' lamCtx (paramSlots ++ capturedEnv) [] [] body
      liftRegion (checkLinearDischarged ctx.file lamScope endEnv)
      checkScopeExit ctx sp lamScope bodyRTy paramSlots
      return (curEnv, .fn cap paramRTys bodyRTy capNeg)
    | .letIn binds body _ _ =>
      let letScope := ctx.nextScope + 1
      let innerCtx := { ctx with nextScope := letScope }
      let mut curEnv := env
      let mut rest := binds
      let bodyUsed <- usedVars ctx sp [] body
      for b in binds do
        rest := rest.drop 1
        let mut later := bodyUsed ++ liveAfter
        for nb in rest do later := later ++ (<- usedVars ctx sp [] nb.rhs)
        let (envAfterRhs, rhsRTy) <- walkExpr fuel' innerCtx curEnv later held b.rhs
        curEnv := (<- bindPattern ctx sp letScope false none b.pat rhsRTy) ++ envAfterRhs
      let (envEnd, bodyRTy) <- walkExpr fuel' innerCtx curEnv liveAfter held body
      liftRegion (checkLinearDischarged ctx.file letScope envEnd)
      let outerEnv := envEnd.filter (fun s => s.scopeId != letScope)
      checkScopeExit ctx sp letScope bodyRTy outerEnv
      return (outerEnv, bodyRTy)
    | .caseGuards guards ty _ =>
      let resRTy <- freshRTy 256 ctx sp ty
      let mut curEnv := env
      let mut branchEnvs : List OwnEnv := []
      let mut rest := guards
      for g in guards do
        rest := rest.drop 1
        if let some condExpr := g.cond then
          let mut later := (<- usedVars ctx sp [] g.body) ++ liveAfter
          for ng in rest do later := later ++ (<- guardUses ctx sp [] ng)
          curEnv := (<- walkExpr fuel' ctx curEnv later held condExpr).1
        let (envArm, armRTy) <- walkExpr fuel' ctx curEnv liveAfter held g.body
        addSubFlow 256 ctx sp armRTy resRTy
        branchEnvs := branchEnvs ++ [envArm]
      return (<- liftRegion (mergeBranchEnvs ctx.file sp env branchEnvs), resRTy)
    | .caseOf scrut _ viaBorrow arms ty _ =>
      let mut armsUsed := liveAfter
      for a in arms do
        let pNames <- liftRegion (collectPatNamesChecked 128 ctx.file sp a.pat)
        match a.body with
        | some b => armsUsed := armsUsed ++ (<- usedVars ctx sp pNames b)
        | none => for g in a.guards do armsUsed := armsUsed ++ (<- guardUses ctx sp pNames g)
      let (envAfterScrut, scrutRTy) <- walkExpr fuel' ctx env armsUsed held scrut
      let resRTy <- freshRTy 256 ctx sp ty
      let inBorrowR? := if viaBorrow then (peelRTyBorrows 64 scrutRTy).1 else none
      let armScope := ctx.nextScope + 1
      let armCtx := { ctx with nextScope := armScope }
      let mut branchEnvs : List OwnEnv := []
      for arm in arms do
        let patSlots <- bindPattern ctx sp armScope viaBorrow inBorrowR? arm.pat scrutRTy
        let armBody := match arm.body with | some b => b | none => .caseGuards arm.guards ty sp
        let (armEndEnv, armRTy) <- walkExpr fuel' armCtx (patSlots ++ envAfterScrut) liveAfter held armBody
        liftRegion (checkLinearDischarged ctx.file armScope armEndEnv)
        let outerEnv := armEndEnv.filter (fun s => s.scopeId != armScope)
        checkScopeExit ctx sp armScope armRTy outerEnv
        addSubFlow 256 ctx sp armRTy resRTy
        branchEnvs := branchEnvs ++ [outerEnv]
      return (<- liftRegion (mergeBranchEnvs ctx.file sp envAfterScrut branchEnvs), resRTy)

/-! ### Whole functions -/

/-- Check every sink of a finished function: named lifetimes must stay within what the sink allows, and a
    borrow of a local variable never satisfies a lifetime chosen by the caller. -/
private def checkRegionReachability (file fnName : String) (st : RegionState) : Except OwnershipError Unit := do
  for (srcR, origin) in st.sources do
    if let .paramLifetime srcLt := origin then
      let vis := reachFrom st [srcR]
      for sink in st.sinks do
        let allowedByOuter := sink.allowOuterNonHrtb && !srcLt.startsWith "_hrtb_"
        let violatesForbid := sink.forbiddenLts.contains srcLt
        let violatesAllow := !sink.onlyForbid && !sink.allowedLts.contains srcLt && !allowedByOuter
        if vis.getD sink.region true && (violatesForbid || violatesAllow) then
          if sink.isFnCap then
            throw { file := file, span := sink.span
                  , message := s!"returned closure captures borrow lifetime `'{srcLt}` not declared in return function type of `{fnName}`" }
          else if srcLt.startsWith "_hrtb_" then
            throw { file := file, span := sink.span
                  , message := s!"higher-ranked lifetime escapes callback or violates `forall` lifetime contract in `{fnName}`" }
          else
            throw { file := file, span := sink.span
                  , message := s!"returned borrow lifetime `'{srcLt}` does not match declared return lifetime position in `{fnName}`" }
  let loans := st.sources.filter (fun (_, o) => isLoanFrom 0 o)
  let anyLoan := reachFrom st (loans.map Prod.fst)
  for sink in st.sinks do
    let namedOnly := !sink.onlyForbid && !sink.allowOuterNonHrtb
    if (namedOnly || sink.taskBarrier?.isSome || sink.recur) && anyLoan.getD sink.region true then
      for (r, o) in loans do
        if let .localOwner vname _ _ := o then
          if (reachFrom st [r]).getD sink.region true then
            if sink.recur then
              throw { file, span := sink.span
                    , message := s!"`recur` cannot carry a borrow of iteration-local `{vname}` across a constant-stack back edge; carry the owner instead" }
            match sink.taskBarrier? with
            | some barrier => if isLoanFrom barrier o then throw (taskBorrowError file sink.span barrier vname)
            | none =>
              let lts := String.intercalate ", " (sink.allowedLts.map (fun l => s!"`'{l}`"))
              throw { file := file, span := sink.span
                    , message := s!"borrow of local value `{vname}` does not live long enough in `{fnName}`: it is used where a caller lifetime {lts} is required" }

/-- Walk one function: seed its parameters, check its body, and connect the result to its return type. -/
private def checkFunction (file : String) (ctx : OwnCtx) (f : TFn) : RegionM Unit := do
  let fnScope := ctx.nextScope
  let mut paramSlots : OwnEnv := []
  for (pp, pty) in f.params do
    let pRTy <- namedRTy 256 ctx f.span false false [] false pty
    paramSlots := (<- bindPattern ctx f.span fnScope false none pp pRTy) ++ paramSlots
  if let some decExpr := f.decreases then
    -- Ghost termination measure: verify borrow/move hygiene on an isolated snapshot of params.
    let saved <- get
    let _ <- walkExpr 2048 ctx paramSlots [] [] decExpr
    set saved
  let (endEnv, bodyRTy) <- walkExpr 2048 ctx paramSlots [] [] f.body
  -- Every `linear` parameter must be discharged on all paths, and no borrow of a local or by-value
  -- parameter may be returned.
  liftRegion (checkLinearDischarged file fnScope endEnv)
  let st <- get
  for (r, o) in st.sources do
    if let .localOwner vname _ _ := o then
      if <- liftRegion (rtyReached ctx f.span (reachFrom st [r]) bodyRTy) then
        throw { file := file, span := f.span, message := s!"cannot return borrow referencing local value `{vname}` from `{f.displayName}` (would dangle after return)" }
  let bodySp := texprSpan f.body
  addSubFlow 256 ctx bodySp bodyRTy (<- namedRTy 256 ctx bodySp true false [] false f.retTy)

/-- Verify affine ownership, read-only lifetimes, and linear discharge for every function in a `TModule`. -/
def checkModuleOwnership (tm : TModule) : Except OwnershipError Unit := do
  let tenv : TypeEnv := { adts := tm.adts, records := tm.records }
  for f in tm.functions do
    let ctx : OwnCtx :=
      { file := tm.file, tenv := tenv, subst := tm.subst, linVars := f.linearVars, nextScope := 1
      , taskScopeBarrier := none, loopSelf := if f.name.contains "$loop$" then some f.name else none }
    let check := do
      let ((), st) <- (checkFunction tm.file ctx f).run {}
      checkRegionReachability tm.file f.displayName st
    check.mapError fun e =>
      if ctx.loopSelf.isNone then e else
        { e with message := e.message.replace (loopParamSuffix ++ "`") "`" }

end Xylem.Core
