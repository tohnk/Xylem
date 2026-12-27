import Xylem.Core.TypeCheck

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
     their `let` scope or function return, and returned param borrows must match
     the declared return lifetime `'a`.
  6. `copy expr`, `==`/`!=`, calling a closure, and reading `Copy` fields borrow places
     without moving them (`copy` forbids `linear`).
-/

structure OwnershipError where
  file : String
  span : Span
  message : String
  deriving Repr, BEq

inductive BorrowOrigin where
  | localOwner (varName : String) (scopeId : Nat) (varSpan : Span)
  | paramLifetime (ltName : String)
  deriving Repr, BEq

inductive VarStatus where
  | live
  | moved (atSpan : Span)
  deriving Repr, BEq

structure VarSlot where
  name : String
  kind : OwnershipKind
  status : VarStatus
  scopeId : Nat
  origins : List BorrowOrigin -- non-empty when this variable is or stores a borrow
  span : Span
  isCapturedReadOnly : Bool := false
  deriving Repr

abbrev OwnEnv := List VarSlot

def lookupSlot (name : String) : OwnEnv -> Option VarSlot
  | [] => none
  | s :: rest => if s.name == name then some s else lookupSlot name rest

def lookupExactSlot (target : VarSlot) : OwnEnv -> Option VarSlot
  | [] => none
  | s :: rest =>
    if s.name == target.name && s.scopeId == target.scopeId && s.span == target.span then some s
    else lookupExactSlot target rest

def markMoved (name : String) (sp : Span) : OwnEnv -> OwnEnv
  | [] => []
  | s :: rest =>
    if s.name == name then { s with status := .moved sp } :: rest
    else s :: markMoved name sp rest

private def unionOrigins (a b : List BorrowOrigin) : List BorrowOrigin :=
  b.foldl (fun acc x => if acc.contains x then acc else acc ++ [x]) a

private def extractBorrowLifetimesChecked (fuel : Nat) (file : String) (sp : Span)
    (s : Subst) (t : InferTy) : Except OwnershipError (List String) :=
  match fuel with
  | 0 => .error { file := file, span := sp, message := "lifetime extraction recursion depth exceeded" }
  | fuel' + 1 =>
    match applySubst s t with
    | .borrow lt inner => do
      let rest <- extractBorrowLifetimesChecked fuel' file sp s inner
      .ok (lt :: rest)
    | .con _ lts args => do
      let argLts <- args.foldlM (fun acc e => do
        .ok (acc ++ (<- extractBorrowLifetimesChecked fuel' file sp s e))) []
      .ok (lts ++ argLts)
    | .tuple es =>
      es.foldlM (fun acc e => do
        .ok (acc ++ (<- extractBorrowLifetimesChecked fuel' file sp s e))) []
    | .array e | .arena e | .arenaId e | .slotMap e | .slotId e | .gcArena e | .gcId e
    | .sender e | .receiver e | .reply e | .awaiter e => extractBorrowLifetimesChecked fuel' file sp s e
    | .reqSender q r | .reqReceiver q r => do
      let lq <- extractBorrowLifetimesChecked fuel' file sp s q
      let lr <- extractBorrowLifetimesChecked fuel' file sp s r
      .ok (lq ++ lr)
    | .fn ps r => do
      let pLts <- ps.foldlM (fun acc e => do
        .ok (acc ++ (<- extractBorrowLifetimesChecked fuel' file sp s e))) []
      let rLts <- extractBorrowLifetimesChecked fuel' file sp s r
      .ok (pLts ++ rLts)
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
      | .arena e => .ok (.arena (<- go f' e))
      | .arenaId e => .ok (.arenaId (<- go f' e))
      | .slotMap e => .ok (.slotMap (<- go f' e))
      | .slotId e => .ok (.slotId (<- go f' e))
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
      | .fn ps r => .ok (.fn (<- ps.mapM (go f')) (<- go f' r))
      | other => .ok other
  go 64 ty

/-- True iff a value of type `t` can hold a borrowed reference directly or indirectly
    (borrow type, closure/function type that may capture a borrow, type variable, or
    container/ADT/record containing any of those). Strictly fail-closed on fuel exhaustion. -/
private def tyCanCarryBorrowChecked (fuel : Nat) (file : String) (sp : Span)
    (tenv : TypeEnv) (visited : List String) (s : Subst) (t : InferTy) :
    Except OwnershipError Bool :=
  match fuel with
  | 0 => .error { file := file, span := sp, message := "borrow-containment check recursion depth exceeded" }
  | fuel' + 1 =>
    match applySubst s t with
    | .int | .byte | .float | .bool | .char | .string | .unit | .console | .file | .scope
    | .arenaId _ | .slotId _ | .gcId _ => .ok false
    | .borrow _ _ | .fn _ _ | .tVar _ => .ok true
    | .array e | .arena e | .slotMap e | .gcArena e
    | .sender e | .receiver e | .reply e | .awaiter e => tyCanCarryBorrowChecked fuel' file sp tenv visited s e
    | .reqSender q r | .reqReceiver q r => do
      let bq <- tyCanCarryBorrowChecked fuel' file sp tenv visited s q
      if bq then .ok true else tyCanCarryBorrowChecked fuel' file sp tenv visited s r
    | .tuple es =>
      es.foldlM (fun acc e =>
        if acc then .ok true else tyCanCarryBorrowChecked fuel' file sp tenv visited s e) false
    | .con name lts args =>
      if !lts.isEmpty then .ok true
      else do
        let argCarry <- args.foldlM (fun acc a =>
          if acc then .ok true else tyCanCarryBorrowChecked fuel' file sp tenv visited s a) false
        if argCarry then .ok true
        else if visited.contains name then .ok false
        else
          let vis' := name :: visited
          match tenv.findAdt name with
          | some adt =>
            let mapping := adt.typeParams.zip args
            adt.ctors.foldlM (fun acc c =>
              if acc then .ok true
              else c.fieldTys.foldlM (fun acc2 fty => do
                if acc2 then return true
                else
                  let instFty <- instFieldTyChecked file sp mapping fty
                  tyCanCarryBorrowChecked fuel' file sp tenv vis' s instFty) false) false
          | none =>
            match tenv.findRecord name with
            | some rinfo =>
              let mapping := rinfo.typeParams.zip args
              rinfo.fields.foldlM (fun acc (_, fty) => do
                if acc then return true
                else
                  let instFty <- instFieldTyChecked file sp mapping fty
                  tyCanCarryBorrowChecked fuel' file sp tenv vis' s instFty) false
            | none => .ok false

/-- True iff resolved `InferTy` contains a `Scope` handle (directly or inside a container/ADT/record).
    Fails CLOSED (`true`) on `fuel = 0` or unknown nominal type. -/
private def tyContainsScope (fuel : Nat) (file : String) (sp : Span)
    (tenv : TypeEnv) (visited : List String) (s : Subst) (t : InferTy) : Bool :=
  match fuel with
  | 0 => true
  | fuel' + 1 =>
    match applySubst s t with
    | .scope => true
    | .int | .byte | .float | .bool | .char | .string | .unit | .console | .file
    | .arenaId _ | .slotId _ | .gcId _ => false
    | .tVar _ => false
    | .borrow _ inner | .array inner | .arena inner | .slotMap inner | .gcArena inner
    | .sender inner | .receiver inner | .reply inner | .awaiter inner =>
      tyContainsScope fuel' file sp tenv visited s inner
    | .reqSender q r | .reqReceiver q r =>
      tyContainsScope fuel' file sp tenv visited s q || tyContainsScope fuel' file sp tenv visited s r
    | .tuple es => es.any (tyContainsScope fuel' file sp tenv visited s)
    | .fn ps r => ps.any (tyContainsScope fuel' file sp tenv visited s) || tyContainsScope fuel' file sp tenv visited s r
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

/-- True iff resolved `InferTy` can carry an unlabeled closure or unresolved polymorphic value
    (`.fn` or `.tVar`), whose captured borrows are NOT indexed by explicit lifetime parameters.
    Fails CLOSED (`true`) on `fuel = 0` or unknown nominal type. -/
private def tyContainsFnOrVar (fuel : Nat) (file : String) (sp : Span)
    (tenv : TypeEnv) (visited : List String) (s : Subst) (t : InferTy) : Bool :=
  match fuel with
  | 0 => true
  | fuel' + 1 =>
    match applySubst s t with
    | .fn _ _ | .tVar _ => true
    | .int | .byte | .float | .bool | .char | .string | .unit | .console | .file | .scope
    | .arenaId _ | .slotId _ | .gcId _ => false
    | .borrow _ inner | .array inner | .arena inner | .slotMap inner | .gcArena inner
    | .sender inner | .receiver inner | .reply inner | .awaiter inner =>
      tyContainsFnOrVar fuel' file sp tenv visited s inner
    | .reqSender q r | .reqReceiver q r =>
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
    | .wild _ _ | .boolLit _ _ | .intLit _ _ | .charLit _ _ | .unitLit _ => .ok []
    | .var n _ _ => .ok [n]
    | .tuple es _ _ =>
      es.foldlM (fun a sub => do .ok (a ++ (<- collectPatNamesChecked fuel' file sp sub))) []
    | .ctor _ _ _ args _ _ =>
      args.foldlM (fun a sub => do .ok (a ++ (<- collectPatNamesChecked fuel' file sp sub))) []
    | .record _ _ fs _ _ _ =>
      fs.foldlM (fun a (_, _, sub) => do .ok (a ++ (<- collectPatNamesChecked fuel' file sp sub))) []

/-- Extract the inferred `InferTy` of a `TExpr` (used to map callee parameter lifetimes to return lifetimes). -/
private def texprTy : TExpr -> InferTy
  | .intLit _ _ => .int
  | .floatLit _ _ => .float
  | .boolLit _ _ => .bool
  | .charLit _ _ => .char
  | .stringLit _ _ => .string
  | .unitLit _ => .unit
  | .localVar _ ty _ => ty
  | .topRef _ _ ty _ => ty
  | .foreignRef _ _ ty _ => ty
  | .builtinRef _ _ ty _ => ty
  | .derivedCompareRef _ _ ty _ => ty
  | .ctorVal _ _ _ _ ty _ => ty
  | .tupleLit _ ty _ => ty
  | .arrayLit _ _ ty _ => ty
  | .recordLit _ _ _ ty _ => ty
  | .fieldAccess _ _ _ _ _ _ ty _ => ty
  | .recordUpdate _ _ _ _ ty _ => ty
  | .borrow _ ty _ => ty
  | .copyExpr _ _ ty _ => ty
  | .lambda _ _ ty _ => ty
  | .call _ _ retTy _ => retTy
  | .unary _ _ ty _ => ty
  | .binary _ _ _ _ resTy _ => resTy
  | .letIn _ _ ty _ => ty
  | .caseOf _ _ _ _ ty _ => ty
  | .caseGuards _ ty _ => ty

private def texprSpan : TExpr -> Span
  | .intLit _ sp | .floatLit _ sp | .boolLit _ sp | .charLit _ sp | .stringLit _ sp
  | .unitLit sp | .localVar _ _ sp | .topRef _ _ _ sp | .foreignRef _ _ _ sp
  | .builtinRef _ _ _ sp | .derivedCompareRef _ _ _ sp | .ctorVal _ _ _ _ _ sp
  | .tupleLit _ _ sp | .arrayLit _ _ _ sp | .recordLit _ _ _ _ sp
  | .fieldAccess _ _ _ _ _ _ _ sp | .recordUpdate _ _ _ _ _ sp
  | .borrow _ _ sp | .copyExpr _ _ _ sp | .lambda _ _ _ sp
  | .call _ _ _ sp | .unary _ _ _ sp | .binary _ _ _ _ _ sp
  | .letIn _ _ _ sp | .caseOf _ _ _ _ _ sp | .caseGuards _ _ sp => sp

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
    | .intLit _ _ | .floatLit _ _ | .boolLit _ _ | .charLit _ _ | .stringLit _ _ | .unitLit _
    | .topRef _ _ _ _ | .foreignRef _ _ _ _ | .builtinRef _ _ _ _ | .derivedCompareRef _ _ _ _ => .ok []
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

def checkEnvNotBorrowing (file : String) (sp : Span) (slotName : String)
    (targetOrigin : BorrowOrigin) (liveAfter : List String) : OwnEnv -> Except OwnershipError Unit
  | [] => .ok ()
  | s :: rest =>
    if s.status == .live && s.origins.contains targetOrigin && liveAfter.contains s.name then
      .error { file := file, span := sp, message := s!"cannot move `{slotName}` while borrow `{s.name}` is still live" }
    else
      checkEnvNotBorrowing file sp slotName targetOrigin liveAfter rest

/-- Check whether moving `slot` is blocked by any active borrow in `env` that is still
    referenced in `liveAfter` (NLL) or in `inExprBorrows` (same-expression borrow conflict). -/
def checkNotBorrowed (file : String) (sp : Span) (slot : VarSlot)
    (env : OwnEnv) (liveAfter : List String) (inExprBorrows : List BorrowOrigin) :
    Except OwnershipError Unit :=
  let targetOrigin := BorrowOrigin.localOwner slot.name slot.scopeId slot.span
  if inExprBorrows.contains targetOrigin then
    .error { file := file, span := sp, message := s!"cannot move `{slot.name}` while it is borrowed in the same expression" }
  else
    checkEnvNotBorrowing file sp slot.name targetOrigin liveAfter env

/-- Bind all pattern variables of `pat` into `env` at `scopeId`, rejecting `_` and omitted
    `..` fields on linear values (under final resolved `s`), and preserving `inheritedOrigins`
    for ALL borrow-carrying or closure-carrying types (strictly fail-closed on fuel exhaustion). -/
private def bindTPatSlots (file : String) (tenv : TypeEnv) (linVars : List Nat) (s : Subst)
    (scopeId : Nat) (viaBorrow : Bool) (inheritedOrigins : List BorrowOrigin) (pat : TPat) :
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
        let lts <- extractBorrowLifetimesChecked 128 file sp s pty
        let canHold <- tyCanCarryBorrowChecked 64 file sp tenv [] s pty
        let paramOrigs := lts.map BorrowOrigin.paramLifetime
        let origs :=
          if !canHold then []
          else if !inheritedOrigins.isEmpty then inheritedOrigins
          else paramOrigs
        return [{ name := name, kind := k, status := .live, scopeId := scopeId, origins := origs, span := sp }]
      | .boolLit _ _ | .intLit _ _ | .charLit _ _ | .unitLit _ => return []
      | .tuple es pty _ =>
        let subBorrow := inBorrow || match applySubst s pty with | .borrow _ _ => true | _ => false
        let mut out : List VarSlot := []
        for e in es do out := (<- go fuel' subBorrow e) ++ out
        return out
      | .ctor _ _ _ args pty _ =>
        let subBorrow := inBorrow || match applySubst s pty with | .borrow _ _ => true | _ => false
        let mut out : List VarSlot := []
        for a in args do out := (<- go fuel' subBorrow a) ++ out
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
      | .moved _ => checkLinearDischarged file scopeId rest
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
        | none => .moved sp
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

def isPlaceExpr : TExpr -> Bool
  | .localVar _ _ _ => true
  | .fieldAccess t _ _ _ _ _ _ _ => isPlaceExpr t
  | .borrow t _ _ => isPlaceExpr t
  | _ => false

/-- Check a place expression in **read-only borrow** mode (used for `&target`, `copy target`,
    `==`/`!=` operands, closure call targets, and reading `Copy` fields). Never moves `target`;
    verifies it is `.live` and returns its `BorrowOrigin`s.
    - Strictly fail-closed on `fuel = 0`.
    - For owned variables (even those storing borrows, like `Array (View 'a)`), ALWAYS includes
      `.localOwner name slot.scopeId slot.span` union `slot.origins` so the container itself cannot
      be moved/reallocated while borrowed! Only direct `.borrow` reborrows return `slot.origins`. -/
def checkExprBorrowed (fuel : Nat) (ctx : OwnCtx) (env : OwnEnv)
    (e : TExpr) : Except OwnershipError (List BorrowOrigin) :=
  match fuel with
  | 0 => .error { file := ctx.file, span := Span.point { offset := 0, line := 1, col := 1 }, message := "borrow place recursion depth exceeded" }
  | fuel' + 1 =>
    match e with
    | .localVar name ty sp =>
      match lookupSlot name env with
      | none => .ok []
      | some slot =>
        match slot.status with
        | .moved msp =>
          .error { file := ctx.file, span := sp, message := s!"cannot borrow moved value `{name}` (previously moved at {msp.startPos.line}:{msp.startPos.col})" }
        | .live =>
          match applySubst ctx.subst ty with
          | .borrow _ _ =>
            if !slot.origins.isEmpty then .ok slot.origins
            else .ok [.localOwner name slot.scopeId slot.span]
          | _ =>
            .ok (unionOrigins [.localOwner name slot.scopeId slot.span] slot.origins)
    | .fieldAccess target _ _ _ _ _ _ _ =>
      checkExprBorrowed fuel' ctx env target
    | .borrow target _ _ =>
      checkExprBorrowed fuel' ctx env target
    | _ =>
      .ok [.localOwner "_temp" ctx.nextScope (Span.point { offset := 0, line := 1, col := 1 })]

/-- Main ownership & lifetime traversal over a `TExpr`.
    Returns `(updatedEnv, returnedBorrowOrigins)`. -/
private def checkExpr (fuel : Nat) (ctx : OwnCtx) (env : OwnEnv) (liveAfter : List String)
    (inExprBorrows : List BorrowOrigin) (e : TExpr) :
    Except OwnershipError (OwnEnv × List BorrowOrigin) := do
  match fuel with
  | 0 => throw { file := ctx.file, span := Span.point { offset := 0, line := 1, col := 1 }, message := "ownership checker recursion depth exceeded" }
  | fuel' + 1 =>
    match e with
    | .intLit _ _ | .floatLit _ _ | .boolLit _ _ | .charLit _ _ | .stringLit _ _ | .unitLit _
    | .topRef _ _ _ _ | .foreignRef _ _ _ _ | .builtinRef _ _ _ _ | .derivedCompareRef _ _ _ _ =>
      return (env, [])
    | .localVar name _ sp =>
      match lookupSlot name env with
      | none => return (env, [])
      | some slot =>
        match slot.status with
        | .moved msp =>
          throw { file := ctx.file, span := sp, message := s!"use of moved value `{name}` (previously moved at {msp.startPos.line}:{msp.startPos.col}; use `copy {name}` or borrow `&{name}`)" }
        | .live =>
          match slot.kind with
          | .copy => return (env, slot.origins)
          | .affine | .linear =>
            if slot.isCapturedReadOnly then
              throw { file := ctx.file, span := sp, message := s!"cannot move captured variable `{name}` out of closure (borrow `&{name}` or use `copy {name}`)" }
            checkNotBorrowed ctx.file sp slot env liveAfter inExprBorrows
            return (markMoved name sp env, slot.origins)
    | .borrow target _ sp =>
      if isPlaceExpr target then
        let origs <- checkExprBorrowed fuel' ctx env target
        return (env, origs)
      else
        let (env1, targetOrigs) <- checkExpr fuel' ctx env liveAfter inExprBorrows target
        let isAlreadyBorrow :=
          match applySubst ctx.subst (texprTy target) with
          | .borrow _ _ => true
          | _ => false
        if isAlreadyBorrow then return (env1, targetOrigs)
        else return (env1, unionOrigins targetOrigs [.localOwner "_temp" ctx.nextScope sp])
    | .copyExpr target srcIsBorrow ty sp =>
      if classifyOwnership ctx.tenv ctx.linVars ctx.subst ty == .linear then
        throw { file := ctx.file, span := sp, message := s!"cannot `copy` linear type `{ty.render}`" }
      let canHold <- tyCanCarryBorrowChecked 64 ctx.file sp ctx.tenv [] ctx.subst ty
      if srcIsBorrow then
        let (env1, origs) <- checkExpr fuel' ctx env liveAfter inExprBorrows target
        return (env1, if canHold then origs else [])
      else if isPlaceExpr target then
        -- Copying an owned local place borrows it without moving it, preserving any inner borrows/closures!
        let origs <- checkExprBorrowed fuel' ctx env target
        return (env, if canHold then origs else [])
      else
        let (env1, origs) <- checkExpr fuel' ctx env liveAfter inExprBorrows target
        return (env1, if canHold then origs else [])
    | .fieldAccess target viaBorrow recName recArgs fieldName fieldIdx ty sp =>
      let canHold <- tyCanCarryBorrowChecked 64 ctx.file sp ctx.tenv [] ctx.subst ty
      if viaBorrow then
        let (env1, origs) <- checkExpr fuel' ctx env liveAfter inExprBorrows target
        return (env1, if canHold then origs else [])
      else
        let isCopyField := classifyOwnership ctx.tenv ctx.linVars ctx.subst ty == .copy
        -- Reject owned field extraction (or rvalue field projection) that would drop a linear sibling field!
        if !isCopyField || !isPlaceExpr target then
          if let some rinfo := ctx.tenv.findRecord recName then
            let mapping := rinfo.typeParams.zip recArgs
            let mut idx : Nat := 0
            for (sibName, rawFty) in rinfo.fields do
              if idx != fieldIdx then
                let instFty <- instFieldTyChecked ctx.file sp mapping rawFty
                if classifyOwnership ctx.tenv ctx.linVars ctx.subst instFty == .linear then
                  throw { file := ctx.file, span := sp, message := s!"cannot extract field `.{fieldName}` from linear record `{rinfo.displayName}` because sibling field `{sibName}` is linear and would be dropped (destructure the record explicitly instead)" }
              idx := idx + 1
        -- Reading a `Copy` field (including `&'a T` fields!) from an owned record place borrows without moving!
        if isCopyField then
          if isPlaceExpr target then
            let origs <- checkExprBorrowed fuel' ctx env target
            return (env, if canHold then origs else [])
          else
            let (env1, origs) <- checkExpr fuel' ctx env liveAfter inExprBorrows target
            return (env1, if canHold then origs else [])
        else
          let (env1, origs) <- checkExpr fuel' ctx env liveAfter inExprBorrows target
          return (env1, if canHold then origs else [])
    | .recordUpdate base _ _ updates _ sp =>
      -- Evaluate all update RHS values BEFORE moving `base` (so `{ s | x = s.x + 1 }` works!).
      let mut curEnv := env
      let mut curBorrows := inExprBorrows
      let mut allOrigs : List BorrowOrigin := []
      let baseUsed <- collectUsedVarsChecked 512 ctx.file sp [] base
      let mut remUpdates := updates
      for (_, valExpr) in updates do
        remUpdates := remUpdates.drop 1
        let laterU <- remUpdates.foldlM (fun a (_, v) => do
          .ok (a ++ (<- collectUsedVarsChecked 512 ctx.file sp [] v))) (baseUsed ++ liveAfter)
        let (envNext, origs) <- checkExpr fuel' ctx curEnv laterU curBorrows valExpr
        curEnv := envNext
        curBorrows := unionOrigins curBorrows origs
        allOrigs := unionOrigins allOrigs origs
      let (envEnd, baseOrigs) <- checkExpr fuel' ctx curEnv liveAfter curBorrows base
      return (envEnd, unionOrigins baseOrigs allOrigs)
    | .ctorVal _ _ _ args _ sp | .tupleLit args _ sp | .arrayLit args _ _ sp =>
      let mut curEnv := env
      let mut curBorrows := inExprBorrows
      let mut allOrigs : List BorrowOrigin := []
      let mut rem := args
      for a in args do
        rem := rem.drop 1
        let later <- rem.foldlM (fun acc x => do
          .ok (acc ++ (<- collectUsedVarsChecked 512 ctx.file sp [] x))) liveAfter
        let (envNext, origs) <- checkExpr fuel' ctx curEnv later curBorrows a
        curEnv := envNext
        curBorrows := unionOrigins curBorrows origs
        allOrigs := unionOrigins allOrigs origs
      return (curEnv, allOrigs)
    | .recordLit _ _ fields _ sp =>
      let exprs := fields.map Prod.snd
      let mut curEnv := env
      let mut curBorrows := inExprBorrows
      let mut allOrigs : List BorrowOrigin := []
      let mut rem := exprs
      for a in exprs do
        rem := rem.drop 1
        let later <- rem.foldlM (fun acc x => do
          .ok (acc ++ (<- collectUsedVarsChecked 512 ctx.file sp [] x))) liveAfter
        let (envNext, origs) <- checkExpr fuel' ctx curEnv later curBorrows a
        curEnv := envNext
        curBorrows := unionOrigins curBorrows origs
        allOrigs := unionOrigins allOrigs origs
      return (curEnv, allOrigs)
    | .unary _ arg _ _ =>
      checkExpr fuel' ctx env liveAfter inExprBorrows arg
    | .binary .and lhs rhs _ _ sp | .binary .or lhs rhs _ _ sp =>
      -- Short-circuiting: RHS only runs conditionally, so treat RHS as conditional branch!
      let rhsUsed <- collectUsedVarsChecked 512 ctx.file sp [] rhs
      let (env1, _) <- checkExpr fuel' ctx env (rhsUsed ++ liveAfter) inExprBorrows lhs
      let (env2, _) <- checkExpr fuel' ctx env1 liveAfter inExprBorrows rhs
      let merged <- mergeBranchEnvs ctx.file sp env1 [env1, env2]
      return (merged, [])
    | .binary .eq lhs rhs _ _ sp | .binary .neq lhs rhs _ _ sp =>
      -- Built-in `==` / `!=` borrows place operands read-only without moving them!
      let rhsUsed <- collectUsedVarsChecked 512 ctx.file sp [] rhs
      let (env1, o1) <-
        if isPlaceExpr lhs then
          let os <- checkExprBorrowed fuel' ctx env lhs
          pure (env, os)
        else
          checkExpr fuel' ctx env (rhsUsed ++ liveAfter) inExprBorrows lhs
      let borrows2 := unionOrigins inExprBorrows o1
      let (env2, _) <-
        if isPlaceExpr rhs then
          let _ <- checkExprBorrowed fuel' ctx env1 rhs
          pure (env1, [])
        else
          checkExpr fuel' ctx env1 liveAfter borrows2 rhs
      return (env2, [])
    | .binary _ lhs rhs _ _ sp =>
      let rhsUsed <- collectUsedVarsChecked 512 ctx.file sp [] rhs
      let (env1, o1) <- checkExpr fuel' ctx env (rhsUsed ++ liveAfter) inExprBorrows lhs
      let (env2, _) <- checkExpr fuel' ctx env1 liveAfter (unionOrigins inExprBorrows o1) rhs
      return (env2, [])
    | .call callee args retTy sp =>
      let argsUsed <- args.foldlM (fun acc x => do
        .ok (acc ++ (<- collectUsedVarsChecked 512 ctx.file sp [] x))) liveAfter
      -- Calling a closure place (`f x`) borrows `f` without moving it!
      -- `calBorrowOrigs` prevents moving `f` inside its own args; `calCapOrigs` carries only
      -- borrows captured INSIDE `f` (not `f`'s own `.localOwner`, since `.lambda` forbids
      -- returning borrows to affine values owned by `f`'s closure env).
      let (env0, calBorrowOrigs, calCapOrigs) <-
        if isPlaceExpr callee then
          let os <- checkExprBorrowed fuel' ctx env callee
          let capOs :=
            match callee with
            | .localVar cname _ _ =>
              match lookupSlot cname env with
              | some slot => slot.origins
              | none => []
            | _ => os
          pure (env, os, capOs)
        else do
          let (e0, os) <- checkExpr fuel' ctx env argsUsed inExprBorrows callee
          pure (e0, os, os)
      let mut curEnv := env0
      let mut curBorrows := unionOrigins inExprBorrows calBorrowOrigs
      let mut perArgOrigs : List (List BorrowOrigin) := []
      let mut allArgOrigs : List BorrowOrigin := []
      let mut rem := args
      let isTaskScopeCall :=
        match callee with
        | .builtinRef .taskScope _ _ _ => true
        | _ => false
      let argCtx :=
        if isTaskScopeCall then
          match args with
          | [.lambda _ _ _ _] => { ctx with taskScopeBarrier := some (ctx.nextScope + 2) }
          | _ => { ctx with taskScopeBarrier := some (ctx.nextScope + 1) }
        else ctx
      for a in args do
        rem := rem.drop 1
        let later <- rem.foldlM (fun acc x => do
          .ok (acc ++ (<- collectUsedVarsChecked 512 ctx.file sp [] x))) liveAfter
        let (envNext, origs) <- checkExpr fuel' argCtx curEnv later curBorrows a
        curEnv := envNext
        curBorrows := unionOrigins curBorrows origs
        perArgOrigs := perArgOrigs ++ [origs]
        allArgOrigs := unionOrigins allArgOrigs origs
      -- Structured concurrency safety: spawned tasks join when `Task.scope` exits, so
      -- `Task.spawn` (and any helper receiving a `Scope` handle) may NEVER borrow locals
      -- declared inside the scope (or any local inside a separate `Scope`-taking helper).
      let isTaskSpawnCall :=
        match callee with
        | .builtinRef .taskSpawn _ _ _ => true
        | _ => false
      let passesScopeArg :=
        !isTaskScopeCall &&
        args.any (fun a => tyContainsScope 64 ctx.file sp ctx.tenv [] ctx.subst (texprTy a))
      if isTaskSpawnCall || passesScopeArg then
        let checkOrigs := unionOrigins calCapOrigs allArgOrigs
        match ctx.taskScopeBarrier with
        | some barrier =>
          for orig in checkOrigs do
            match orig with
            | .localOwner vname ownerScope _ =>
              if ownerScope >= barrier then
                throw { file := ctx.file, span := sp
                      , message := s!"spawned task cannot borrow local variable `{vname}` declared inside `Task.scope` (declare it outside `Task.scope` or move it via the task payload)" }
            | .paramLifetime _ => pure ()
        | none =>
          for orig in checkOrigs do
            match orig with
            | .localOwner vname _ _ =>
              throw { file := ctx.file, span := sp
                      , message := s!"spawned task cannot borrow local variable `{vname}` inside a `Scope`-receiving function (pass it as a `&'a` parameter from outside `Task.scope` or move it via the task payload)" }
            | .paramLifetime _ => pure ()
      -- Propagate callee closure origins AND argument borrow origins whenever `retTy` can hold borrows/closures!
      let retCanHold <- tyCanCarryBorrowChecked 64 ctx.file sp ctx.tenv [] ctx.subst retTy
      let retLts <- extractBorrowLifetimesChecked 128 ctx.file sp ctx.subst retTy
      let outerCalBorrowLt? : Option String :=
        match applySubst ctx.subst (texprTy callee) with
        | .borrow lt _ => some lt
        | _ => none
      let calCaptureOrigs :=
        match outerCalBorrowLt? with
        | none => calCapOrigs
        | some olt =>
          -- Calling a borrowed closure parameter `&'olt (a -> b)` only borrows the closure
          -- struct for the duration of the call; strip `paramLifetime olt` unless `retTy`
          -- itself mentions `olt`, while preserving all `.localOwner` & inner captured lifetimes!
          if retLts.contains olt then calCapOrigs
          else calCapOrigs.filter (fun o => o != .paramLifetime olt)
      let retOrigs <-
        if !retCanHold then pure []
        else if retLts.isEmpty then
          -- Returning a closure or polymorphic type: keep all `.localOwner`s & callee captures,
          -- and only strip a `.paramLifetime lt` that belonged strictly to a non-returned
          -- parameter borrow (e.g. `&(a -> b)` in `mapTree : Tree a -> &(a -> b) -> Tree b`).
          let filteredArgOrigs <-
            match applySubst ctx.subst (texprTy callee) with
            | .fn paramTys calleeRetTy | .borrow _ (.fn paramTys calleeRetTy) => do
              let sigRetLts <- extractBorrowLifetimesChecked 128 ctx.file sp ctx.subst calleeRetTy
              (paramTys.zip perArgOrigs).foldlM (fun acc (pty, aOrigs) => do
                let pLts <- extractBorrowLifetimesChecked 128 ctx.file sp ctx.subst pty
                let kept := aOrigs.filter fun o =>
                  match o with
                  | .paramLifetime lt => !(pLts.contains lt && !sigRetLts.contains lt)
                  | .localOwner _ _ _ => true
                pure (unionOrigins acc kept)) []
            | _ => pure allArgOrigs
          pure (unionOrigins calCaptureOrigs filteredArgOrigs)
        else
          let calleeTy :=
            match applySubst ctx.subst (texprTy callee) with
            | .borrow _ inner => inner
            | other => other
          match calleeTy with
          | .fn paramTys calleeRetTy => do
            let sigRetLts <- extractBorrowLifetimesChecked 128 ctx.file sp ctx.subst calleeRetTy
            let retHasFnOrVar := tyContainsFnOrVar 64 ctx.file sp ctx.tenv [] ctx.subst calleeRetTy
            -- Keep origins from any arg whose param type shares a lifetime with `sigRetLts`,
            -- OR (when `calleeRetTy` can hold a closure/poly value) any arg whose param type can
            -- carry an unlabeled closure/poly value (even wrapped inside an unrelated lifetime
            -- like `Wrap 'b` — closes `C1-S1-1`!).
            let matched <- (paramTys.zip perArgOrigs).foldlM (fun acc (pty, aOrigs) => do
              let pLts <- extractBorrowLifetimesChecked 128 ctx.file sp ctx.subst pty
              if pLts.any (fun lt => sigRetLts.contains lt) then
                pure (unionOrigins acc aOrigs)
              else if retHasFnOrVar && tyContainsFnOrVar 64 ctx.file sp ctx.tenv [] ctx.subst pty then
                pure (unionOrigins acc aOrigs)
              else pure acc) []
            let fromArgs := if matched.isEmpty && !allArgOrigs.isEmpty then allArgOrigs else matched
            pure (unionOrigins calCaptureOrigs fromArgs)
          | _ => pure (unionOrigins calCaptureOrigs allArgOrigs)
      return (curEnv, retOrigs)
    | .lambda params body _ sp =>
      -- 1. Check all captured outer variables: FORBID capturing `linear` values (SPEC.md Section 3)!
      let lamScope := ctx.nextScope + 1
      let paramNames <- params.foldlM (fun acc (p, _) => do
        .ok (acc ++ (<- collectPatNamesChecked 128 ctx.file sp p))) []
      let freeOuter <- collectUsedVarsChecked 1024 ctx.file sp paramNames body
      let mut curEnv := env
      let mut capOrigins : List BorrowOrigin := []
      let mut capturedEnv : OwnEnv := []
      let mut seenCap : List String := []
      for vname in freeOuter do
        if !seenCap.contains vname then
          seenCap := vname :: seenCap
          if let some slot := lookupSlot vname curEnv then
            match slot.status with
            | .moved msp =>
              throw { file := ctx.file, span := sp, message := s!"closure captures already-moved value `{vname}` (moved at {msp.startPos.line}:{msp.startPos.col})" }
            | .live =>
              match slot.kind with
              | .linear =>
                throw { file := ctx.file, span := sp, message := s!"closures may not capture linear value `{vname}` (pass it as a lambda parameter instead)" }
              | .affine =>
                if slot.isCapturedReadOnly then
                  throw { file := ctx.file, span := sp, message := s!"nested closure cannot move outer captured variable `{vname}` (use `copy {vname}` or `&{vname}`)" }
                checkNotBorrowed ctx.file sp slot curEnv liveAfter inExprBorrows
                curEnv := markMoved vname sp curEnv
                capOrigins := unionOrigins capOrigins slot.origins
                -- Moved affine capture is now owned by the closure env: assign `scopeId := lamScope`
                -- so the lambda body cannot return `&vname` (which would dangle when closure drops!).
                capturedEnv := capturedEnv ++ [{ slot with status := .live, scopeId := lamScope, isCapturedReadOnly := true }]
              | .copy =>
                capOrigins := unionOrigins capOrigins slot.origins
                -- Copy captures are copied by value into the closure's env, so assign
                -- `scopeId := lamScope` to forbid returning `&vname` referencing the closure env
                -- (borrows stored inside `slot.origins` are preserved cleanly by `checkExprBorrowed`!).
                capturedEnv := capturedEnv ++ [{ slot with scopeId := lamScope }]
      -- 2. Check lambda body with lambda params (which MAY be `linear`!) + captured non-linear vars.
      let lamCtx := { ctx with nextScope := lamScope }
      let mut lamParamSlots : List VarSlot := []
      for (pp, _) in params do
        let ps <- bindTPatSlots ctx.file ctx.tenv ctx.linVars ctx.subst lamScope false [] pp
        lamParamSlots := ps ++ lamParamSlots
      let (lamEndEnv, lamOrigs) <- checkExpr fuel' lamCtx (lamParamSlots ++ capturedEnv) [] [] body
      checkLinearDischarged ctx.file lamScope lamEndEnv
      checkNoEscapingScopeBorrow ctx.file sp lamScope lamOrigs
      return (curEnv, unionOrigins capOrigins lamOrigs)
    | .letIn binds body _ sp =>
      let letScope := ctx.nextScope + 1
      let innerCtx := { ctx with nextScope := letScope }
      let mut curEnv := env
      let bodyUsed <- collectUsedVarsChecked 512 ctx.file sp [] body
      let mut remBinds := binds
      for b in binds do
        remBinds := remBinds.drop 1
        let later <-
          remBinds.foldlM (fun acc nb => do
            .ok (acc ++ (<- collectUsedVarsChecked 512 ctx.file sp [] nb.rhs))) (bodyUsed ++ liveAfter)
        let (envAfterRhs, rhsOrigs) <- checkExpr fuel' innerCtx curEnv later inExprBorrows b.rhs
        let newSlots <- bindTPatSlots ctx.file ctx.tenv ctx.linVars ctx.subst letScope false rhsOrigs b.pat
        curEnv := newSlots ++ envAfterRhs
      let (envEnd, bodyOrigs) <- checkExpr fuel' innerCtx curEnv liveAfter inExprBorrows body
      checkLinearDischarged ctx.file letScope envEnd
      checkNoEscapingScopeBorrow ctx.file sp letScope bodyOrigs
      let outerEnv := envEnd.filter (fun s => s.scopeId != letScope)
      return (outerEnv, bodyOrigs)
    | .caseGuards guards _ sp =>
      let mut curEnv := env
      let mut branchEnvs : List OwnEnv := []
      let mut allOrigs : List BorrowOrigin := []
      let mut remGs := guards
      for g in guards do
        remGs := remGs.drop 1
        let laterGuards <- remGs.foldlM (fun acc ng => do
          let cu <- match ng.cond with
            | some c => collectUsedVarsChecked 512 ctx.file sp [] c
            | none => .ok []
          let bu <- collectUsedVarsChecked 512 ctx.file sp [] ng.body
          .ok (acc ++ cu ++ bu)) liveAfter
        let bodyUsed <- collectUsedVarsChecked 512 ctx.file sp [] g.body
        match g.cond with
        | some condExpr =>
          let (envAfterCond, _) <- checkExpr fuel' ctx curEnv (bodyUsed ++ laterGuards) inExprBorrows condExpr
          curEnv := envAfterCond
        | none => pure ()
        let (envArm, armOrigs) <- checkExpr fuel' ctx curEnv liveAfter inExprBorrows g.body
        branchEnvs := branchEnvs ++ [envArm]
        allOrigs := unionOrigins allOrigs armOrigs
      let merged <- mergeBranchEnvs ctx.file sp env branchEnvs
      return (merged, allOrigs)
    | .caseOf scrut _ viaBorrow arms _ sp =>
      let armsUsed <- arms.foldlM (fun acc a => do
        let pNames <- collectPatNamesChecked 128 ctx.file sp a.pat
        let au <-
          match a.body with
          | some b => collectUsedVarsChecked 512 ctx.file sp pNames b
          | none => a.guards.foldlM (fun ga g => do
              let cu <- match g.cond with
                | some c => collectUsedVarsChecked 512 ctx.file sp pNames c
                | none => .ok []
              let bu <- collectUsedVarsChecked 512 ctx.file sp pNames g.body
              .ok (ga ++ cu ++ bu)) []
        .ok (acc ++ au)) liveAfter
      let (envAfterScrut, scrutOrigs) <-
        checkExpr fuel' ctx env (armsUsed ++ liveAfter) inExprBorrows scrut
      let mut branchEnvs : List OwnEnv := []
      let mut allOrigs : List BorrowOrigin := []
      let armScope := ctx.nextScope + 1
      let armCtx := { ctx with nextScope := armScope }
      for arm in arms do
        let patSlots <- bindTPatSlots ctx.file ctx.tenv ctx.linVars ctx.subst armScope viaBorrow scrutOrigs arm.pat
        let armStartEnv := patSlots ++ envAfterScrut
        let (armEndEnv, armOrigs) <-
          match arm.body with
          | some b => checkExpr fuel' armCtx armStartEnv liveAfter inExprBorrows b
          | none =>
            checkExpr fuel' armCtx armStartEnv liveAfter inExprBorrows (.caseGuards arm.guards .unit sp)
        checkLinearDischarged ctx.file armScope armEndEnv
        checkNoEscapingScopeBorrow ctx.file sp armScope armOrigs
        branchEnvs := branchEnvs ++ [armEndEnv.filter (fun s => s.scopeId != armScope)]
        allOrigs := unionOrigins allOrigs armOrigs
      let merged <- mergeBranchEnvs ctx.file sp envAfterScrut branchEnvs
      return (merged, allOrigs)

/-- Substitute lifetime parameters `ltMap` and type parameters `tvMap` in an `InferTy`
    for positional return-lifetime checking (`C1-S1-4`). -/
private def instLifetimesAndVars (fuel : Nat) (ltMap : List (String × String))
    (tvMap : List (Nat × InferTy)) (t : InferTy) : InferTy :=
  match fuel with
  | 0 => t
  | fuel' + 1 =>
    match t with
    | .tVar id => match tvMap.find? (fun (k, _) => k == id) with | some (_, ty) => ty | none => .tVar id
    | .borrow lt inner =>
      let lt' := match ltMap.find? (fun (k, _) => k == lt) with | some (_, r) => r | none => lt
      .borrow lt' (instLifetimesAndVars fuel' ltMap tvMap inner)
    | .array e => .array (instLifetimesAndVars fuel' ltMap tvMap e)
    | .arena e => .arena (instLifetimesAndVars fuel' ltMap tvMap e)
    | .arenaId e => .arenaId (instLifetimesAndVars fuel' ltMap tvMap e)
    | .slotMap e => .slotMap (instLifetimesAndVars fuel' ltMap tvMap e)
    | .slotId e => .slotId (instLifetimesAndVars fuel' ltMap tvMap e)
    | .gcArena e => .gcArena (instLifetimesAndVars fuel' ltMap tvMap e)
    | .gcId e => .gcId (instLifetimesAndVars fuel' ltMap tvMap e)
    | .sender e => .sender (instLifetimesAndVars fuel' ltMap tvMap e)
    | .receiver e => .receiver (instLifetimesAndVars fuel' ltMap tvMap e)
    | .reply e => .reply (instLifetimesAndVars fuel' ltMap tvMap e)
    | .awaiter e => .awaiter (instLifetimesAndVars fuel' ltMap tvMap e)
    | .reqSender q r => .reqSender (instLifetimesAndVars fuel' ltMap tvMap q) (instLifetimesAndVars fuel' ltMap tvMap r)
    | .reqReceiver q r => .reqReceiver (instLifetimesAndVars fuel' ltMap tvMap q) (instLifetimesAndVars fuel' ltMap tvMap r)
    | .tuple es => .tuple (es.map (instLifetimesAndVars fuel' ltMap tvMap))
    | .con n lts args =>
      let lts' := lts.map (fun lt => match ltMap.find? (fun (k, _) => k == lt) with | some (_, r) => r | none => lt)
      .con n lts' (args.map (instLifetimesAndVars fuel' ltMap tvMap))
    | .fn ps r => .fn (ps.map (instLifetimesAndVars fuel' ltMap tvMap)) (instLifetimesAndVars fuel' ltMap tvMap r)
    | other => other

/-- Structured positional param-lifetime origins (`C1-S1-4`, `REG-S1A-3`): preserves per-field
    lifetime positions across tuples, records, constructors, destructuring `let`/`case`, and
    function calls so valid `let (x, y) = (a, b) in (x, y)` passes while `(idStr b, idStr a)`,
    `([b], [a])`, and `((\_ -> b) 0, a)` are rejected fail-closed! -/
private inductive PosOrigins where
  | leaf (lts : List String)
  | tuple (elems : List PosOrigins)
  | record (name : String) (fields : List (String × PosOrigins))
  | ctor (ctorName : String) (args : List PosOrigins)

private def addUniqueLts (acc xs : List String) : List String :=
  xs.foldl (fun a x => if a.contains x then a else a ++ [x]) acc

private def posFlatten (fuel : Nat) (p : PosOrigins) : List String :=
  match fuel with
  | 0 => []
  | fuel' + 1 =>
    match p with
    | .leaf lts => addUniqueLts [] lts
    | .tuple es => es.foldl (fun acc e => addUniqueLts acc (posFlatten fuel' e)) []
    | .record _ fs => fs.foldl (fun acc (_, fe) => addUniqueLts acc (posFlatten fuel' fe)) []
    | .ctor _ args => args.foldl (fun acc a => addUniqueLts acc (posFlatten fuel' a)) []

private def posAddLts (fuel : Nat) (extra : List String) (p : PosOrigins) : PosOrigins :=
  if extra.isEmpty then p
  else
    match fuel with
    | 0 => .leaf (addUniqueLts extra (posFlatten 64 p))
    | fuel' + 1 =>
      match p with
      | .leaf lts => .leaf (addUniqueLts lts extra)
      | .tuple es => .tuple (es.map (posAddLts fuel' extra))
      | .record n fs => .record n (fs.map (fun (fn, fp) => (fn, posAddLts fuel' extra fp)))
      | .ctor cn args => .ctor cn (args.map (posAddLts fuel' extra))

private def posMerge (fuel : Nat) (a b : PosOrigins) : PosOrigins :=
  match fuel with
  | 0 => .leaf (addUniqueLts (posFlatten 64 a) (posFlatten 64 b))
  | fuel' + 1 =>
    match a, b with
    | .leaf l1, .leaf l2 => .leaf (addUniqueLts l1 l2)
    | .tuple e1, .tuple e2 =>
      if e1.length == e2.length then
        .tuple ((e1.zip e2).map (fun (x, y) => posMerge fuel' x y))
      else .leaf (addUniqueLts (posFlatten fuel' a) (posFlatten fuel' b))
    | .record n1 f1, .record n2 f2 =>
      if n1 == n2 && f1.length == f2.length then
        .record n1 (f1.map fun (fn, p1) =>
          match f2.find? (fun (fn2, _) => fn2 == fn) with
          | some (_, p2) => (fn, posMerge fuel' p1 p2)
          | none => (fn, p1))
      else .leaf (addUniqueLts (posFlatten fuel' a) (posFlatten fuel' b))
    | .ctor c1 a1, .ctor c2 a2 =>
      if c1 == c2 && a1.length == a2.length then
        .ctor c1 ((a1.zip a2).map (fun (x, y) => posMerge fuel' x y))
      else .leaf (addUniqueLts (posFlatten fuel' a) (posFlatten fuel' b))
    | _, _ => .leaf (addUniqueLts (posFlatten fuel' a) (posFlatten fuel' b))

private def bindTPatPos (fuel : Nat) (pat : TPat) (val : PosOrigins) : List (String × PosOrigins) :=
  match fuel with
  | 0 => []
  | fuel' + 1 =>
    match pat with
    | .wild _ _ | .intLit _ _ | .boolLit _ _ | .charLit _ _ | .unitLit _ => []
    | .var name _ _ => [(name, val)]
    | .tuple ps _ _ =>
      match val with
      | .tuple es =>
        if ps.length == es.length then
          (ps.zip es).flatMap (fun (p, v) => bindTPatPos fuel' p v)
        else
          let flat := PosOrigins.leaf (posFlatten 64 val)
          ps.flatMap (fun p => bindTPatPos fuel' p flat)
      | _ =>
        let flat := PosOrigins.leaf (posFlatten 64 val)
        ps.flatMap (fun p => bindTPatPos fuel' p flat)
    | .record rname _ fs _ _ _ =>
      match val with
      | .record vn vfs =>
        if vn == rname then
          fs.flatMap fun (fname, _, fpat) =>
            let fv := match vfs.find? (fun (n, _) => n == fname) with
              | some (_, p) => p
              | none => .leaf (posFlatten 64 val)
            bindTPatPos fuel' fpat fv
        else
          let flat := PosOrigins.leaf (posFlatten 64 val)
          fs.flatMap (fun (_, _, fpat) => bindTPatPos fuel' fpat flat)
      | _ =>
        let flat := PosOrigins.leaf (posFlatten 64 val)
        fs.flatMap (fun (_, _, fpat) => bindTPatPos fuel' fpat flat)
    | .ctor cname _ _ ps _ _ =>
      match val with
      | .ctor vn vas =>
        if vn == cname && ps.length == vas.length then
          (ps.zip vas).flatMap (fun (p, v) => bindTPatPos fuel' p v)
        else
          let flat := PosOrigins.leaf (posFlatten 64 val)
          ps.flatMap (fun p => bindTPatPos fuel' p flat)
      | _ =>
        let flat := PosOrigins.leaf (posFlatten 64 val)
        ps.flatMap (fun p => bindTPatPos fuel' p flat)

private def inferTyToPosOrigins (fuel : Nat) (ctx : OwnCtx) (sp : Span) (ty : InferTy) :
    Except OwnershipError PosOrigins := do
  match fuel with
  | 0 => throw { file := ctx.file, span := sp, message := "lifetime positional analysis exceeded maximum type depth" }
  | fuel' + 1 =>
    match applySubst ctx.subst ty with
    | .borrow lt inner =>
      let innerPos <- inferTyToPosOrigins fuel' ctx sp inner
      pure (posAddLts 64 [lt] innerPos)
    | .tuple es =>
      let ePos <- es.mapM (inferTyToPosOrigins fuel' ctx sp)
      pure (.tuple ePos)
    | .con rn lts rargs =>
      if let some rinfo := ctx.tenv.findRecord rn then
        let ltMap := rinfo.lifetimeParams.zip lts
        let tvMap := rinfo.typeParams.zip rargs
        let fPos <- rinfo.fields.mapM fun (fname, rawFty) => do
          let instFty := instLifetimesAndVars 64 ltMap tvMap rawFty
          pure (fname, <- inferTyToPosOrigins fuel' ctx sp instFty)
        pure (.record rn fPos)
      else if let some adt := ctx.tenv.findAdt rn then
        if adt.ctors.length == 1 then
          match adt.ctors with
          | [cinfo] =>
            let ltMap := cinfo.lifetimeParams.zip lts
            let tvMap := cinfo.typeParams.zip rargs
            let aPos <- cinfo.fieldTys.mapM fun rawFty => do
              let instFty := instLifetimesAndVars 64 ltMap tvMap rawFty
              inferTyToPosOrigins fuel' ctx sp instFty
            pure (.ctor cinfo.name aPos)
          | _ =>
            let ltsAll <- extractBorrowLifetimesChecked 128 ctx.file sp ctx.subst (.con rn lts rargs)
            pure (.leaf ltsAll)
        else
          let ltsAll <- extractBorrowLifetimesChecked 128 ctx.file sp ctx.subst (.con rn lts rargs)
          pure (.leaf ltsAll)
      else
        let ltsAll <- extractBorrowLifetimesChecked 128 ctx.file sp ctx.subst (.con rn lts rargs)
        pure (.leaf ltsAll)
    | other =>
      let ltsAll <- extractBorrowLifetimesChecked 128 ctx.file sp ctx.subst other
      pure (.leaf ltsAll)

/-- Collect formal-to-actual lifetime bindings by structurally aligning a callee's parameter type
    against an argument's `PosOrigins` (`REG-S1A-3`). -/
private def collectParamLtBindings (fuel : Nat) (ctx : OwnCtx) (sp : Span)
    (formalTy : InferTy) (actual : PosOrigins) :
    Except OwnershipError (List (String × List String)) := do
  match fuel with
  | 0 => throw { file := ctx.file, span := sp, message := "lifetime positional analysis exceeded maximum call type depth" }
  | fuel' + 1 =>
    match applySubst ctx.subst formalTy, actual with
    | .borrow flt inner, act =>
      let innerBinds <- collectParamLtBindings fuel' ctx sp inner act
      pure ((flt, posFlatten 64 act) :: innerBinds)
    | .tuple ftys, .tuple aelems =>
      if ftys.length == aelems.length then
        (ftys.zip aelems).foldlM (fun acc (ft, ae) => do
          pure (acc ++ (<- collectParamLtBindings fuel' ctx sp ft ae))) []
      else
        let flts <- extractBorrowLifetimesChecked 128 ctx.file sp ctx.subst (.tuple ftys)
        let alts := posFlatten 64 (.tuple aelems)
        pure (flts.map (fun flt => (flt, alts)))
    | .con rn flts fargs, .record vn vfs =>
      if rn == vn then
        if let some rinfo := ctx.tenv.findRecord rn then
          let ltMap := rinfo.lifetimeParams.zip flts
          let tvMap := rinfo.typeParams.zip fargs
          rinfo.fields.foldlM (fun acc (fname, rawFty) => do
            let instFty := instLifetimesAndVars 64 ltMap tvMap rawFty
            let fv := match vfs.find? (fun (n, _) => n == fname) with
              | some (_, p) => p
              | none => .leaf (posFlatten 64 (.record vn vfs))
            pure (acc ++ (<- collectParamLtBindings fuel' ctx sp instFty fv))) []
        else
          let fltsAll <- extractBorrowLifetimesChecked 128 ctx.file sp ctx.subst (.con rn flts fargs)
          let alts := posFlatten 64 (.record vn vfs)
          pure (fltsAll.map (fun flt => (flt, alts)))
      else
        let fltsAll <- extractBorrowLifetimesChecked 128 ctx.file sp ctx.subst (.con rn flts fargs)
        let alts := posFlatten 64 (.record vn vfs)
        pure (fltsAll.map (fun flt => (flt, alts)))
    | .con an flts fargs, .ctor cn aargs =>
      if let some adt := ctx.tenv.findAdt an then
        if let some cinfo := adt.ctors.find? (fun c => c.name == cn) then
          if cinfo.fieldTys.length == aargs.length then
            let ltMap := cinfo.lifetimeParams.zip flts
            let tvMap := cinfo.typeParams.zip fargs
            (cinfo.fieldTys.zip aargs).foldlM (fun acc (rawFty, ae) => do
              let instFty := instLifetimesAndVars 64 ltMap tvMap rawFty
              pure (acc ++ (<- collectParamLtBindings fuel' ctx sp instFty ae))) []
          else
            let fltsAll <- extractBorrowLifetimesChecked 128 ctx.file sp ctx.subst (.con an flts fargs)
            let alts := posFlatten 64 (.ctor cn aargs)
            pure (fltsAll.map (fun flt => (flt, alts)))
        else
          let fltsAll <- extractBorrowLifetimesChecked 128 ctx.file sp ctx.subst (.con an flts fargs)
          let alts := posFlatten 64 (.ctor cn aargs)
          pure (fltsAll.map (fun flt => (flt, alts)))
      else
        let fltsAll <- extractBorrowLifetimesChecked 128 ctx.file sp ctx.subst (.con an flts fargs)
        let alts := posFlatten 64 (.ctor cn aargs)
        pure (fltsAll.map (fun flt => (flt, alts)))
    | other, act =>
      let fltsAll <- extractBorrowLifetimesChecked 128 ctx.file sp ctx.subst other
      let alts := posFlatten 64 act
      pure (fltsAll.map (fun flt => (flt, alts)))

private def lookupLtBinds (binds : List (String × List String)) (flt : String) : List String :=
  binds.foldl (fun acc (k, vs) => if k == flt then addUniqueLts acc vs else acc) []

/-- Instantiate a callee's return type into a `PosOrigins` tree using collected formal→actual
    lifetime bindings (`REG-S1A-3`). -/
private def projectRetPosOrigins (fuel : Nat) (ctx : OwnCtx) (sp : Span)
    (binds : List (String × List String)) (retTy : InferTy) :
    Except OwnershipError PosOrigins := do
  match fuel with
  | 0 => throw { file := ctx.file, span := sp, message := "lifetime positional analysis exceeded maximum return type depth" }
  | fuel' + 1 =>
    match applySubst ctx.subst retTy with
    | .borrow flt inner =>
      let innerPos <- projectRetPosOrigins fuel' ctx sp binds inner
      pure (posAddLts 64 (lookupLtBinds binds flt) innerPos)
    | .tuple es =>
      let ePos <- es.mapM (projectRetPosOrigins fuel' ctx sp binds)
      pure (.tuple ePos)
    | .con rn flts rargs =>
      if let some rinfo := ctx.tenv.findRecord rn then
        let ltMap := rinfo.lifetimeParams.zip flts
        let tvMap := rinfo.typeParams.zip rargs
        let fPos <- rinfo.fields.mapM fun (fname, rawFty) => do
          let instFty := instLifetimesAndVars 64 ltMap tvMap rawFty
          pure (fname, <- projectRetPosOrigins fuel' ctx sp binds instFty)
        pure (.record rn fPos)
      else if let some adt := ctx.tenv.findAdt rn then
        if adt.ctors.length == 1 then
          match adt.ctors with
          | [cinfo] =>
            let ltMap := cinfo.lifetimeParams.zip flts
            let tvMap := cinfo.typeParams.zip rargs
            let aPos <- cinfo.fieldTys.mapM fun rawFty => do
              let instFty := instLifetimesAndVars 64 ltMap tvMap rawFty
              projectRetPosOrigins fuel' ctx sp binds instFty
            pure (.ctor cinfo.name aPos)
          | _ =>
            let fltsAll <- extractBorrowLifetimesChecked 128 ctx.file sp ctx.subst (.con rn flts rargs)
            pure (.leaf (fltsAll.foldl (fun acc flt => addUniqueLts acc (lookupLtBinds binds flt)) []))
        else
          let fltsAll <- extractBorrowLifetimesChecked 128 ctx.file sp ctx.subst (.con rn flts rargs)
          pure (.leaf (fltsAll.foldl (fun acc flt => addUniqueLts acc (lookupLtBinds binds flt)) []))
      else
        let fltsAll <- extractBorrowLifetimesChecked 128 ctx.file sp ctx.subst (.con rn flts rargs)
        pure (.leaf (fltsAll.foldl (fun acc flt => addUniqueLts acc (lookupLtBinds binds flt)) []))
    | other =>
      let fltsAll <- extractBorrowLifetimesChecked 128 ctx.file sp ctx.subst other
      pure (.leaf (fltsAll.foldl (fun acc flt => addUniqueLts acc (lookupLtBinds binds flt)) []))

/-- Exhaustive fail-closed evaluator computing structured `PosOrigins` for every `TExpr` (`REG-S1A-3`). -/
private def evalPosOrigins (fuel : Nat) (ctx : OwnCtx)
    (env : List (String × PosOrigins)) (e : TExpr) : Except OwnershipError PosOrigins := do
  match fuel with
  | 0 => throw { file := ctx.file, span := texprSpan e, message := "lifetime positional analysis exceeded maximum expression depth" }
  | fuel' + 1 =>
    let canCarry <- tyCanCarryBorrowChecked 64 ctx.file (texprSpan e) ctx.tenv [] ctx.subst (texprTy e)
    if !canCarry then
      pure (.leaf [])
    else
    match e with
    | .intLit _ _ | .floatLit _ _ | .boolLit _ _ | .charLit _ _
    | .stringLit _ _ | .unitLit _ | .topRef _ _ _ _ | .foreignRef _ _ _ _
    | .builtinRef _ _ _ _ | .derivedCompareRef _ _ _ _ =>
      pure (.leaf [])
    | .localVar name _ _ =>
      match env.find? (fun (k, _) => k == name) with
      | some (_, p) => pure p
      | none => pure (.leaf [])
    | .borrow target _ _ => evalPosOrigins fuel' ctx env target
    | .copyExpr target _ _ _ => evalPosOrigins fuel' ctx env target
    | .fieldAccess target _ _ _ fname _ _ _ =>
      let tPos <- evalPosOrigins fuel' ctx env target
      match tPos with
      | .record _ fs =>
        match fs.find? (fun (n, _) => n == fname) with
        | some (_, fp) => pure fp
        | none => pure (.leaf (posFlatten 64 tPos))
      | _ => pure (.leaf (posFlatten 64 tPos))
    | .tupleLit elems _ _ =>
      pure (.tuple (<- elems.mapM (evalPosOrigins fuel' ctx env)))
    | .recordLit rname _ fs _ _ =>
      let fPos <- fs.mapM fun (fname, fe) => do
        pure (fname, <- evalPosOrigins fuel' ctx env fe)
      pure (.record rname fPos)
    | .recordUpdate base rname _ updates _ _ =>
      let bPos <- evalPosOrigins fuel' ctx env base
      let updPos <- updates.mapM fun (steps, ue) => do
        pure (steps.map (·.fieldName), <- evalPosOrigins fuel' ctx env ue)
      match bPos with
      | .record vn bfs =>
        if vn == rname && updPos.all (fun (p, _) => p.length == 1) then
          let bfs' := bfs.map fun (fn, fp) =>
            match updPos.find? (fun (p, _) => p == [fn]) with
            | some (_, newP) => (fn, newP)
            | none => (fn, fp)
          pure (.record vn bfs')
        else
          let allFlat := updPos.foldl (fun acc (_, p) => addUniqueLts acc (posFlatten 64 p)) (posFlatten 64 bPos)
          pure (.leaf allFlat)
      | _ =>
        let allFlat := updPos.foldl (fun acc (_, p) => addUniqueLts acc (posFlatten 64 p)) (posFlatten 64 bPos)
        pure (.leaf allFlat)
    | .ctorVal cname _ _ args _ _ =>
      pure (.ctor cname (<- args.mapM (evalPosOrigins fuel' ctx env)))
    | .arrayLit elems _ _ _ =>
      let flat <- elems.foldlM (fun acc el => do
        pure (addUniqueLts acc (posFlatten 64 (<- evalPosOrigins fuel' ctx env el)))) []
      pure (.leaf flat)
    | .unary _ _ _ _ => pure (.leaf [])
    | .binary _ _ _ _ _ _ => pure (.leaf [])
    | .lambda params body _ _ =>
      let paramNames <- params.foldlM (fun acc (p, _) => do
        pure (acc ++ (<- collectPatNamesChecked 128 ctx.file (texprSpan e) p))) []
      let lamEnv := (paramNames.map (fun n => (n, PosOrigins.leaf []))) ++ env
      let bodyPos <- evalPosOrigins fuel' ctx lamEnv body
      pure (.leaf (posFlatten 64 bodyPos))
    | .letIn binds body _ _ =>
      let mut curEnv := env
      for b in binds do
        let rPos <- evalPosOrigins fuel' ctx curEnv b.rhs
        curEnv := bindTPatPos 64 b.pat rPos ++ curEnv
      evalPosOrigins fuel' ctx curEnv body
    | .caseGuards guards _ _ =>
      let mut acc? : Option PosOrigins := none
      for g in guards do
        let gp <- evalPosOrigins fuel' ctx env g.body
        acc? := match acc? with | none => some gp | some a => some (posMerge 64 a gp)
      pure (acc?.getD (.leaf []))
    | .caseOf scrut _ _ arms _ _ =>
      let sPos <- evalPosOrigins fuel' ctx env scrut
      let mut acc? : Option PosOrigins := none
      for arm in arms do
        let armEnv := bindTPatPos 64 arm.pat sPos ++ env
        match arm.body with
        | some b =>
          let bp <- evalPosOrigins fuel' ctx armEnv b
          acc? := match acc? with | none => some bp | some a => some (posMerge 64 a bp)
        | none =>
          for g in arm.guards do
            let gp <- evalPosOrigins fuel' ctx armEnv g.body
            acc? := match acc? with | none => some gp | some a => some (posMerge 64 a gp)
      pure (acc?.getD (.leaf []))
    | .call callee args retTy sp =>
      let retCanHold <- tyCanCarryBorrowChecked 64 ctx.file sp ctx.tenv [] ctx.subst retTy
      if !retCanHold then pure (.leaf [])
      else
        let calPos <- evalPosOrigins fuel' ctx env callee
        let argPosList <- args.mapM (evalPosOrigins fuel' ctx env)
        let retLts <- extractBorrowLifetimesChecked 128 ctx.file sp ctx.subst retTy
        let outerCalBorrowLt? : Option String :=
          match applySubst ctx.subst (texprTy callee) with
          | .borrow lt _ => some lt
          | _ => none
        let calFlat :=
          match outerCalBorrowLt? with
          | none => posFlatten 64 calPos
          | some olt =>
            if retLts.contains olt then posFlatten 64 calPos
            else (posFlatten 64 calPos).filter (· != olt)
        let allArgFlat := argPosList.foldl (fun acc p => addUniqueLts acc (posFlatten 64 p)) []
        let calleeTy :=
          match applySubst ctx.subst (texprTy callee) with
          | .borrow _ inner => inner
          | other => other
        match calleeTy with
        | .fn paramTys calleeRetTy =>
          let sigRetLts <- extractBorrowLifetimesChecked 128 ctx.file sp ctx.subst calleeRetTy
          if sigRetLts.isEmpty then
            -- Returning a closure/poly value: keep callee captures + args not strictly non-returned borrows.
            let keptArgs <- (paramTys.zip argPosList).foldlM (fun acc (pty, aPos) => do
              let pLts <- extractBorrowLifetimesChecked 128 ctx.file sp ctx.subst pty
              let aFlat := posFlatten 64 aPos
              let kept := aFlat.filter (fun lt => !(pLts.contains lt && !sigRetLts.contains lt))
              pure (addUniqueLts acc kept)) []
            pure (.leaf (addUniqueLts calFlat keptArgs))
          else
            let ltBinds <- (paramTys.zip argPosList).foldlM (fun acc (pty, aPos) => do
              pure (acc ++ (<- collectParamLtBindings 64 ctx sp pty aPos))) []
            let projPos <- projectRetPosOrigins 64 ctx sp ltBinds calleeRetTy
            let projFlat := posFlatten 64 projPos
            if projFlat.isEmpty && !allArgFlat.isEmpty then
              -- Fallback when callee signature lacks matching explicit lifetime binders.
              pure (.leaf (addUniqueLts calFlat allArgFlat))
            else
              pure (posAddLts 64 calFlat projPos)
        | _ =>
          pure (.leaf (addUniqueLts calFlat allArgFlat))

/-- Structural positional explicit-lifetime check comparing computed `PosOrigins` against the
    declared return `InferTy` (`C1-S1-4`, `REG-S1A-3`). Fails closed at fuel 0. -/
private def checkPosOrigins (fuel : Nat) (ctx : OwnCtx) (fnName : String) (sp : Span)
    (actual : PosOrigins) (expTy : InferTy) : Except OwnershipError Unit := do
  match fuel with
  | 0 => throw { file := ctx.file, span := sp, message := "lifetime positional check exceeded maximum type depth" }
  | fuel' + 1 =>
    let resExp := applySubst ctx.subst expTy
    match actual, resExp with
    | .tuple elems, .tuple expElems =>
      if elems.length == expElems.length then
        for (el, ety) in elems.zip expElems do
          checkPosOrigins fuel' ctx fnName sp el ety
      else
        let expLts <- extractBorrowLifetimesChecked 128 ctx.file sp ctx.subst resExp
        for lt in posFlatten 64 actual do
          if !expLts.contains lt then
            throw { file := ctx.file, span := sp
                  , message := s!"returned borrow lifetime `'{lt}` does not match declared return lifetime position in `{fnName}`" }
    | .record rname fs, .con rn lts rargs =>
      if rname == rn then
        if let some rinfo := ctx.tenv.findRecord rn then
          let ltMap := rinfo.lifetimeParams.zip lts
          let tvMap := rinfo.typeParams.zip rargs
          for (fname, fp) in fs do
            if let some (_, rawFty) := rinfo.fields.find? (fun (n, _) => n == fname) then
              let instFty := instLifetimesAndVars 64 ltMap tvMap rawFty
              checkPosOrigins fuel' ctx fnName sp fp instFty
        else
          let expLts <- extractBorrowLifetimesChecked 128 ctx.file sp ctx.subst resExp
          for lt in posFlatten 64 actual do
            if !expLts.contains lt then
              throw { file := ctx.file, span := sp
                    , message := s!"returned borrow lifetime `'{lt}` does not match declared return lifetime position in `{fnName}`" }
      else
        let expLts <- extractBorrowLifetimesChecked 128 ctx.file sp ctx.subst resExp
        for lt in posFlatten 64 actual do
          if !expLts.contains lt then
            throw { file := ctx.file, span := sp
                  , message := s!"returned borrow lifetime `'{lt}` does not match declared return lifetime position in `{fnName}`" }
    | .ctor cname args, .con an lts aargs =>
      if let some adt := ctx.tenv.findAdt an then
        if let some cinfo := adt.ctors.find? (fun c => c.name == cname) then
          if args.length == cinfo.fieldTys.length then
            let ltMap := cinfo.lifetimeParams.zip lts
            let tvMap := cinfo.typeParams.zip aargs
            for (ap, rawFty) in args.zip cinfo.fieldTys do
              let instFty := instLifetimesAndVars 64 ltMap tvMap rawFty
              checkPosOrigins fuel' ctx fnName sp ap instFty
          else
            let expLts <- extractBorrowLifetimesChecked 128 ctx.file sp ctx.subst resExp
            for lt in posFlatten 64 actual do
              if !expLts.contains lt then
                throw { file := ctx.file, span := sp
                      , message := s!"returned borrow lifetime `'{lt}` does not match declared return lifetime position in `{fnName}`" }
        else
          let expLts <- extractBorrowLifetimesChecked 128 ctx.file sp ctx.subst resExp
          for lt in posFlatten 64 actual do
            if !expLts.contains lt then
              throw { file := ctx.file, span := sp
                    , message := s!"returned borrow lifetime `'{lt}` does not match declared return lifetime position in `{fnName}`" }
      else
        let expLts <- extractBorrowLifetimesChecked 128 ctx.file sp ctx.subst resExp
        for lt in posFlatten 64 actual do
          if !expLts.contains lt then
            throw { file := ctx.file, span := sp
                  , message := s!"returned borrow lifetime `'{lt}` does not match declared return lifetime position in `{fnName}`" }
    | leafPos, _ =>
      let expLts <- extractBorrowLifetimesChecked 128 ctx.file sp ctx.subst resExp
      for lt in posFlatten 64 leafPos do
        if !expLts.contains lt then
          throw { file := ctx.file, span := sp
                , message := s!"returned borrow lifetime `'{lt}` does not match declared return lifetime position in `{fnName}`" }

/-- Verify affine ownership, read-only lifetimes, and linear discharge for every function in a `TModule`. -/
def checkModuleOwnership (tm : TModule) : Except OwnershipError Unit := do
  let tenv : TypeEnv := { adts := tm.adts, records := tm.records }
  for f in tm.functions do
    let fnScope : Nat := 1
    let ctx : OwnCtx :=
      { file := tm.file, tenv := tenv, subst := tm.subst, linVars := f.linearVars, nextScope := fnScope
      , taskScopeBarrier := none }
    let mut paramSlots : List VarSlot := []
    let mut paramPosEnv : List (String × PosOrigins) := []
    for (pp, pty) in f.params do
      let ps <- bindTPatSlots tm.file tenv f.linearVars tm.subst fnScope false [] pp
      paramSlots := ps ++ paramSlots
      let pPos <- inferTyToPosOrigins 64 ctx f.span pty
      paramPosEnv := bindTPatPos 64 pp pPos ++ paramPosEnv
    if let some decExpr := f.decreases then
      -- Ghost termination measure: verify borrow/move hygiene on an isolated snapshot of params.
      let _ <- checkExpr 2048 ctx paramSlots [] [] decExpr
    let (endEnv, retOrigs) <- checkExpr 2048 ctx paramSlots [] [] f.body
    -- 1. Every `linear` parameter must be discharged on all paths.
    checkLinearDischarged tm.file fnScope endEnv
    -- 2. No borrow to any local variable or owned by-value parameter may escape on return,
    --    AND EVERY returned param lifetime MUST be declared in `f.retTy` (never skip when `expectedRetLts.isEmpty`!)!
    let expectedRetLts <- extractBorrowLifetimesChecked 128 tm.file f.span tm.subst f.retTy
    for o in retOrigs do
      match o with
      | .localOwner vname _ _ =>
        throw { file := tm.file, span := f.span, message := s!"cannot return borrow referencing local value `{vname}` from `{f.displayName}` (would dangle after return)" }
      | .paramLifetime lt =>
        if !expectedRetLts.contains lt then
          throw { file := tm.file, span := f.span, message := s!"returned borrow lifetime `'{lt}` does not match declared return lifetime in `{f.displayName}`" }
    -- 3. Structural positional check for explicit return lifetimes (`C1-S1-4`, `REG-S1A-3`).
    let bodyPos <- evalPosOrigins 128 ctx paramPosEnv f.body
    checkPosOrigins 64 ctx f.displayName (texprSpan f.body) bodyPos f.retTy

end Xylem.Core
