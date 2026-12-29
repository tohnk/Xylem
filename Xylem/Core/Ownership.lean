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

inductive OriginTree where
  | flat (origins : List BorrowOrigin)
  | tuple (elems : List OriginTree)
  deriving Repr

structure VarSlot where
  name : String
  kind : OwnershipKind
  status : VarStatus
  scopeId : Nat
  origins : List BorrowOrigin -- non-empty when this variable is or stores a borrow
  originTree : Option OriginTree := none -- per-element borrow provenance for tuples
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

def unionOrigins (a b : List BorrowOrigin) : List BorrowOrigin :=
  b.foldl (fun acc x => if acc.contains x then acc else acc ++ [x]) a

def OriginTree.flatten : OriginTree -> List BorrowOrigin
  | .flat os => os
  | .tuple es => es.foldl (fun acc t => unionOrigins acc t.flatten) []

def OriginTree.merge (fuel : Nat) (a b : OriginTree) : OriginTree :=
  match fuel with
  | 0 => .flat (unionOrigins a.flatten b.flatten)
  | fuel' + 1 =>
    match a, b with
    | .tuple es1, .tuple es2 =>
      if es1.length == es2.length then
        .tuple ((es1.zip es2).map fun (x, y) => OriginTree.merge fuel' x y)
      else
        .flat (unionOrigins a.flatten b.flatten)
    | _, _ => .flat (unionOrigins a.flatten b.flatten)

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

/-- True iff a value of type `t` can hold a borrowed reference directly or indirectly
    (borrow type, closure/function type that may capture a borrow, type variable, or
    container/ADT/record containing any of those). Strictly fail-closed on fuel exhaustion. -/
def tyCanCarryBorrowChecked (fuel : Nat) (file : String) (sp : Span)
    (tenv : TypeEnv) (visited : List String) (s : Subst) (t : InferTy) :
    Except OwnershipError Bool :=
  match fuel with
  | 0 => .error { file := file, span := sp, message := "borrow-containment check recursion depth exceeded" }
  | fuel' + 1 =>
    match applySubst s t with
    | .int | .int32 | .uint32 | .uint64 | .byte | .float | .float32 | .vec2 | .vec3 | .vec4
    | .bool | .char | .string | .unit | .console | .file | .scope
    | .arenaId _ | .slotId _ | .compactSlotId _ | .gcId _ => .ok false
    | .borrow _ _ | .slice _ _ | .strSlice _ | .fn _ _ _ | .tVar _ => .ok true
    | .array e | .box e | .arena e | .slotMap e | .compactSlotMap e | .gcArena e
    | .sender e | .receiver e | .reply e | .awaiter e => tyCanCarryBorrowChecked fuel' file sp tenv visited s e
    | .reqSender q r | .reqReceiver q r => do
      let bq <- tyCanCarryBorrowChecked fuel' file sp tenv visited s q
      if bq then .ok true else tyCanCarryBorrowChecked fuel' file sp tenv visited s r
    | .secondaryMap _ v | .compactSecondaryMap _ v => tyCanCarryBorrowChecked fuel' file sp tenv visited s v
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
            | none => .ok true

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

/-- Raw (unsubstituted) type-variable collector for scheme-instantiated call signatures. -/
private def extractPositiveTVarsRawChecked (fuel : Nat) (file : String) (sp : Span)
    (pos : Bool) (t : InferTy) : Except OwnershipError (List Nat) :=
  match fuel with
  | 0 => .error { file := file, span := sp, message := "raw type-variable extraction recursion depth exceeded" }
  | fuel' + 1 =>
    match t with
    | .tVar id => .ok (if pos then [id] else [])
    | .borrow _ inner | .slice _ inner | .array inner | .box inner | .arena inner | .arenaId inner
    | .slotMap inner | .slotId inner | .compactSlotMap inner | .compactSlotId inner | .gcArena inner | .gcId inner =>
      extractPositiveTVarsRawChecked fuel' file sp pos inner
    | .sender inner | .receiver inner | .reply inner | .awaiter inner =>
      extractPositiveTVarsRawChecked fuel' file sp true inner
    | .reqSender q r | .reqReceiver q r => do
      let lq <- extractPositiveTVarsRawChecked fuel' file sp true q
      let lr <- extractPositiveTVarsRawChecked fuel' file sp true r
      .ok (lq ++ lr)
    | .secondaryMap q r | .compactSecondaryMap q r => do
      let lq <- extractPositiveTVarsRawChecked fuel' file sp pos q
      let lr <- extractPositiveTVarsRawChecked fuel' file sp pos r
      .ok (lq ++ lr)
    | .tuple es | .con _ _ es =>
      es.foldlM (fun acc e => do .ok (acc ++ (<- extractPositiveTVarsRawChecked fuel' file sp pos e))) []
    | .fn ps r _ => do
      let pVs <- ps.foldlM (fun acc e => do .ok (acc ++ (<- extractPositiveTVarsRawChecked fuel' file sp (!pos) e))) []
      let rVs <- extractPositiveTVarsRawChecked fuel' file sp pos r
      .ok (pVs ++ rVs)
    | _ => .ok []

private def extractTVarsRawChecked (fuel : Nat) (file : String) (sp : Span)
    (t : InferTy) : Except OwnershipError (List Nat) :=
  match fuel with
  | 0 => .error { file := file, span := sp, message := "raw type-variable extraction recursion depth exceeded" }
  | fuel' + 1 =>
    match t with
    | .tVar id => .ok [id]
    | .borrow _ inner | .slice _ inner | .array inner | .box inner | .arena inner | .arenaId inner
    | .slotMap inner | .slotId inner | .compactSlotMap inner | .compactSlotId inner | .gcArena inner | .gcId inner
    | .sender inner | .receiver inner | .reply inner | .awaiter inner =>
      extractTVarsRawChecked fuel' file sp inner
    | .reqSender q r | .reqReceiver q r | .secondaryMap q r | .compactSecondaryMap q r => do
      let lq <- extractTVarsRawChecked fuel' file sp q
      let lr <- extractTVarsRawChecked fuel' file sp r
      .ok (lq ++ lr)
    | .tuple es | .con _ _ es =>
      es.foldlM (fun acc e => do .ok (acc ++ (<- extractTVarsRawChecked fuel' file sp e))) []
    | .fn ps r _ => do
      let pVs <- ps.foldlM (fun acc e => do .ok (acc ++ (<- extractTVarsRawChecked fuel' file sp e))) []
      let rVs <- extractTVarsRawChecked fuel' file sp r
      .ok (pVs ++ rVs)
    | _ => .ok []

/-- True iff raw (unsubstituted) `InferTy` contains a monomorphic `.fn` (directly or inside
    a container/record/ADT field). Does NOT treat `.tVar` as `.fn` and fails closed on fuel 0. -/
private def tyContainsRawFnChecked (fuel : Nat) (file : String) (sp : Span)
    (tenv : TypeEnv) (visited : List String) (t : InferTy) : Except OwnershipError Bool :=
  match fuel with
  | 0 => .error { file := file, span := sp, message := "closure-containment check recursion depth exceeded" }
  | fuel' + 1 =>
    match t with
    | .fn _ _ _ => .ok true
    | .int | .int32 | .uint32 | .uint64 | .byte | .float | .float32 | .vec2 | .vec3 | .vec4
    | .bool | .char | .string | .strSlice _ | .unit | .console | .file | .scope
    | .arenaId _ | .slotId _ | .compactSlotId _ | .gcId _ | .tVar _ => .ok false
    | .borrow _ inner | .slice _ inner | .array inner | .box inner | .arena inner | .slotMap inner | .compactSlotMap inner | .gcArena inner
    | .sender inner | .receiver inner | .reply inner | .awaiter inner =>
      tyContainsRawFnChecked fuel' file sp tenv visited inner
    | .reqSender q r | .reqReceiver q r | .secondaryMap q r | .compactSecondaryMap q r => do
      if <- tyContainsRawFnChecked fuel' file sp tenv visited q then .ok true
      else tyContainsRawFnChecked fuel' file sp tenv visited r
    | .tuple es =>
      es.foldlM (fun acc e =>
        if acc then .ok true else tyContainsRawFnChecked fuel' file sp tenv visited e) false
    | .con n _ args => do
      let argHas <- args.foldlM (fun acc a =>
        if acc then .ok true else tyContainsRawFnChecked fuel' file sp tenv visited a) false
      if argHas then .ok true
      else if visited.contains n then .ok false
      else
        let vis' := n :: visited
        match tenv.findAdt n with
        | some adt =>
          adt.ctors.foldlM (fun acc ci =>
            if acc then .ok true
            else ci.fieldTys.foldlM (fun acc2 fty =>
              if acc2 then .ok true else tyContainsRawFnChecked fuel' file sp tenv vis' fty) false) false
        | none =>
          match tenv.findRecord n with
          | some r =>
            r.fields.foldlM (fun acc (_, fty) =>
              if acc then .ok true else tyContainsRawFnChecked fuel' file sp tenv vis' fty) false
          | none => .ok true

/-- True iff RAW (unsubstituted) `InferTy` can carry a borrow, closure, or unresolved polymorphic
    type variable. Strictly fail-closed on fuel 0 or unknown nominal type. -/
def tyCanCarryBorrowRawChecked (fuel : Nat) (file : String) (sp : Span)
    (tenv : TypeEnv) (visited : List String) (t : InferTy) : Except OwnershipError Bool :=
  match fuel with
  | 0 => .error { file := file, span := sp, message := "raw borrow-containment check recursion depth exceeded" }
  | fuel' + 1 =>
    match t with
    | .int | .int32 | .uint32 | .uint64 | .byte | .float | .float32 | .vec2 | .vec3 | .vec4
    | .bool | .char | .string | .unit | .console | .file | .scope
    | .arenaId _ | .slotId _ | .compactSlotId _ | .gcId _ => .ok false
    | .borrow _ _ | .slice _ _ | .strSlice _ | .fn _ _ _ | .tVar _ => .ok true
    | .array e | .box e | .arena e | .slotMap e | .compactSlotMap e | .gcArena e
    | .sender e | .receiver e | .reply e | .awaiter e =>
      tyCanCarryBorrowRawChecked fuel' file sp tenv visited e
    | .reqSender q r | .reqReceiver q r => do
      if <- tyCanCarryBorrowRawChecked fuel' file sp tenv visited q then .ok true
      else tyCanCarryBorrowRawChecked fuel' file sp tenv visited r
    | .secondaryMap _ v | .compactSecondaryMap _ v => tyCanCarryBorrowRawChecked fuel' file sp tenv visited v
    | .tuple es =>
      es.foldlM (fun acc e =>
        if acc then .ok true else tyCanCarryBorrowRawChecked fuel' file sp tenv visited e) false
    | .con n lts args => do
      if !lts.isEmpty then .ok true
      else
        let argHas <- args.foldlM (fun acc a =>
          if acc then .ok true else tyCanCarryBorrowRawChecked fuel' file sp tenv visited a) false
        if argHas then .ok true
        else if visited.contains n then .ok false
        else
          let vis' := n :: visited
          match tenv.findAdt n with
          | some adt =>
            let mp := adt.typeParams.zip args
            adt.ctors.foldlM (fun acc ci =>
              if acc then .ok true
              else ci.fieldTys.foldlM (fun acc2 fty =>
                if acc2 then .ok true
                else do
                  let inst <- instFieldTyChecked file sp mp fty
                  tyCanCarryBorrowRawChecked fuel' file sp tenv vis' inst) false) false
          | none =>
            match tenv.findRecord n with
            | some r =>
              let mp := r.typeParams.zip args
              r.fields.foldlM (fun acc (_, fty) =>
                if acc then .ok true
                else do
                  let inst <- instFieldTyChecked file sp mp fty
                  tyCanCarryBorrowRawChecked fuel' file sp tenv vis' inst) false
            | none => .ok true

/-- True iff RAW (unsubstituted) `InferTy` contains a channel/sync handle (`.sender`, `.receiver`,
    `.reqSender`, `.reqReceiver`, `.reply`, `.awaiter`), directly or inside nominal types. -/
def tyContainsChannelRawChecked (fuel : Nat) (file : String) (sp : Span)
    (tenv : TypeEnv) (visited : List String) (t : InferTy) : Except OwnershipError Bool :=
  match fuel with
  | 0 => .error { file := file, span := sp, message := "channel-containment check recursion depth exceeded" }
  | fuel' + 1 =>
    match t with
    | .sender _ | .receiver _ | .reqSender _ _ | .reqReceiver _ _ | .reply _ | .awaiter _ => .ok true
    | .int | .int32 | .uint32 | .uint64 | .byte | .float | .float32 | .vec2 | .vec3 | .vec4
    | .bool | .char | .string | .strSlice _ | .unit | .console | .file | .scope
    | .arenaId _ | .slotId _ | .compactSlotId _ | .gcId _ | .tVar _ => .ok false
    | .borrow _ inner | .slice _ inner | .array inner | .box inner | .arena inner
    | .slotMap inner | .compactSlotMap inner | .gcArena inner =>
      tyContainsChannelRawChecked fuel' file sp tenv visited inner
    | .secondaryMap q r | .compactSecondaryMap q r => do
      if <- tyContainsChannelRawChecked fuel' file sp tenv visited q then .ok true
      else tyContainsChannelRawChecked fuel' file sp tenv visited r
    | .tuple es =>
      es.foldlM (fun acc e =>
        if acc then .ok true else tyContainsChannelRawChecked fuel' file sp tenv visited e) false
    | .fn ps r _ => do
      let pHas <- ps.foldlM (fun acc p =>
        if acc then .ok true else tyContainsChannelRawChecked fuel' file sp tenv visited p) false
      if pHas then .ok true else tyContainsChannelRawChecked fuel' file sp tenv visited r
    | .con n _ args => do
      let argHas <- args.foldlM (fun acc a =>
        if acc then .ok true else tyContainsChannelRawChecked fuel' file sp tenv visited a) false
      if argHas then .ok true
      else if visited.contains n then .ok false
      else
        let vis' := n :: visited
        match tenv.findAdt n with
        | some adt =>
          adt.ctors.foldlM (fun acc ci =>
            if acc then .ok true
            else ci.fieldTys.foldlM (fun acc2 fty =>
              if acc2 then .ok true else tyContainsChannelRawChecked fuel' file sp tenv vis' fty) false) false
        | none =>
          match tenv.findRecord n with
          | some r =>
            r.fields.foldlM (fun acc (_, fty) =>
              if acc then .ok true else tyContainsChannelRawChecked fuel' file sp tenv vis' fty) false
          | none => .ok true

/-- True iff RAW (unsubstituted) `InferTy` contains a callback `.fn ps r _` that can return a
    borrow-capable value (`tyCanCarryBorrowRawChecked r`) OR takes a higher-order callback/channel
    argument through which a value could be smuggled back out into the callee. -/
def tyHasDangerousCallbackRawChecked (fuel : Nat) (file : String) (sp : Span)
    (tenv : TypeEnv) (visited : List String) (t : InferTy) : Except OwnershipError Bool :=
  match fuel with
  | 0 => .error { file := file, span := sp, message := "callback-flow check recursion depth exceeded" }
  | fuel' + 1 =>
    match t with
    | .fn ps r _ => do
      if <- tyCanCarryBorrowRawChecked fuel' file sp tenv [] r then .ok true
      else
        ps.foldlM (fun acc p =>
          if acc then .ok true
          else do
            let pHasFn <- tyContainsRawFnChecked fuel' file sp tenv [] p
            if pHasFn then .ok true
            else tyContainsChannelRawChecked fuel' file sp tenv [] p) false
    | .int | .int32 | .uint32 | .uint64 | .byte | .float | .float32 | .vec2 | .vec3 | .vec4
    | .bool | .char | .string | .strSlice _ | .unit | .console | .file | .scope
    | .arenaId _ | .slotId _ | .compactSlotId _ | .gcId _ | .tVar _ => .ok false
    | .borrow _ inner | .slice _ inner | .array inner | .box inner | .arena inner
    | .slotMap inner | .compactSlotMap inner | .gcArena inner
    | .sender inner | .receiver inner | .reply inner | .awaiter inner =>
      tyHasDangerousCallbackRawChecked fuel' file sp tenv visited inner
    | .reqSender q r | .reqReceiver q r | .secondaryMap q r | .compactSecondaryMap q r => do
      if <- tyHasDangerousCallbackRawChecked fuel' file sp tenv visited q then .ok true
      else tyHasDangerousCallbackRawChecked fuel' file sp tenv visited r
    | .tuple es =>
      es.foldlM (fun acc e =>
        if acc then .ok true else tyHasDangerousCallbackRawChecked fuel' file sp tenv visited e) false
    | .con n _ args => do
      let argHas <- args.foldlM (fun acc a =>
        if acc then .ok true else tyHasDangerousCallbackRawChecked fuel' file sp tenv visited a) false
      if argHas then .ok true
      else if visited.contains n then .ok false
      else
        let vis' := n :: visited
        match tenv.findAdt n with
        | some adt =>
          let mp := adt.typeParams.zip args
          adt.ctors.foldlM (fun acc ci =>
            if acc then .ok true
            else ci.fieldTys.foldlM (fun acc2 fty =>
              if acc2 then .ok true
              else do
                let inst <- instFieldTyChecked file sp mp fty
                tyHasDangerousCallbackRawChecked fuel' file sp tenv vis' inst) false) false
        | none =>
          match tenv.findRecord n with
          | some r =>
            let mp := r.typeParams.zip args
            r.fields.foldlM (fun acc (_, fty) =>
              if acc then .ok true
              else do
                let inst <- instFieldTyChecked file sp mp fty
                tyHasDangerousCallbackRawChecked fuel' file sp tenv vis' inst) false
          | none => .ok true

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

/-- Extract the inferred `InferTy` of a `TExpr` (used to map callee parameter lifetimes to return lifetimes). -/
private def texprTy : TExpr -> InferTy
  | .intLit _ _ => .int
  | .int32Lit _ _ => .int32
  | .uint32Lit _ _ => .uint32
  | .uint64Lit _ _ => .uint64
  | .byteLit _ _ => .byte
  | .floatLit _ _ => .float
  | .float32Lit _ _ => .float32
  | .boolLit _ _ => .bool
  | .charLit _ _ => .char
  | .stringLit _ _ => .string
  | .unitLit _ => .unit
  | .localVar _ ty _ => ty
  | .topRef _ _ ty _ => ty
  | .foreignRef _ _ ty _ => ty
  | .builtinRef _ _ ty _ => ty
  | .derivedCompareRef _ _ ty _ | .derivedDebugRef _ _ ty _ => ty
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
    (scopeId : Nat) (viaBorrow : Bool) (inherited : OriginTree) (pat : TPat) :
    Except OwnershipError (List VarSlot) := do
  let rec go (fuel : Nat) (inBorrow : Bool) (curOrig : OriginTree) (p : TPat) : Except OwnershipError (List VarSlot) := do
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
        let flatOrigs := curOrig.flatten
        let origs :=
          if !canHold then []
          else if !flatOrigs.isEmpty then flatOrigs
          else paramOrigs
        let tree? :=
          if !canHold then none
          else
            match curOrig with
            | .tuple _ => some curOrig
            | .flat _ => none
        return [{ name := name, kind := k, status := .live, scopeId := scopeId, origins := origs, originTree := tree?, span := sp }]
      | .boolLit _ _ | .intLit _ _ | .fixedIntLit _ _ _ | .charLit _ _ | .unitLit _ => return []
      | .tuple es pty _ =>
        let subBorrow := inBorrow || match applySubst s pty with | .borrow _ _ => true | _ => false
        let elemOrigs : List OriginTree :=
          if !subBorrow then
            match curOrig with
            | .tuple ts => if ts.length == es.length then ts else es.map (fun _ => .flat curOrig.flatten)
            | .flat _ => es.map (fun _ => curOrig)
          else
            es.map (fun _ => .flat curOrig.flatten)
        let mut out : List VarSlot := []
        for (e, eo) in es.zip elemOrigs do out := (<- go fuel' subBorrow eo e) ++ out
        return out
      | .ctor _ _ _ args pty _ =>
        let subBorrow := inBorrow || match applySubst s pty with | .borrow _ _ => true | _ => false
        let flatSub : OriginTree := .flat curOrig.flatten
        let mut out : List VarSlot := []
        for a in args do out := (<- go fuel' subBorrow flatSub a) ++ out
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
        let flatSub : OriginTree := .flat curOrig.flatten
        let mut out : List VarSlot := []
        for (_, _, fp) in fs do out := (<- go fuel' subBorrow flatSub fp) ++ out
        return out
  go 128 viaBorrow inherited pat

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
  inTrapCatchPure : Bool := false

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
    Except OwnershipError (OwnEnv × OriginTree) := do
  match fuel with
  | 0 => throw { file := ctx.file, span := Span.point { offset := 0, line := 1, col := 1 }, message := "ownership checker recursion depth exceeded" }
  | fuel' + 1 =>
    match e with
    | .intLit _ _ | .int32Lit _ _ | .uint32Lit _ _ | .uint64Lit _ _ | .byteLit _ _
    | .floatLit _ _ | .float32Lit _ _ | .boolLit _ _ | .charLit _ _ | .stringLit _ _ | .unitLit _
    | .topRef _ _ _ _ | .foreignRef _ _ _ _ | .builtinRef _ _ _ _ | .derivedCompareRef _ _ _ _ | .derivedDebugRef _ _ _ _ =>
      return (env, .flat [])
    | .localVar name _ sp =>
      match lookupSlot name env with
      | none => return (env, .flat [])
      | some slot =>
        let slotTree := slot.originTree.getD (.flat slot.origins)
        match slot.status with
        | .moved msp =>
          throw { file := ctx.file, span := sp, message := s!"use of moved value `{name}` (previously moved at {msp.startPos.line}:{msp.startPos.col}; use `copy {name}` or borrow `&{name}`)" }
        | .live =>
          match slot.kind with
          | .copy => return (env, slotTree)
          | .affine | .linear =>
            if slot.isCapturedReadOnly then
              throw { file := ctx.file, span := sp, message := s!"cannot move captured variable `{name}` out of closure (borrow `&{name}` or use `copy {name}`)" }
            checkNotBorrowed ctx.file sp slot env liveAfter inExprBorrows
            return (markMoved name sp env, slotTree)
    | .borrow target _ sp =>
      if isPlaceExpr target then
        let origs <- checkExprBorrowed fuel' ctx env target
        return (env, .flat origs)
      else
        let (env1, targetTree) <- checkExpr fuel' ctx env liveAfter inExprBorrows target
        let targetOrigs := targetTree.flatten
        let isAlreadyBorrow :=
          match applySubst ctx.subst (texprTy target) with
          | .borrow _ _ => true
          | _ => false
        if isAlreadyBorrow then return (env1, .flat targetOrigs)
        else return (env1, .flat (unionOrigins targetOrigs [.localOwner "_temp" ctx.nextScope sp]))
    | .copyExpr target srcIsBorrow ty sp =>
      if classifyOwnership ctx.tenv ctx.linVars ctx.subst ty == .linear then
        throw { file := ctx.file, span := sp, message := s!"cannot `copy` linear type `{ty.render}`" }
      let canHold <- tyCanCarryBorrowChecked 64 ctx.file sp ctx.tenv [] ctx.subst ty
      if srcIsBorrow then
        let (env1, origTree) <- checkExpr fuel' ctx env liveAfter inExprBorrows target
        let origs := origTree.flatten
        -- Copying out of a container borrow (`copy (Array.get &parts i)`, `copy (Box.get &b)`,
        -- `copy &v`, etc.) clones/copies the inner `T` value: the outer borrow of the container
        -- `vname` ends immediately after the copy, while all inner borrows stored INSIDE `vname`
        -- (`slot.origins`, e.g. `'a` in `Array (StrSlice 'a)` or `.localOwner "s"` in `Array (&s)`)
        -- are strictly preserved!
        let strippedOuterOwner? : Option BorrowOrigin :=
          let extractOwnedBorrowVar (e : TExpr) : Option BorrowOrigin :=
            match e with
            | .borrow (.localVar vname vty _) _ _ =>
              match applySubst ctx.subst vty with
              | .borrow _ _ => none
              | _ =>
                match lookupSlot vname env with
                | some slot =>
                  let selfOrig := BorrowOrigin.localOwner vname slot.scopeId slot.span
                  if slot.origins.contains selfOrig then none else some selfOrig
                | none => none
            | _ => none
          match target with
          | .borrow _ _ _ => extractOwnedBorrowVar target
          | .call (.builtinRef op _ _ _) (cArg :: _) _ _ =>
            match op with
            | .arrayGet | .arenaGet | .gcArenaGet | .boxGet => extractOwnedBorrowVar cArg
            | _ => none
          | _ => none
        let keptOrigs :=
          match strippedOuterOwner? with
          | some outerO => origs.filter (fun o => o != outerO)
          | none => origs
        return (env1, .flat (if canHold then keptOrigs else []))
      else if isPlaceExpr target then
        -- Copying an owned local place borrows it only during the copy (never moving it);
        -- the newly copied value inherits only the inner borrows stored inside the place, NOT
        -- a borrow of the place variable itself!
        let origs <- checkExprBorrowed fuel' ctx env target
        let keptTree : OriginTree :=
          match target with
          | .localVar vname vty _ =>
            match applySubst ctx.subst vty with
            | .borrow _ _ => .flat origs
            | _ =>
              match lookupSlot vname env with
              | some slot => slot.originTree.getD (.flat slot.origins)
              | none => .flat origs
          | _ => .flat origs
        return (env, if canHold then keptTree else .flat [])
      else
        let (env1, origTree) <- checkExpr fuel' ctx env liveAfter inExprBorrows target
        return (env1, if canHold then origTree else .flat [])
    | .fieldAccess target viaBorrow recName recArgs fieldName fieldIdx ty sp =>
      let canHold <- tyCanCarryBorrowChecked 64 ctx.file sp ctx.tenv [] ctx.subst ty
      if viaBorrow then
        let (env1, origTree) <- checkExpr fuel' ctx env liveAfter inExprBorrows target
        return (env1, .flat (if canHold then origTree.flatten else []))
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
            return (env, .flat (if canHold then origs else []))
          else
            let (env1, origTree) <- checkExpr fuel' ctx env liveAfter inExprBorrows target
            return (env1, .flat (if canHold then origTree.flatten else []))
        else
          let (env1, origTree) <- checkExpr fuel' ctx env liveAfter inExprBorrows target
          return (env1, .flat (if canHold then origTree.flatten else []))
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
        let (envNext, origTree) <- checkExpr fuel' ctx curEnv laterU curBorrows valExpr
        let origs := origTree.flatten
        curEnv := envNext
        curBorrows := unionOrigins curBorrows origs
        allOrigs := unionOrigins allOrigs origs
      let (envEnd, baseTree) <- checkExpr fuel' ctx curEnv liveAfter curBorrows base
      return (envEnd, .flat (unionOrigins baseTree.flatten allOrigs))
    | .tupleLit args _ sp =>
      let mut curEnv := env
      let mut curBorrows := inExprBorrows
      let mut elemTrees : List OriginTree := []
      let mut rem := args
      for a in args do
        rem := rem.drop 1
        let later <- rem.foldlM (fun acc x => do
          .ok (acc ++ (<- collectUsedVarsChecked 512 ctx.file sp [] x))) liveAfter
        let (envNext, origTree) <- checkExpr fuel' ctx curEnv later curBorrows a
        curEnv := envNext
        curBorrows := unionOrigins curBorrows origTree.flatten
        elemTrees := elemTrees ++ [origTree]
      return (curEnv, .tuple elemTrees)
    | .ctorVal _ _ _ args _ sp | .arrayLit args _ _ sp =>
      let mut curEnv := env
      let mut curBorrows := inExprBorrows
      let mut allOrigs : List BorrowOrigin := []
      let mut rem := args
      for a in args do
        rem := rem.drop 1
        let later <- rem.foldlM (fun acc x => do
          .ok (acc ++ (<- collectUsedVarsChecked 512 ctx.file sp [] x))) liveAfter
        let (envNext, origTree) <- checkExpr fuel' ctx curEnv later curBorrows a
        let origs := origTree.flatten
        curEnv := envNext
        curBorrows := unionOrigins curBorrows origs
        allOrigs := unionOrigins allOrigs origs
      return (curEnv, .flat allOrigs)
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
        let (envNext, origTree) <- checkExpr fuel' ctx curEnv later curBorrows a
        let origs := origTree.flatten
        curEnv := envNext
        curBorrows := unionOrigins curBorrows origs
        allOrigs := unionOrigins allOrigs origs
      return (curEnv, .flat allOrigs)
    | .unary _ arg _ _ =>
      let (env1, origTree) <- checkExpr fuel' ctx env liveAfter inExprBorrows arg
      return (env1, .flat origTree.flatten)
    | .binary .and lhs rhs _ _ sp | .binary .or lhs rhs _ _ sp =>
      -- Short-circuiting: RHS only runs conditionally, so treat RHS as conditional branch!
      let rhsUsed <- collectUsedVarsChecked 512 ctx.file sp [] rhs
      let (env1, _) <- checkExpr fuel' ctx env (rhsUsed ++ liveAfter) inExprBorrows lhs
      let (env2, _) <- checkExpr fuel' ctx env1 liveAfter inExprBorrows rhs
      let merged <- mergeBranchEnvs ctx.file sp env1 [env1, env2]
      return (merged, .flat [])
    | .binary .eq lhs rhs _ _ sp | .binary .neq lhs rhs _ _ sp =>
      -- Built-in `==` / `!=` borrows place operands read-only without moving them!
      let rhsUsed <- collectUsedVarsChecked 512 ctx.file sp [] rhs
      let (env1, o1) <-
        if isPlaceExpr lhs then
          let os <- checkExprBorrowed fuel' ctx env lhs
          pure (env, os)
        else do
          let (e1, t1) <- checkExpr fuel' ctx env (rhsUsed ++ liveAfter) inExprBorrows lhs
          pure (e1, t1.flatten)
      let borrows2 := unionOrigins inExprBorrows o1
      let (env2, _) <-
        if isPlaceExpr rhs then
          let _ <- checkExprBorrowed fuel' ctx env1 rhs
          pure (env1, .flat [])
        else
          checkExpr fuel' ctx env1 liveAfter borrows2 rhs
      return (env2, .flat [])
    | .binary _ lhs rhs _ _ sp =>
      let rhsUsed <- collectUsedVarsChecked 512 ctx.file sp [] rhs
      let (env1, t1) <- checkExpr fuel' ctx env (rhsUsed ++ liveAfter) inExprBorrows lhs
      let (env2, _) <- checkExpr fuel' ctx env1 liveAfter (unionOrigins inExprBorrows t1.flatten) rhs
      return (env2, .flat [])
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
          let (e0, t0) <- checkExpr fuel' ctx env argsUsed inExprBorrows callee
          let os := t0.flatten
          pure (e0, os, os)
      let mut curEnv := env0
      let mut curBorrows := unionOrigins inExprBorrows calBorrowOrigs
      let mut perArgOrigs : List (List BorrowOrigin) := []
      let mut allArgOrigs : List BorrowOrigin := []
      let mut rem := args
      let isTaskScopeCall :=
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
          if tyContainsFnOrVar 64 ctx.file sp ctx.tenv [] ctx.subst (texprTy envArg) then
            throw { file := ctx.file, span := sp, message := "`Trap.catchPure` environment cannot contain function values or opaque type variables (could smuggle `shell` effects)" }
      for a in args do
        rem := rem.drop 1
        let later <- rem.foldlM (fun acc x => do
          .ok (acc ++ (<- collectUsedVarsChecked 512 ctx.file sp [] x))) liveAfter
        let (envNext, origTree) <- checkExpr fuel' argCtx curEnv later curBorrows a
        let origs := origTree.flatten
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
      let isGlobalCallee :=
        match callee with
        | .topRef _ _ _ _ | .builtinRef _ _ _ _ | .foreignRef _ _ _ _ | .derivedCompareRef _ _ _ _ | .derivedDebugRef _ _ _ _ => true
        | _ => false
      let rawCalleeTy :=
        match texprTy callee with
        | .borrow _ inner => inner
        | other => other
      let retOrigs <-
        if !retCanHold then pure []
        else
          -- For global callees whose raw return type has no `.fn` AND whose parameters have no
          -- borrow-producing/channel-smuggling callbacks, parametricity + lifetime scoping guarantee
          -- that argument `i` can flow into the return value ONLY if `pty_i` shares a raw lifetime
          -- or positive raw type variable with `calleeRetTy`. This holds uniformly whether or not
          -- `retLts` is empty (e.g., `heapifyLoop arr &cmp ... : Array a` where `&cmp : &(&a -> &a -> Ordering)`),
          -- while remaining fail-closed for higher-order/channel callbacks (`apply`, `Array.map`, `Channel`).
          let globalFiltered? : Option (List BorrowOrigin) <-
            if isGlobalCallee then
              match rawCalleeTy with
              | .fn paramTys calleeRetTy _ => do
                let rawRetHasFn <- tyContainsRawFnChecked 128 ctx.file sp ctx.tenv [] calleeRetTy
                let anyParamDangerousCb <- paramTys.foldlM (fun acc pty =>
                  if acc then pure true
                  else tyHasDangerousCallbackRawChecked 128 ctx.file sp ctx.tenv [] pty) false
                let anyParamHasCh <- paramTys.foldlM (fun acc pty =>
                  if acc then pure true
                  else tyContainsChannelRawChecked 128 ctx.file sp ctx.tenv [] pty) false
                let anyParamHasFn <- paramTys.foldlM (fun acc pty =>
                  if acc then pure true
                  else tyContainsRawFnChecked 128 ctx.file sp ctx.tenv [] pty) false
                let anyCallbackCanSmuggle := anyParamDangerousCb || (anyParamHasCh && anyParamHasFn)
                if !rawRetHasFn && !anyCallbackCanSmuggle then
                  let rawSigRetLts <- extractBorrowLifetimesRawChecked 256 ctx.file sp calleeRetTy
                  let rawSigRetTVars <- extractTVarsRawChecked 256 ctx.file sp calleeRetTy
                  let matched <- (args.zip (paramTys.zip perArgOrigs)).foldlM (fun acc (aExpr, (pty, aOrigs)) => do
                    let rawPLts <- extractBorrowLifetimesRawChecked 256 ctx.file sp pty
                    let rawPosPTVars <- extractPositiveTVarsRawChecked 256 ctx.file sp true pty
                    if rawPLts.any (fun lt => rawSigRetLts.contains lt) ||
                       rawPosPTVars.any (fun tv => rawSigRetTVars.contains tv) then
                      let kept <-
                        if !retLts.isEmpty then pure aOrigs
                        else
                          let formalIsUnreturnedOuterBorrow <-
                            match pty with
                            | .borrow flt finner => do
                              let fInnerLts <- extractBorrowLifetimesRawChecked 256 ctx.file sp finner
                              pure (!fInnerLts.contains flt && !rawSigRetLts.contains flt)
                            | _ => pure false
                          if !formalIsUnreturnedOuterBorrow then pure aOrigs
                          else
                            match applySubst ctx.subst (texprTy aExpr) with
                            | .borrow alt ainner => do
                              let aInnerLts <- extractBorrowLifetimesChecked 128 ctx.file sp ctx.subst ainner
                              pure (if !alt.isEmpty && !aInnerLts.contains alt then aOrigs.filter (fun o => o != .paramLifetime alt) else aOrigs)
                            | _ => pure aOrigs
                      pure (unionOrigins acc kept)
                    else pure acc) []
                  pure (some (unionOrigins calCaptureOrigs matched))
                else if !retLts.isEmpty && anyCallbackCanSmuggle then
                  pure (some (unionOrigins calCaptureOrigs allArgOrigs))
                else pure none
              | _ => pure none
            else pure none
          match globalFiltered? with
          | some origs => pure origs
          | none =>
            if retLts.isEmpty then
              -- Returning a closure or polymorphic type: keep all `.localOwner`s & callee captures,
              -- and ONLY strip a `.paramLifetime argLt` that belongs strictly to a non-returned
              -- top-level outer borrow of the actual argument (e.g. `f : &'_elid0 (a -> b)` in
              -- `mapTree : Tree a -> &(a -> b) -> Tree b`), NEVER stripping inner lifetimes inside
              -- tuples/records/ADTs (closing `REG-S1R2-2` `dropFirst (makeClos a)` UAF) and NEVER
              -- confusing callee formal lifetime names with caller lifetime names!
              let filteredArgOrigs <-
                match applySubst ctx.subst (texprTy callee) with
                | .fn paramTys calleeRetTy hrLts | .borrow _ (.fn paramTys calleeRetTy hrLts) => do
                  let sigRetLts <- extractBorrowLifetimesChecked 128 ctx.file sp ctx.subst calleeRetTy
                  let indexedParams := (List.range paramTys.length).zip (args.zip (paramTys.zip perArgOrigs))
                  let allParamLts <- paramTys.mapM (extractBorrowLifetimesChecked 128 ctx.file sp ctx.subst)
                  indexedParams.foldlM (fun acc (pIdx, (aExpr, (pty, aOrigs))) => do
                    let (formalIsUnreturnedOuterBorrow, formalIsIsolatedOuterBorrow) <-
                      match applySubst ctx.subst pty with
                      | .borrow flt finner => do
                        let fInnerLts <- extractBorrowLifetimesChecked 128 ctx.file sp ctx.subst finner
                        let unret := !fInnerLts.contains flt && !sigRetLts.contains flt
                        let otherHasFlt :=
                          ((List.range allParamLts.length).zip allParamLts).any fun (j, lts) =>
                            j != pIdx && lts.contains flt
                        let isolated := unret && (hrLts.contains flt || (isGlobalCallee && !otherHasFlt))
                        pure (unret, isolated)
                      | _ => pure (false, false)
                    let kept <-
                      if !formalIsUnreturnedOuterBorrow then pure aOrigs
                      else
                        match applySubst ctx.subst (texprTy aExpr) with
                        | .borrow alt ainner => do
                          let aInnerLts <- extractBorrowLifetimesChecked 128 ctx.file sp ctx.subst ainner
                          if formalIsIsolatedOuterBorrow then
                            -- Strip outer `.localOwner v` ONLY when `aExpr` is `&v` on an owned
                            -- local `v`, preserving all inner `slot.origins` (captured/stored borrows).
                            let afterLocal :=
                              match aExpr with
                              | .borrow (.localVar vname vty _) _ _ =>
                                match applySubst ctx.subst vty with
                                | .borrow _ _ => aOrigs
                                | _ =>
                                  match lookupSlot vname env with
                                  | some slot => slot.origins
                                  | none => aOrigs
                              | _ => aOrigs
                            let ainnerHasFn <- tyContainsRawFnChecked 128 ctx.file sp ctx.tenv [] (applySubst ctx.subst ainner)
                            if !ainnerHasFn then
                              pure (afterLocal.filter (fun o =>
                                match o with
                                | .paramLifetime plt => aInnerLts.contains plt
                                | .localOwner _ _ _ => true))
                            else if !alt.isEmpty && !aInnerLts.contains alt then
                              pure (afterLocal.filter (fun o => o != .paramLifetime alt))
                            else pure afterLocal
                          else if !alt.isEmpty && !aInnerLts.contains alt then
                            pure (aOrigs.filter (fun o => o != .paramLifetime alt))
                          else pure aOrigs
                        | _ => pure aOrigs
                    pure (unionOrigins acc kept)) []
                | _ => pure allArgOrigs
              pure (unionOrigins calCaptureOrigs filteredArgOrigs)
            else if isGlobalCallee then
              match rawCalleeTy with
              | .fn paramTys calleeRetTy _ => do
                let rawSigRetLts <- extractBorrowLifetimesRawChecked 256 ctx.file sp calleeRetTy
                let rawSigRetTVars <- extractTVarsRawChecked 256 ctx.file sp calleeRetTy
                let rawRetHasFn <- tyContainsRawFnChecked 128 ctx.file sp ctx.tenv [] calleeRetTy
                let matched <- (paramTys.zip perArgOrigs).foldlM (fun acc (pty, aOrigs) => do
                  let rawPLts <- extractBorrowLifetimesRawChecked 256 ctx.file sp pty
                  let rawPosPTVars <- extractPositiveTVarsRawChecked 256 ctx.file sp true pty
                  let rawPHasFn <- tyContainsRawFnChecked 128 ctx.file sp ctx.tenv [] pty
                  let rawPCanCarry <- tyCanCarryBorrowRawChecked 128 ctx.file sp ctx.tenv [] pty
                  if rawPLts.any (fun lt => rawSigRetLts.contains lt) ||
                     rawPosPTVars.any (fun tv => rawSigRetTVars.contains tv) ||
                     (rawRetHasFn && (rawPHasFn || rawPCanCarry || !rawPosPTVars.isEmpty)) then
                    pure (unionOrigins acc aOrigs)
                  else pure acc) []
                pure (unionOrigins calCaptureOrigs matched)
              | _ => pure (unionOrigins calCaptureOrigs allArgOrigs)
            else
              let calleeTy :=
                match applySubst ctx.subst (texprTy callee) with
                | .borrow _ inner => inner
                | other => other
              match calleeTy with
              | .fn paramTys calleeRetTy _ => do
                let sigRetLts <- extractBorrowLifetimesChecked 128 ctx.file sp ctx.subst calleeRetTy
                let retHasFnOrVar := tyContainsFnOrVar 64 ctx.file sp ctx.tenv [] ctx.subst calleeRetTy
                let matched <- (paramTys.zip perArgOrigs).foldlM (fun acc (pty, aOrigs) => do
                  let pLts <- extractBorrowLifetimesChecked 128 ctx.file sp ctx.subst pty
                  if pLts.any (fun lt => sigRetLts.contains lt) then
                    pure (unionOrigins acc aOrigs)
                  else if retHasFnOrVar && tyContainsFnOrVar 64 ctx.file sp ctx.tenv [] ctx.subst pty then
                    pure (unionOrigins acc aOrigs)
                  else pure acc) []
                let fromArgs :=
                  if matched.isEmpty && calCaptureOrigs.isEmpty && !allArgOrigs.isEmpty then allArgOrigs
                  else matched
                pure (unionOrigins calCaptureOrigs fromArgs)
              | _ => pure (unionOrigins calCaptureOrigs allArgOrigs)
      return (curEnv, .flat retOrigs)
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
                if ctx.inTrapCatchPure then
                  throw { file := ctx.file, span := sp, message := s!"`Trap.catchPure` callback cannot capture owned affine value `{vname}` by move (bind `let {vname}Ref = &{vname}` outside the lambda, or pass it via `env`)" }
                if slot.isCapturedReadOnly then
                  throw { file := ctx.file, span := sp, message := s!"nested closure cannot move outer captured variable `{vname}` (bind `let {vname}Ref = &{vname}` outside the inner lambda or use `copy {vname}`)" }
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
      if ctx.inTrapCatchPure then
        checkNoFnFreeVarsChecked 512 ctx.file ctx.tenv ctx.subst sp paramNames body
      -- 2. Check lambda body with lambda params (which MAY be `linear`!) + captured non-linear vars.
      let lamCtx := { ctx with nextScope := lamScope, inTrapCatchPure := false }
      let mut lamParamSlots : List VarSlot := []
      for (pp, _) in params do
        let ps <- bindTPatSlots ctx.file ctx.tenv ctx.linVars ctx.subst lamScope false (.flat []) pp
        lamParamSlots := ps ++ lamParamSlots
      let (lamEndEnv, lamTree) <- checkExpr fuel' lamCtx (lamParamSlots ++ capturedEnv) [] [] body
      let lamOrigs := lamTree.flatten
      checkLinearDischarged ctx.file lamScope lamEndEnv
      checkNoEscapingScopeBorrow ctx.file sp lamScope lamOrigs
      return (curEnv, .flat (unionOrigins capOrigins lamOrigs))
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
        let (envAfterRhs, rhsTree) <- checkExpr fuel' innerCtx curEnv later inExprBorrows b.rhs
        let newSlots <- bindTPatSlots ctx.file ctx.tenv ctx.linVars ctx.subst letScope false rhsTree b.pat
        curEnv := newSlots ++ envAfterRhs
      let (envEnd, bodyTree) <- checkExpr fuel' innerCtx curEnv liveAfter inExprBorrows body
      checkLinearDischarged ctx.file letScope envEnd
      checkNoEscapingScopeBorrow ctx.file sp letScope bodyTree.flatten
      let outerEnv := envEnd.filter (fun s => s.scopeId != letScope)
      return (outerEnv, bodyTree)
    | .caseGuards guards _ sp =>
      let mut curEnv := env
      let mut branchEnvs : List OwnEnv := []
      let mut accTree? : Option OriginTree := none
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
        let (envArm, armTree) <- checkExpr fuel' ctx curEnv liveAfter inExprBorrows g.body
        branchEnvs := branchEnvs ++ [envArm]
        accTree? := match accTree? with | none => some armTree | some prev => some (OriginTree.merge 64 prev armTree)
      let merged <- mergeBranchEnvs ctx.file sp env branchEnvs
      return (merged, accTree?.getD (.flat []))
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
      let (envAfterScrut, scrutTree) <-
        checkExpr fuel' ctx env (armsUsed ++ liveAfter) inExprBorrows scrut
      let mut branchEnvs : List OwnEnv := []
      let mut accTree? : Option OriginTree := none
      let armScope := ctx.nextScope + 1
      let armCtx := { ctx with nextScope := armScope }
      for arm in arms do
        let patSlots <- bindTPatSlots ctx.file ctx.tenv ctx.linVars ctx.subst armScope viaBorrow scrutTree arm.pat
        let armStartEnv := patSlots ++ envAfterScrut
        let (armEndEnv, armTree) <-
          match arm.body with
          | some b => checkExpr fuel' armCtx armStartEnv liveAfter inExprBorrows b
          | none =>
            checkExpr fuel' armCtx armStartEnv liveAfter inExprBorrows (.caseGuards arm.guards .unit sp)
        checkLinearDischarged ctx.file armScope armEndEnv
        checkNoEscapingScopeBorrow ctx.file sp armScope armTree.flatten
        branchEnvs := branchEnvs ++ [armEndEnv.filter (fun s => s.scopeId != armScope)]
        accTree? := match accTree? with | none => some armTree | some prev => some (OriginTree.merge 64 prev armTree)
      let merged <- mergeBranchEnvs ctx.file sp envAfterScrut branchEnvs
      return (merged, accTree?.getD (.flat []))

/-!
### Directed Region-Flow Lifetime & Closure-Capture Solver (`RTy`)

Replaces ad-hoc positional origin trees with a total, fail-closed, structural region-flow graph:
- Every `InferTy` constructor (including tuples, records, single- and multi-constructor ADTs,
  recursive ADTs, `Array`, `Arena`, `SlotMap`, `GcArena`, `Sender`/`Receiver`/`Reply`/`Awaiter`/
  `ReqSender`/`ReqReceiver`, and arbitrarily nested/curried `.fn` types) retains its exact
  structural shape (`RTy`) with zero `.leaf` flattening.
- Every `.fn` carries an explicit capture region `cap : RegionId` and contravariant parameters;
  every nominal `.con` carries one `RegionId` per formal lifetime parameter plus exact per-subset
  monomorphic closure capture regions `extraCaps : List (List Nat × RegionId)` (so records/ADTs
  holding closures distinguish `Int -> Int` from `Int -> &'a String` without smearing).
- Shared concurrent channel endpoints (`Sender`, `Receiver`, `Reply`, `Awaiter`, `ReqSender`,
  `ReqReceiver`) are invariant (bidirectional region flow + source/sink seeding).
- Scheme-instantiated global calls (`.topRef`/`.builtinRef`/`.foreignRef`/`.derivedCompareRef`)
  instantiate their raw (pre-`subst`) signatures with fresh local `ltMap` and `tvMap` (never
  conflating caller and callee lifetime names), routing monomorphic input captures to output
  captures iff `L_pos(F_in) ⊆ L_all(F_out)`.
- Finally, an `O(|sources| * (V + E))` total BFS verifies that no seeded source lifetime reaches
  any sink whose `allowedLts` omits it.
-/

private abbrev RegionId := Nat

private inductive RTy where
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
       (hrSpec : Option (List String × List InferTy × InferTy × List (String × String)) := none)
       (capNeg : List RegionId := [])
       (negSkolems : List String := [])
  deriving Repr

private structure RegionSink where
  region : RegionId
  allowedLts : List String
  isFnCap : Bool
  allowOuterNonHrtb : Bool := false
  forbiddenLts : List String := []
  onlyForbid : Bool := false
  span : Span
  deriving Repr

private structure RegionState where
  nextId : Nat := 0
  edges : List (RegionId × RegionId) := []
  sources : List (RegionId × String) := []
  sinks : List RegionSink := []

private abbrev RegionM := StateT RegionState (Except OwnershipError)

private def liftRegion {α : Type} (x : Except OwnershipError α) : RegionM α :=
  fun st => match x with | .ok v => .ok (v, st) | .error e => .error e

private def freshRegion : RegionM RegionId := do
  let st <- get
  set { st with nextId := st.nextId + 1 }
  pure st.nextId

private def addEdge (src dst : RegionId) : RegionM Unit := do
  if src == dst then pure ()
  else modify fun st => { st with edges := (src, dst) :: st.edges }

private def addSource (r : RegionId) (lt : String) : RegionM Unit :=
  modify fun st => { st with sources := (r, lt) :: st.sources }

private def addSink (sink : RegionSink) : RegionM Unit :=
  modify fun st => { st with sinks := sink :: st.sinks }

private def addUniqueLts (acc xs : List String) : List String :=
  xs.foldl (fun a x => if a.contains x then a else a ++ [x]) acc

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
        | none => .ok []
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
          | none => .ok false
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
    | none => .ok false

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
    | .fn ps r _ =>
      let cap <- freshRegion
      let pRTys <- ps.mapM (freshRTy fuel' ctx sp)
      let rRTy <- freshRTy fuel' ctx sp r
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
          pure (.fn cap pRTys rRTy (some (hrLts, ps, r, skolemMap)))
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
          pure (.fn cap pRTys rRTy none [] newSks)
      else
        let pRTys <- ps.mapM (fun p => namedRTy fuel' ctx sp (!isSink) isInv retLts true p skolemMap freshMap)
        let rRTy <- namedRTy fuel' ctx sp isSink isInv enclosingFnRetLts false r skolemMap freshMap
        pure (.fn cap pRTys rRTy none [] [])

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
    | .fn cap ps r _ _ _ => do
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
    | .fn cap ps r _ capNeg _ => do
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
    | .fn cap1 ps1 r1 _ capNeg1 _, .fn cap2 ps2 r2 _ _ negSks2 =>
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
      let pRTys <- ps.mapM (instFieldRTy fuel' ctx sp formalLts ltMap tvMap extraCaps)
      let rRTy <- instFieldRTy fuel' ctx sp formalLts ltMap tvMap extraCaps r
      let hrSpec? := if hrLts.isEmpty then none else some (hrLts, ps, r, [])
      pure (.fn cap pRTys rRTy hrSpec?)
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
        let hrSpec? := if isOut && !hrLts.isEmpty then some (hrLts, ps, r, []) else none
        pure (.fn cap pRTys rRTy hrSpec? [] newNegSks, curEnd)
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
    pure (.fn topCap pRTys rRTy none)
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
              | _ => throw { file := ctx.file, span := sp, message := s!"internal region-flow nested record update expected record field `{fname}`" }
            let subUpds := matching.filterMap (fun (steps, v) =>
              match steps with | _ :: rest => if rest.isEmpty then none else some (rest, v) | [] => none)
            let updatedSub <- applyRecordUpdatesRTy fuel' ctx sp srcFieldRTy subRecName subTy subUpds
            addSubFlow 256 ctx sp updatedSub dstFieldRTy
        pure newRTy
    | _, _ => throw { file := ctx.file, span := sp, message := "internal region-flow record update shape mismatch" }

/-- Exhaustive, total, fail-closed region-flow evaluator over `TExpr`.
    Evaluates EVERY subexpression (even scalar ones) so invariant channel side-edges are never skipped. -/
private def evalRTy (fuel : Nat) (ctx : OwnCtx) (env : List (String × RTy))
    (e : TExpr) : RegionM RTy := do
  match fuel with
  | 0 => throw { file := ctx.file, span := texprSpan e, message := "region-flow analysis exceeded maximum expression depth" }
  | fuel' + 1 =>
    let sp := texprSpan e
    match e with
    | .intLit _ _ | .int32Lit _ _ | .uint32Lit _ _ | .uint64Lit _ _ | .byteLit _ _
    | .floatLit _ _ | .float32Lit _ _ | .boolLit _ _ | .charLit _ _ | .stringLit _ _ | .unitLit _ =>
      pure .scalar
    | .localVar name ty _ =>
      match env.find? (fun (k, _) => k == name) with
      | some (_, rty) => pure rty
      | none => freshRTy 256 ctx sp ty
    | .topRef _ _ ty _ | .foreignRef _ _ ty _ | .builtinRef _ _ ty _ | .derivedCompareRef _ _ ty _ | .derivedDebugRef _ _ ty _ =>
      instCallRTy 256 ctx sp ty
    | .borrow target _ _ =>
      let tRTy <- evalRTy fuel' ctx env target
      match applySubst ctx.subst (texprTy target) with
      | .borrow _ _ => pure tRTy
      | _ => pure (.borrow (<- freshRegion) tRTy)
    | .copyExpr target srcIsBorrow _ _ =>
      let tRTy <- evalRTy fuel' ctx env target
      if srcIsBorrow then
        match tRTy with
        | .borrow _ inner => pure inner
        | _ => throw { file := ctx.file, span := sp, message := "internal region-flow `copy` expected borrow operand" }
      else
        pure tRTy
    | .fieldAccess target viaBorrow recName _ _ fieldIdx ty _ =>
      let tRTy <- evalRTy fuel' ctx env target
      if recName == "$Vec2" || recName == "$Vec3" || recName == "$Vec4" then
        pure .scalar
      else
        let (peeledR?, baseRTy) := peelRTyBorrows 64 tRTy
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
    | .tupleLit elems _ _ =>
      pure (.tuple (<- elems.mapM (evalRTy fuel' ctx env)))
    | .arrayLit elems elemTy _ _ =>
      let eRTy <- freshRTy 256 ctx sp elemTy
      for el in elems do
        let elRTy <- evalRTy fuel' ctx env el
        addSubFlow 256 ctx sp elRTy eRTy
      pure (.array eRTy)
    | .recordLit rname _ fields ty _ =>
      let resRTy <- freshRTy 256 ctx sp ty
      match resRTy with
      | .con rn lts args extraCaps =>
        if rn != rname then
          throw { file := ctx.file, span := sp, message := s!"internal region-flow record literal mismatch (`{rn}` vs `{rname}`)" }
        match ctx.tenv.findRecord rname with
        | none => throw { file := ctx.file, span := sp, message := s!"internal region-flow unknown record `{rname}`" }
        | some rinfo =>
          let ltMap := rinfo.lifetimeParams.zip lts
          let tvMap := rinfo.typeParams.zip args
          for (fname, fexpr) in fields do
            let feRTy <- evalRTy fuel' ctx env fexpr
            match rinfo.fields.find? (fun (n, _) => n == fname) with
            | none => throw { file := ctx.file, span := sp, message := s!"internal region-flow unknown field `{fname}` on `{rname}`" }
            | some (_, rawFty) =>
              let fRTy <- instFieldRTy 256 ctx sp rinfo.lifetimeParams ltMap tvMap extraCaps rawFty
              addSubFlow 256 ctx sp feRTy fRTy
          pure resRTy
      | _ => throw { file := ctx.file, span := sp, message := "internal region-flow record literal shape mismatch" }
    | .recordUpdate base rname _ updates ty _ =>
      let baseRTy <- evalRTy fuel' ctx env base
      let updVals <- updates.mapM fun (steps, ue) => do
        pure (steps, <- evalRTy fuel' ctx env ue)
      applyRecordUpdatesRTy 128 ctx sp baseRTy rname ty updVals
    | .ctorVal cname typeName _ args ty _ =>
      let resRTy <- freshRTy 256 ctx sp ty
      match resRTy with
      | .con an lts argRTys extraCaps =>
        if an != typeName then
          throw { file := ctx.file, span := sp, message := s!"internal region-flow constructor type mismatch (`{an}` vs `{typeName}`)" }
        match ctx.tenv.findAdt typeName with
        | none => throw { file := ctx.file, span := sp, message := s!"internal region-flow unknown ADT `{typeName}`" }
        | some adt =>
          match adt.ctors.find? (fun c => c.name == cname) with
          | none => throw { file := ctx.file, span := sp, message := s!"internal region-flow unknown constructor `{cname}`" }
          | some cinfo =>
            if args.length != cinfo.fieldTys.length then
              throw { file := ctx.file, span := sp, message := s!"internal region-flow constructor `{cname}` arity mismatch" }
            let ltMap := cinfo.lifetimeParams.zip lts
            let tvMap := cinfo.typeParams.zip argRTys
            for (aExpr, rawFty) in args.zip cinfo.fieldTys do
              let aRTy <- evalRTy fuel' ctx env aExpr
              let fRTy <- instFieldRTy 256 ctx sp cinfo.lifetimeParams ltMap tvMap extraCaps rawFty
              addSubFlow 256 ctx sp aRTy fRTy
            pure resRTy
      | _ => throw { file := ctx.file, span := sp, message := "internal region-flow constructor value shape mismatch" }
    | .unary _ arg _ _ =>
      let _ <- evalRTy fuel' ctx env arg
      pure .scalar
    | .binary _ lhs rhs _ _ _ =>
      let _ <- evalRTy fuel' ctx env lhs
      let _ <- evalRTy fuel' ctx env rhs
      pure .scalar
    | .lambda params body _ lamSp =>
      let mut pRTys : List RTy := []
      let mut bound : List (String × RTy) := []
      let mut paramNames : List String := []
      for (pp, pty) in params do
        let pRTy <- freshRTy 256 ctx lamSp pty
        pRTys := pRTys ++ [pRTy]
        let bs <- bindTPatRTy 256 ctx lamSp none pp pRTy
        bound := bs ++ bound
        let pns <- liftRegion (collectPatNamesChecked 128 ctx.file lamSp pp)
        paramNames := pns ++ paramNames
      let bodyRTy <- evalRTy fuel' ctx (bound ++ env) body
      let cap <- freshRegion
      let freeOuter <- liftRegion (collectUsedVarsChecked 1024 ctx.file lamSp paramNames body)
      let mut seenFree : List String := []
      let mut capNeg : List RegionId := []
      for vname in freeOuter do
        if !seenFree.contains vname then
          seenFree := vname :: seenFree
          if let some (_, vRTy) := env.find? (fun (k, _) => k == vname) then
            let posRs <- liftRegion (collectRegionsAtPolarity 256 ctx.file lamSp true vRTy)
            for r in posRs do
              addEdge r cap
            let negRs <- liftRegion (collectNegativeAndInvRegions 256 ctx lamSp false vRTy)
            capNeg := negRs ++ capNeg
      pure (.fn cap pRTys bodyRTy none capNeg [])
    | .letIn binds body _ letSp =>
      let mut curEnv := env
      for b in binds do
        let rRTy <- evalRTy fuel' ctx curEnv b.rhs
        let bs <- bindTPatRTy 256 ctx letSp none b.pat rRTy
        curEnv := bs ++ curEnv
      evalRTy fuel' ctx curEnv body
    | .caseGuards guards ty gSp =>
      let resRTy <- freshRTy 256 ctx gSp ty
      for g in guards do
        if let some c := g.cond then
          let _ <- evalRTy fuel' ctx env c
        let gRTy <- evalRTy fuel' ctx env g.body
        addSubFlow 256 ctx gSp gRTy resRTy
      pure resRTy
    | .caseOf scrut _ viaBorrow arms ty cSp =>
      let sRTy <- evalRTy fuel' ctx env scrut
      let resRTy <- freshRTy 256 ctx cSp ty
      let (peeledR?, _) := peelRTyBorrows 64 sRTy
      let initBorrowR? := if viaBorrow then peeledR? else none
      for arm in arms do
        let bs <- bindTPatRTy 256 ctx cSp initBorrowR? arm.pat sRTy
        let armEnv := bs ++ env
        match arm.body with
        | some b =>
          let bRTy <- evalRTy fuel' ctx armEnv b
          addSubFlow 256 ctx cSp bRTy resRTy
        | none =>
          for g in arm.guards do
            if let some c := g.cond then
              let _ <- evalRTy fuel' ctx armEnv c
            let gRTy <- evalRTy fuel' ctx armEnv g.body
            addSubFlow 256 ctx cSp gRTy resRTy
      pure resRTy
    | .call callee args _ callSp =>
      let calRTy <- evalRTy fuel' ctx env callee
      let argRTys <- args.mapM (evalRTy fuel' ctx env)
      let (_, unwrappedCal) := peelRTyBorrows 64 calRTy
      match unwrappedCal with
      | .fn _ paramRTys calRetRTy hrSpec? _ _ =>
        match hrSpec? with
        | some (hrLts, rawPs, rawRet, skm) =>
          if rawPs.length != argRTys.length then
            throw { file := ctx.file, span := callSp, message := "internal region-flow call arity mismatch" }
          -- Per-call-site fresh instantiation of higher-ranked lifetimes `hrLts`!
          let mut fm : List (String × RegionId) := []
          for h in hrLts do
            let rh <- freshRegion
            fm := (h, rh) :: fm
          let retLts <- liftRegion (extractBorrowLifetimesChecked 256 ctx.file callSp ctx.subst rawRet)
          let callParamRTys <- rawPs.mapM (fun p => namedRTy 256 ctx callSp true false retLts true p skm fm)
          let callRetRTy <- namedRTy 256 ctx callSp false false [] false rawRet skm fm
          for (aRTy, pRTy) in argRTys.zip callParamRTys do
            addSubFlow 256 ctx callSp aRTy pRTy
          pure callRetRTy
        | none =>
          if paramRTys.length != argRTys.length then
            throw { file := ctx.file, span := callSp, message := "internal region-flow call arity mismatch" }
          for (aRTy, pRTy) in argRTys.zip paramRTys do
            addSubFlow 256 ctx callSp aRTy pRTy
          pure calRetRTy
      | _ => throw { file := ctx.file, span := callSp, message := "internal region-flow call target is not a function" }

/-- Total, `O(|sources| * (V + E))` BFS verifying that no seeded source lifetime reaches any sink
    whose `allowedLts` omits it. Strictly fail-closed if queue fuel were ever exhausted. -/
private def checkRegionReachability (file fnName : String) (sp : Span) (st : RegionState) :
    Except OwnershipError Unit := do
  let n := st.nextId
  let mut adj : Array (List RegionId) := Array.replicate n []
  for (u, v) in st.edges do
    if u < n && v < n then
      adj := adj.set! u (v :: adj.getD u [])
  let rec bfs (fuel : Nat) (queue : List RegionId) (vis : Array Bool) :
      Except OwnershipError (Array Bool) :=
    match fuel, queue with
    | _, [] => .ok vis
    | 0, _ :: _ =>
      .error { file := file, span := sp, message := "region-flow reachability check exceeded graph bound" }
    | fuel' + 1, u :: rest =>
      let nbrs := adj.getD u []
      let (nextQ, nextVis) := nbrs.foldl (fun (acc : List RegionId × Array Bool) v =>
        let (q, vs) := acc
        if v < n && !vs.getD v false then (v :: q, vs.set! v true)
        else (q, vs)) (rest, vis)
      bfs fuel' nextQ nextVis
  for (srcR, srcLt) in st.sources do
    if srcR < n then
      let vis0 := (Array.replicate n false).set! srcR true
      let vis <- bfs (n + st.edges.length + 1) [srcR] vis0
      for sink in st.sinks do
        let allowedByOuter := sink.allowOuterNonHrtb && !srcLt.startsWith "_hrtb_"
        let violatesForbid := sink.forbiddenLts.contains srcLt
        let violatesAllow := !sink.onlyForbid && !sink.allowedLts.contains srcLt && !allowedByOuter
        if sink.region < n && vis.getD sink.region false && (violatesForbid || violatesAllow) then
          if sink.isFnCap then
            throw { file := file, span := sink.span
                  , message := s!"returned closure captures borrow lifetime `'{srcLt}` not declared in return function type of `{fnName}`" }
          else if srcLt.startsWith "_hrtb_" then
            throw { file := file, span := sink.span
                  , message := s!"higher-ranked lifetime escapes callback or violates `forall` lifetime contract in `{fnName}`" }
          else
            throw { file := file, span := sink.span
                  , message := s!"returned borrow lifetime `'{srcLt}` does not match declared return lifetime position in `{fnName}`" }

/-- Verify affine ownership, read-only lifetimes, and linear discharge for every function in a `TModule`. -/
def checkModuleOwnership (tm : TModule) : Except OwnershipError Unit := do
  let tenv : TypeEnv := { adts := tm.adts, records := tm.records }
  for f in tm.functions do
    let fnScope : Nat := 1
    let ctx : OwnCtx :=
      { file := tm.file, tenv := tenv, subst := tm.subst, linVars := f.linearVars, nextScope := fnScope
      , taskScopeBarrier := none }
    let mut paramSlots : List VarSlot := []
    for (pp, _) in f.params do
      let ps <- bindTPatSlots tm.file tenv f.linearVars tm.subst fnScope false (.flat []) pp
      paramSlots := ps ++ paramSlots
    if let some decExpr := f.decreases then
      -- Ghost termination measure: verify borrow/move hygiene on an isolated snapshot of params.
      let _ <- checkExpr 2048 ctx paramSlots [] [] decExpr
    let (endEnv, retTree) <- checkExpr 2048 ctx paramSlots [] [] f.body
    let retOrigs := retTree.flatten
    -- 1. Every `linear` parameter must be discharged on all paths.
    checkLinearDischarged tm.file fnScope endEnv
    -- 2. No borrow to any local variable or owned by-value parameter may escape on return,
    --    AND EVERY returned param lifetime MUST be declared in `f.retTy`.
    let expectedRetLts <- extractBorrowLifetimesChecked 128 tm.file f.span tm.subst f.retTy
    for o in retOrigs do
      match o with
      | .localOwner vname _ _ =>
        throw { file := tm.file, span := f.span, message := s!"cannot return borrow referencing local value `{vname}` from `{f.displayName}` (would dangle after return)" }
      | .paramLifetime lt =>
        if !expectedRetLts.contains lt then
          throw { file := tm.file, span := f.span, message := s!"returned borrow lifetime `'{lt}` does not match declared return lifetime in `{f.displayName}`" }
    -- 3. Directed Region-Flow positional lifetime & closure-capture verification.
    let bodySp := texprSpan f.body
    let ((), regSt) <- (do
      let mut paramRTyEnv : List (String × RTy) := []
      for (pp, pty) in f.params do
        let pRTy <- namedRTy 256 ctx f.span false false [] false pty
        let bound <- bindTPatRTy 256 ctx f.span none pp pRTy
        paramRTyEnv := bound ++ paramRTyEnv
      let retRTy <- namedRTy 256 ctx bodySp true false [] false f.retTy
      let bodyRTy <- evalRTy 2048 ctx paramRTyEnv f.body
      addSubFlow 256 ctx bodySp bodyRTy retRTy).run {}
    checkRegionReachability tm.file f.displayName bodySp regSt

end Xylem.Core
