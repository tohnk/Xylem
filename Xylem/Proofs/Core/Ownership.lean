import Xylem.Core.Ownership

namespace Xylem.Core

/-!
Extrinsic Lean 4 soundness proofs for the static affine ownership, read-only lifetime (`&'a T`),
and linear resource checker (`Xylem/Core/Ownership.lean`):
- `reachFrom_sound`: the reachability query behind every borrow question never misses a region a
  borrow can flow into, whatever the graph.
- `lookupSlot_markMoved_same` & `lookupSlot_markMoved_other`: exact single-slot move transition.
- `checkNotBorrowed_sound`: an accepted move has no holder in the same expression and none used later.
- `checkLinearDischarged_sound`: enforces exact-once discharge of every `linear` slot at scope exit.
- `checkNoEscapingScopeBorrow_sound`: prevents returning borrows tied to a local variable leaving scope.
- `mergeBranchEnvs_sound`: strict all-or-none linear discharge and affine move monotonicity across
  exhaustive branches (no use-after-move).
- `tyContainsScope_*`, `tyContainsFnOrVar_*`: fail-closed depth & unknown-nominal-type behaviour.
-/

instance : LawfulBEq OwnershipKind where
  eq_of_beq {a b} h := by cases a <;> cases b <;> first | rfl | cases h
  rfl {a} := by cases a <;> rfl

instance : LawfulBEq Pos where
  eq_of_beq {a b} h := by
    rcases a with ⟨o1, l1, c1⟩; rcases b with ⟨o2, l2, c2⟩
    simp [BEq.beq, instBEqPos.beq] at h
    rcases h with ⟨rfl, rfl, rfl⟩; rfl
  rfl {a} := by rcases a with ⟨o, l, c⟩; simp [BEq.beq, instBEqPos.beq]

instance : LawfulBEq Span where
  eq_of_beq {a b} h := by
    rcases a with ⟨s1, e1⟩; rcases b with ⟨s2, e2⟩
    simp only [BEq.beq, instBEqSpan.beq, Bool.and_eq_true] at h
    have hs : s1 = s2 := eq_of_beq h.1
    have he : e1 = e2 := eq_of_beq h.2
    subst hs; subst he; rfl
  rfl {a} := by
    rcases a with ⟨s, e⟩
    simp only [BEq.beq, instBEqSpan.beq, Bool.and_eq_true]
    exact ⟨beq_self_eq_true s, beq_self_eq_true e⟩

instance : LawfulBEq VarStatus where
  eq_of_beq {a b} h := by
    cases a <;> cases b <;> simp [BEq.beq, instBEqVarStatus.beq] at h
    · rfl
    · rcases h with ⟨hsp, rfl⟩
      congr 1; exact eq_of_beq hsp
  rfl {a} := by
    cases a
    · rfl
    · rename_i sp l
      simp only [BEq.beq, instBEqVarStatus.beq, Bool.and_eq_true]
      exact ⟨beq_self_eq_true sp, by cases l <;> rfl⟩

instance : LawfulBEq BorrowOrigin where
  eq_of_beq {a b} h := by
    cases a <;> cases b <;> simp [BEq.beq, instBEqBorrowOrigin.beq] at h
    · rcases h with ⟨rfl, rfl, hsp⟩
      congr 1; exact eq_of_beq hsp
    · subst h; rfl
  rfl {a} := by
    cases a
    · rename_i vn sid sp
      simp only [BEq.beq, instBEqBorrowOrigin.beq, Bool.and_eq_true]
      exact ⟨rfl, rfl, beq_self_eq_true sp⟩
    · simp [BEq.beq, instBEqBorrowOrigin.beq]

/-! ### Move State Transitions -/

theorem lookupSlot_markMoved_same {name : String} {sp : Span} {intoLambda : Bool} {env : OwnEnv} {slot : VarSlot}
    (h : lookupSlot name env = some slot) :
    lookupSlot name (markMoved name sp intoLambda env) = some { slot with status := .moved sp intoLambda } := by
  induction env with
  | nil => simp [lookupSlot] at h
  | cons s rest ih =>
    unfold lookupSlot at h
    by_cases heq : s.name = name
    · subst heq
      simp only [beq_self_eq_true, ↓reduceIte, Option.some.injEq] at h
      subst h
      simp [markMoved, lookupSlot]
    · have hne : (s.name == name) = false := beq_false_of_ne heq
      simp only [hne, Bool.false_eq_true, ↓reduceIte] at h
      simp only [markMoved, hne, Bool.false_eq_true, ↓reduceIte, lookupSlot]
      exact ih h

theorem lookupSlot_markMoved_other {name other : String} {sp : Span} {intoLambda : Bool} {env : OwnEnv}
    (hne : other ≠ name) :
    lookupSlot other (markMoved name sp intoLambda env) = lookupSlot other env := by
  induction env with
  | nil => rfl
  | cons s rest ih =>
    by_cases hs : s.name = name
    · subst hs
      have hne2 : (s.name == other) = false := beq_false_of_ne (Ne.symm hne)
      simp [markMoved, lookupSlot, hne2]
    · have hne1 : (s.name == name) = false := beq_false_of_ne hs
      by_cases ho : s.name = other
      · subst ho
        simp [markMoved, lookupSlot, hne1]
      · have hne2 : (s.name == other) = false := beq_false_of_ne ho
        simp [markMoved, lookupSlot, hne1, hne2, ih]

/-! ### Borrow Conflict & Scope Escape Soundness -/

theorem checkEnvNotBorrowing_sound {file : String} {sp : Span} {slotName : String}
    {liveAfter : List String} {holders : List (VarSlot × Bool)}
    (h : checkEnvNotBorrowing file sp slotName liveAfter holders = .ok ()) :
    ∀ s holdsLoan, (s, holdsLoan) ∈ holders → s.status = .live → s.name ∈ liveAfter → holdsLoan = false := by
  induction holders with
  | nil => intro s b hs; cases hs
  | cons head rest ih =>
    rcases head with ⟨s0, b0⟩
    unfold checkEnvNotBorrowing at h
    split at h
    · cases h
    · rename_i hnot
      intro s b hs hlive hinLive
      cases hs with
      | head =>
        cases b0 with
        | false => rfl
        | true => exact absurd (by simp [hlive, hinLive]) hnot
      | tail _ hrest => exact ih h s b hrest hlive hinLive

/-- **No Move-While-Borrowed Soundness:** when `checkNotBorrowed` accepts a move, nothing already
    evaluated in the same expression holds the loan, and no variable used later does either. -/
theorem checkNotBorrowed_sound {file : String} {sp : Span} {slot : VarSlot} {liveAfter : List String}
    {heldInExpr : Bool} {holders : List (VarSlot × Bool)}
    (h : checkNotBorrowed file sp slot liveAfter heldInExpr holders = .ok ()) :
    heldInExpr = false ∧
    ∀ s holdsLoan, (s, holdsLoan) ∈ holders → s.status = .live → s.name ∈ liveAfter → holdsLoan = false := by
  unfold checkNotBorrowed at h
  cases heldInExpr with
  | true => simp at h
  | false => exact ⟨rfl, checkEnvNotBorrowing_sound (by simpa using h)⟩

/-- **Exact-Once Linear Discharge Soundness:** every `.linear` slot in `scopeId` is `.moved`. -/
theorem checkLinearDischarged_sound {file : String} {scopeId : Nat} {env : OwnEnv}
    (h : checkLinearDischarged file scopeId env = .ok ()) :
    ∀ slot ∈ env, slot.scopeId = scopeId → slot.kind = .linear →
      ∃ msp intoLambda, slot.status = .moved msp intoLambda := by
  induction env with
  | nil => intro slot hs; cases hs
  | cons s0 rest ih =>
    unfold checkLinearDischarged at h
    split at h
    · cases hst : s0.status with
      | live => simp [hst] at h
      | moved msp intoLambda =>
        simp only [hst] at h
        intro slot hmem hsid hkind
        cases hmem with
        | head => exact ⟨msp, intoLambda, hst⟩
        | tail _ hrest => exact ih h slot hrest hsid hkind
    · rename_i hnot
      intro slot hmem hsid hkind
      cases hmem with
      | head =>
        exfalso
        apply hnot
        simp [hsid, hkind]
      | tail _ hrest => exact ih h slot hrest hsid hkind

/-- **No Dangling Local Borrow Soundness:** no returned origin references `scopeId`. -/
theorem checkNoEscapingScopeBorrow_sound {file : String} {sp : Span} {scopeId : Nat}
    {origins : List BorrowOrigin}
    (h : checkNoEscapingScopeBorrow file sp scopeId origins = .ok ()) :
    ∀ o ∈ origins, ∀ vname vsp, o ≠ .localOwner vname scopeId vsp := by
  induction origins with
  | nil => intro o ho; cases ho
  | cons o0 rest ih =>
    unfold checkNoEscapingScopeBorrow at h
    cases o0 with
    | paramLifetime lt =>
      intro o hmem vname vsp heq
      cases hmem with
      | head => cases heq
      | tail _ hrest => exact ih h o hrest vname vsp heq
    | localOwner vn sid vsp0 =>
      by_cases hsid : sid = scopeId
      · subst hsid; simp at h
      · have hne : (sid == scopeId) = false := beq_false_of_ne hsid
        simp only [hne, Bool.false_eq_true, ↓reduceIte] at h
        intro o hmem vname vsp heq
        cases hmem with
        | head =>
          cases heq
          exact hsid rfl
        | tail _ hrest => exact ih h o hrest vname vsp heq

/-! ### Exhaustive Branch Merging: Linear Agreement & Affine Monotonicity -/

def slotStatusIn (baseSlot : VarSlot) (benv : OwnEnv) : VarStatus :=
  match lookupExactSlot baseSlot benv with
  | some s => s.status
  | none => baseSlot.status

theorem mergeOneSlot_linear_agreement {file : String} {sp : Span}
    {branchEnvs : List OwnEnv} {baseSlot outSlot : VarSlot}
    (h : mergeOneSlot file sp branchEnvs baseSlot = .ok outSlot)
    (hLin : baseSlot.kind = .linear) :
    (∀ benv ∈ branchEnvs, slotStatusIn baseSlot benv = .live) ∨
    (∀ benv ∈ branchEnvs, slotStatusIn baseSlot benv ≠ .live) := by
  unfold mergeOneSlot at h
  dsimp only at h
  change (if ((baseSlot.kind == .linear &&
      (branchEnvs.map (slotStatusIn baseSlot)).any (fun st => st != .live)) &&
      !(branchEnvs.map (slotStatusIn baseSlot)).all (fun st => st != .live)) = true
    then _ else _) = Except.ok outSlot at h
  by_cases hany : (branchEnvs.map (slotStatusIn baseSlot)).any (fun st => st != .live) = true
  · by_cases hall : (branchEnvs.map (slotStatusIn baseSlot)).all (fun st => st != .live) = true
    · right
      intro benv hmem hlive
      have hmemSt : slotStatusIn baseSlot benv ∈ branchEnvs.map (slotStatusIn baseSlot) :=
        List.mem_map.mpr ⟨benv, hmem, rfl⟩
      have hne := List.all_eq_true.mp hall (slotStatusIn baseSlot benv) hmemSt
      simp [hlive] at hne
    · simp [hLin, hany, hall] at h
  · left
    intro benv hmem
    have hmemSt : slotStatusIn baseSlot benv ∈ branchEnvs.map (slotStatusIn baseSlot) :=
      List.mem_map.mpr ⟨benv, hmem, rfl⟩
    cases hs : slotStatusIn baseSlot benv with
    | live => rfl
    | moved _ _ =>
      exfalso
      apply hany
      exact List.any_eq_true.mpr ⟨slotStatusIn baseSlot benv, hmemSt, by simp [hs]⟩

theorem mergeOneSlot_moved_monotone {file : String} {sp : Span}
    {branchEnvs : List OwnEnv} {baseSlot outSlot : VarSlot}
    (h : mergeOneSlot file sp branchEnvs baseSlot = .ok outSlot)
    {benv : OwnEnv} (hmem : benv ∈ branchEnvs)
    (hMoved : slotStatusIn baseSlot benv ≠ .live) :
    outSlot.status ≠ .live := by
  unfold mergeOneSlot at h
  dsimp only at h
  have hmemSt : slotStatusIn baseSlot benv ∈ branchEnvs.map (slotStatusIn baseSlot) :=
    List.mem_map.mpr ⟨benv, hmem, rfl⟩
  have hneqB : (slotStatusIn baseSlot benv != .live) = true := by
    cases hs : slotStatusIn baseSlot benv with
    | live => exact absurd hs hMoved
    | moved _ _ => rfl
  have hany : (branchEnvs.map (slotStatusIn baseSlot)).any (fun st => st != .live) = true :=
    List.any_eq_true.mpr ⟨slotStatusIn baseSlot benv, hmemSt, hneqB⟩
  split at h
  · cases h
  · simp only [Except.ok.injEq] at h
    subst h
    have hany' : (List.map (fun benv => match lookupExactSlot baseSlot benv with | some s => s.status | none => baseSlot.status) branchEnvs).any (fun st => st != .live) = true := hany
    dsimp only
    split
    · cases hfind : (List.map (fun benv => match lookupExactSlot baseSlot benv with | some s => s.status | none => baseSlot.status) branchEnvs).find? (fun st => st != .live) with
      | none => simp
      | some stFound =>
        have hpred := List.find?_some hfind
        intro hlive
        simp only [hlive] at hpred
        cases hpred
    · rename_i hneg
      exact absurd hany' hneg

theorem mergeBranchSlots_len {file : String} {sp : Span}
    {branchEnvs : List OwnEnv} {baseEnv merged : OwnEnv}
    (h : mergeBranchSlots file sp branchEnvs baseEnv = .ok merged) :
    merged.length = baseEnv.length := by
  induction baseEnv generalizing merged with
  | nil =>
    simp [mergeBranchSlots] at h
    subst h
    rfl
  | cons s0 rest ih =>
    unfold mergeBranchSlots at h
    cases h0 : mergeOneSlot file sp branchEnvs s0 with
    | error e => simp [h0] at h
    | ok s0' =>
      simp only [h0] at h
      cases h1 : mergeBranchSlots file sp branchEnvs rest with
      | error e => simp [h1] at h
      | ok rest' =>
        simp only [h1, Except.ok.injEq] at h
        subst h
        simp [ih h1]

theorem mergeBranchSlots_sound {file : String} {sp : Span}
    {branchEnvs : List OwnEnv} {baseEnv merged : OwnEnv}
    (h : mergeBranchSlots file sp branchEnvs baseEnv = .ok merged) :
    ∀ (i : Nat) (hi : i < baseEnv.length),
      mergeOneSlot file sp branchEnvs (baseEnv[i]) =
        .ok (merged[i]'(by have := mergeBranchSlots_len h; omega)) := by
  induction baseEnv generalizing merged with
  | nil =>
    intro i hi; simp at hi
  | cons s0 rest ih =>
    unfold mergeBranchSlots at h
    cases h0 : mergeOneSlot file sp branchEnvs s0 with
    | error e => simp [h0] at h
    | ok s0' =>
      simp only [h0] at h
      cases h1 : mergeBranchSlots file sp branchEnvs rest with
      | error e => simp [h1] at h
      | ok rest' =>
        simp only [h1, Except.ok.injEq] at h
        subst h
        intro i hi
        cases i with
        | zero => exact h0
        | succ i' => exact ih h1 i' (Nat.lt_of_succ_lt_succ hi)

/-- **Top-Level Branch-Merge Linear Agreement & Affine Monotonicity:**
    Across any non-empty exhaustive branch set, `mergeBranchEnvs` preserves slot count, enforces
    all-or-none discharge for every `.linear` binding, and marks any binding moved in any branch
    as moved in the merged environment. -/
theorem mergeBranchEnvs_sound {file : String} {sp : Span}
    {baseEnv merged : OwnEnv} {b0 : OwnEnv} {brest : List OwnEnv}
    (h : mergeBranchEnvs file sp baseEnv (b0 :: brest) = .ok merged) :
    merged.length = baseEnv.length ∧
    (∀ slot ∈ baseEnv, slot.kind = .linear →
      (∀ benv ∈ (b0 :: brest), slotStatusIn slot benv = .live) ∨
      (∀ benv ∈ (b0 :: brest), slotStatusIn slot benv ≠ .live)) ∧
    (∀ (i : Nat) (hi : i < baseEnv.length) (benv : OwnEnv),
      benv ∈ (b0 :: brest) → slotStatusIn (baseEnv[i]) benv ≠ .live →
      (merged[i]'(by
        have := mergeBranchSlots_len h
        omega)).status ≠ .live) := by
  unfold mergeBranchEnvs at h
  have hlen := mergeBranchSlots_len h
  have hall := mergeBranchSlots_sound h
  refine ⟨hlen, ?_, ?_⟩
  · intro slot hmem hlin
    rcases List.getElem_of_mem hmem with ⟨i, hi, rfl⟩
    exact mergeOneSlot_linear_agreement (hall i hi) hlin
  · intro i hi benv hmem hmoved
    exact mergeOneSlot_moved_monotone (hall i hi) hmem hmoved

theorem markMoved_preserves_length (name : String) (sp : Span) (intoLambda : Bool) (env : OwnEnv) :
    (markMoved name sp intoLambda env).length = env.length := by
  induction env with
  | nil => rfl
  | cons s rest ih =>
    unfold markMoved
    split <;> simp [ih]

theorem checkNoEscapingScopeBorrow_rejects_temp (file : String) (sp tmpSp : Span) (scopeId : Nat) :
    ∃ err, checkNoEscapingScopeBorrow file sp scopeId [.localOwner "_temp" scopeId tmpSp] = .error err := by
  unfold checkNoEscapingScopeBorrow
  simp

theorem tyContainsScope_fuel_zero_true (file : String) (sp : Span)
    (tenv : TypeEnv) (visited : List String) (s : Subst) (t : InferTy) :
    tyContainsScope 0 file sp tenv visited s t = true := rfl

theorem tyContainsFnOrVar_fuel_zero_true (file : String) (sp : Span)
    (tenv : TypeEnv) (visited : List String) (s : Subst) (t : InferTy) :
    tyContainsFnOrVar 0 file sp tenv visited s t = true := rfl

theorem tyContainsScope_unknown_con_fail_closed (fuel : Nat) (file : String) (sp : Span)
    (tenv : TypeEnv) (name : String) (hNoAdt : tenv.findAdt name = none)
    (hNoRec : tenv.findRecord name = none) :
    tyContainsScope (fuel + 1) file sp tenv [] [] (.con name [] []) = true := by
  have hSub : applySubst [] (.con name [] []) = .con name [] [] := rfl
  unfold tyContainsScope
  rw [hSub]
  simp [hNoAdt, hNoRec]

theorem tyContainsFnOrVar_unknown_con_fail_closed (fuel : Nat) (file : String) (sp : Span)
    (tenv : TypeEnv) (name : String) (hNoAdt : tenv.findAdt name = none)
    (hNoRec : tenv.findRecord name = none) :
    tyContainsFnOrVar (fuel + 1) file sp tenv [] [] (.con name [] []) = true := by
  have hSub : applySubst [] (.con name [] []) = .con name [] [] := rfl
  unfold tyContainsFnOrVar
  rw [hSub]
  simp [hNoAdt, hNoRec]

theorem tyContainsScope_scope_true (fuel : Nat) (file : String) (sp : Span)
    (tenv : TypeEnv) (visited : List String) (s : Subst) :
    tyContainsScope (fuel + 1) file sp tenv visited s .scope = true := by
  have hSub : applySubst s .scope = .scope := by unfold applySubst applySubstLoop; rfl
  unfold tyContainsScope; rw [hSub]

/-! ### Reachability: no borrow flow is ever missed -/

/-- `r` can receive whatever is in `starts` by following flow edges. -/
inductive FlowsTo (st : RegionState) (starts : List RegionId) : RegionId -> Prop where
  | start {r : RegionId} : r ∈ starts -> FlowsTo st starts r
  | step {u v : RegionId} : FlowsTo st starts u -> v ∈ st.succs.getD u [] -> FlowsTo st starts v

private def Marked (vis : Array Bool) (r : RegionId) : Prop := vis.getD r true = true

private theorem marked_set (vis : Array Bool) (i r : RegionId) (h : Marked vis r) : Marked (vis.set! i true) r := by
  unfold Marked at *
  by_cases hr : r < vis.size
  · by_cases hir : i = r
    · subst hir; simp [Array.getD, hr]
    · simp [Array.getD, hr, hir] at *; exact h
  · simp [Array.getD, hr]

private theorem marked_set_self (vis : Array Bool) (i : RegionId) : Marked (vis.set! i true) i := by
  unfold Marked
  by_cases hi : i < vis.size <;> simp [Array.getD, hi]

private theorem marked_of_set (vis : Array Bool) (i r : RegionId) (h : Marked (vis.set! i true) r) :
    r = i ∨ Marked vis r := by
  by_cases hir : i = r
  · exact .inl hir.symm
  · right
    unfold Marked at *
    by_cases hr : r < vis.size
    · simp [Array.getD, hr, hir] at *; exact h
    · simp [Array.getD, hr]

/-- What one round of queueing guarantees: earlier marks and queue entries survive, every new entry ends
    up marked, and anything newly marked is waiting in the queue. -/
private theorem enqueue_fold (n : Nat) (xs : List RegionId) (q : List RegionId) (vis : Array Bool)
    (hsize : vis.size = n) :
    let res := xs.foldl (enqueueRegion n) (q, vis)
    res.2.size = n ∧ (∀ r, Marked vis r -> Marked res.2 r) ∧ (∀ r ∈ xs, Marked res.2 r) ∧
    (∀ r, Marked res.2 r -> Marked vis r ∨ r ∈ res.1) ∧ (∀ r ∈ q, r ∈ res.1) := by
  induction xs generalizing q vis with
  | nil => exact ⟨hsize, fun _ h => h, (fun _ h => nomatch h), fun _ h => .inl h, fun _ h => h⟩
  | cons x rest ih =>
    simp only [List.foldl_cons]
    unfold enqueueRegion
    split
    · have := ih (x :: q) (vis.set! x true) (by simpa using hsize)
      refine ⟨this.1, fun r h => this.2.1 r (marked_set vis x r h), ?_, ?_, fun r h => this.2.2.2.2 r (.tail _ h)⟩
      · intro r hr
        cases hr with
        | head => exact this.2.1 _ (marked_set_self vis _)
        | tail _ hr => exact this.2.2.1 r hr
      · intro r h
        rcases this.2.2.2.1 r h with h | h
        · rcases marked_of_set vis x r h with rfl | h
          · exact .inr (this.2.2.2.2 _ (.head _))
          · exact .inl h
        · exact .inr h
    · rename_i hskip
      have := ih q vis hsize
      refine ⟨this.1, this.2.1, ?_, this.2.2.2.1, this.2.2.2.2⟩
      intro r hr
      cases hr with
      | head =>
        apply this.2.1
        unfold Marked
        by_cases hx : x < n
        · simpa [hx] using hskip
        · simp [Array.getD, hsize, hx]
      | tail _ hr => exact this.2.2.1 r hr

/-- If every marked region is queued or already has all its successors marked, the finished table
    keeps all marks and is closed under flow. -/
private theorem reachLoop_closed (st : RegionState) (fuel : Nat) (queue : List RegionId) (vis : Array Bool)
    (hsize : vis.size = st.nextId)
    (hinv : ∀ u, Marked vis u -> u ∈ queue ∨ ∀ v ∈ st.succs.getD u [], Marked vis v) :
    (∀ r, Marked vis r -> Marked (reachLoop st fuel queue vis) r) ∧
    (∀ u, Marked (reachLoop st fuel queue vis) u -> ∀ v ∈ st.succs.getD u [], Marked (reachLoop st fuel queue vis) v) := by
  induction fuel generalizing queue vis with
  | zero =>
    cases queue with
    | nil =>
      simp only [reachLoop]
      exact ⟨fun _ h => h, fun u hu => (hinv u hu).resolve_left (by simp)⟩
    | cons r rest =>
      simp only [reachLoop]
      have hall : ∀ r, Marked (Array.replicate st.nextId true) r := by
        intro r; unfold Marked; by_cases h : r < st.nextId <;> simp [Array.getD, h]
      exact ⟨fun r _ => hall r, fun _ _ v _ => hall v⟩
  | succ fuel' ih =>
    cases queue with
    | nil =>
      simp only [reachLoop]
      exact ⟨fun _ h => h, fun u hu => (hinv u hu).resolve_left (by simp)⟩
    | cons r rest =>
      simp only [reachLoop]
      have hq := enqueue_fold st.nextId (st.succs.getD r []) rest vis hsize
      have hnext := ih _ _ hq.1 (by
        intro u hu
        rcases hq.2.2.2.1 u hu with hold | hnew
        · rcases hinv u hold with hmem | hdone
          · cases hmem with
            | head => exact .inr (fun v hv => hq.2.2.1 v hv)
            | tail _ hmem => exact .inl (hq.2.2.2.2 u hmem)
          · exact .inr (fun v hv => hq.2.1 v (hdone v hv))
        · exact .inl hnew)
      exact ⟨fun u hu => hnext.1 u (hq.2.1 u hu), hnext.2⟩

/-- **Reachability Soundness:** every region a borrow can flow into is reported by `reachFrom`, for any
    graph and any starting regions. Running out of fuel reports everything, so it cannot hide one. -/
theorem reachFrom_sound (st : RegionState) (starts : List RegionId) {r : RegionId}
    (h : FlowsTo st starts r) : (reachFrom st starts).getD r true = true := by
  have hq := enqueue_fold st.nextId starts [] (Array.replicate st.nextId false) (by simp)
  have hloop := reachLoop_closed st (st.nextId + 1) _ _ hq.1 (by
    intro u hu
    rcases hq.2.2.2.1 u hu with hold | hnew
    · by_cases hlt : u < st.nextId
      · simp [Marked, Array.getD, hlt] at hold
      · have hnone : st.succs.getD u [] = [] := by
          have : ¬ u < st.succs.size := hlt
          simp [Array.getD, this]
        exact .inr (fun v hv => by rw [hnone] at hv; cases hv)
    · exact .inl hnew)
  induction h with
  | start hmem => exact hloop.1 _ (hq.2.2.1 _ hmem)
  | step _ hedge ih => exact hloop.2 _ ih _ hedge

end Xylem.Core
