import Xylem.Core.Ownership

namespace Xylem.Core

/-!
Extrinsic Lean 4 soundness proofs for the static affine ownership, read-only lifetime (`&'a T`),
and linear resource checker (`Xylem/Core/Ownership.lean`):
- `lookupSlot_markMoved_same` & `lookupSlot_markMoved_other`: exact single-slot move transition.
- `checkNotBorrowed_sound`: prevents moving a value while any NLL-live or same-expression borrow exists.
- `checkLinearDischarged_sound`: enforces exact-once discharge of every `linear` slot at scope exit.
- `checkNoEscapingScopeBorrow_sound`: prevents returning borrows tied to a local variable leaving scope.
- `mergeBranchEnvs_linear_agreement`: proves strict all-or-none linear discharge across exhaustive branches.
- `mergeBranchEnvs_moved_monotone`: proves affine move monotonicity across branches (no use-after-move).
- `checkExprBorrowed_localVar_requires_live`: forbids borrowing an already-moved variable.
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
    · congr 1; exact eq_of_beq h
  rfl {a} := by
    cases a
    · rfl
    · rename_i sp; simp only [BEq.beq, instBEqVarStatus.beq]; exact beq_self_eq_true sp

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

theorem lookupSlot_markMoved_same {name : String} {sp : Span} {env : OwnEnv} {slot : VarSlot}
    (h : lookupSlot name env = some slot) :
    lookupSlot name (markMoved name sp env) = some { slot with status := .moved sp } := by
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

theorem lookupSlot_markMoved_other {name other : String} {sp : Span} {env : OwnEnv}
    (hne : other ≠ name) :
    lookupSlot other (markMoved name sp env) = lookupSlot other env := by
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
    {targetOrigin : BorrowOrigin} {liveAfter : List String} {env : OwnEnv}
    (h : checkEnvNotBorrowing file sp slotName targetOrigin liveAfter env = .ok ()) :
    ∀ s ∈ env, s.status = .live → s.name ∈ liveAfter → targetOrigin ∉ s.origins := by
  induction env with
  | nil => intro s hs; cases hs
  | cons s0 rest ih =>
    unfold checkEnvNotBorrowing at h
    split at h
    · cases h
    · rename_i hnot
      intro s hs hlive hinLive horig
      cases hs with
      | head =>
        apply hnot
        simp [hlive, horig, hinLive]
      | tail _ hrest =>
        exact ih h s hrest hlive hinLive horig

/-- **No Move-While-Borrowed Soundness:** `checkNotBorrowed` ensures neither a same-expression
    borrow nor any NLL-live borrow in `env` references `slot`. -/
theorem checkNotBorrowed_sound {file : String} {sp : Span} {slot : VarSlot}
    {env : OwnEnv} {liveAfter : List String} {inExprBorrows : List BorrowOrigin}
    (h : checkNotBorrowed file sp slot env liveAfter inExprBorrows = .ok ()) :
    BorrowOrigin.localOwner slot.name slot.scopeId slot.span ∉ inExprBorrows ∧
    ∀ s ∈ env, s.status = .live → s.name ∈ liveAfter →
      BorrowOrigin.localOwner slot.name slot.scopeId slot.span ∉ s.origins := by
  unfold checkNotBorrowed at h
  dsimp only at h
  split at h
  · cases h
  · rename_i hnot
    have hnotMem : BorrowOrigin.localOwner slot.name slot.scopeId slot.span ∉ inExprBorrows := by
      intro hin
      exact hnot (List.contains_iff_mem.mpr hin)
    exact ⟨hnotMem, checkEnvNotBorrowing_sound h⟩

/-- **Exact-Once Linear Discharge Soundness:** every `.linear` slot in `scopeId` is `.moved`. -/
theorem checkLinearDischarged_sound {file : String} {scopeId : Nat} {env : OwnEnv}
    (h : checkLinearDischarged file scopeId env = .ok ()) :
    ∀ slot ∈ env, slot.scopeId = scopeId → slot.kind = .linear →
      ∃ msp, slot.status = .moved msp := by
  induction env with
  | nil => intro slot hs; cases hs
  | cons s0 rest ih =>
    unfold checkLinearDischarged at h
    split at h
    · cases hst : s0.status with
      | live => simp [hst] at h
      | moved msp =>
        simp only [hst] at h
        intro slot hmem hsid hkind
        cases hmem with
        | head => exact ⟨msp, hst⟩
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
    | moved msp =>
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
    | moved _ => rfl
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

/-- **No Borrow-After-Move:** `checkExprBorrowed` succeeds on a local variable only if it is `.live`. -/
theorem checkExprBorrowed_localVar_requires_live {fuel : Nat} {ctx : OwnCtx} {env : OwnEnv}
    {name : String} {ty : InferTy} {sp : Span} {slot : VarSlot} {origins : List BorrowOrigin}
    (h : checkExprBorrowed (fuel + 1) ctx env (.localVar name ty sp) = .ok origins)
    (hSlot : lookupSlot name env = some slot) :
    slot.status = .live := by
  simp only [checkExprBorrowed, hSlot] at h
  cases hst : slot.status with
  | live => rfl
  | moved msp => simp [hst] at h

/-- **Fail-Closed Borrow Depth:** `checkExprBorrowed` never silently returns empty origins on fuel=0. -/
theorem checkExprBorrowed_fuel_zero_err (ctx : OwnCtx) (env : OwnEnv) (e : TExpr) :
    ∃ err, checkExprBorrowed 0 ctx env e = .error err :=
  ⟨_, rfl⟩

end Xylem.Core
