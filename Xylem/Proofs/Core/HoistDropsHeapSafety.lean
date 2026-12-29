import Xylem.Proofs.Core.DropReuse

namespace Xylem.Core

/-!
## Formal Memory-Safety (`HeapBalanced`) Preservation for `hoistEarlyDropsProgram`

Proves that early / pre-tail-call drop hoisting (`hoistEarlyDropsProgram`) preserves the full
provenance-tracking `HeapBalanced` memory-safety judgment from `Xylem.Proofs.Core.DropReuse`:
- **Zero leaks** (`H_out` preserved identically; `[]` at function/closure exit),
- **Zero double-frees** (diverging trap branches untouched; owned handles dropped at most once),
- **Zero lexical use-after-free** (both inner and outer-bound borrow aliases tracked via top-down
  `AliasEnv` and `TaintedCoversSlots`, so no owner `d` is ever dropped while any live alias or
  borrow-carrying container referencing `d` remains live),
- **Zero dangling borrow returns** (exit provenance `P'` satisfies `ProvEqOrBot P' P`, preserving
  `P'.origins = P.origins = []` at function/closure exit).
-/

/-! ### 1. Core Predicates & Basic Helpers -/

def ProvEqOrBot (P' P : SlotProv) : Prop :=
  P' = P ∨ (P' = SlotProv.bottom ∧ P = SlotProv.opaque)

theorem provEqOrBot_refl (P : SlotProv) : ProvEqOrBot P P := Or.inl rfl

theorem provEqOrBot_trans {P1 P2 P3 : SlotProv}
    (h12 : ProvEqOrBot P1 P2) (h23 : ProvEqOrBot P2 P3) : ProvEqOrBot P1 P3 := by
  rcases h12 with rfl | ⟨rfl, rfl⟩
  · exact h23
  · rcases h23 with rfl | ⟨hEq, _⟩
    · exact Or.inr ⟨rfl, rfl⟩
    · cases hEq

theorem provEqOrBot_origins {P' P : SlotProv} (h : ProvEqOrBot P' P) : P'.origins = P.origins := by
  rcases h with rfl | ⟨rfl, rfl⟩ <;> rfl

theorem provEqOrBot_provSub {P' P : SlotProv} (h : ProvEqOrBot P' P) : provSub P' P := by
  rcases h with rfl | ⟨rfl, rfl⟩
  · exact provSub_refl _
  · exact provSub_bottom _

theorem provEqOrBot_bindSlotProv (prog : CoreProgram) (S : SlotState) (name : String) (ty : Ty)
    {P' P : SlotProv} (h : ProvEqOrBot P' P) :
    bindSlotProv prog S name ty P' = bindSlotProv prog S name ty P := by
  rcases h with rfl | ⟨rfl, rfl⟩
  · rfl
  · unfold bindSlotProv normalizeProv SlotProv.bottom SlotProv.opaque
    cases ty.isBorrow <;> cases tyCanCarryBorrowCore prog ty <;> rfl

theorem provSub_trans {P1 P2 P3 : SlotProv}
    (h12 : provSub P1 P2) (h23 : provSub P2 P3) : provSub P1 P3 :=
  ⟨fun h => h23.1 (h12.1 h), fun o p cc hm => by
    rcases h12.2 o p cc hm with ⟨cc2, hm2, hcc2⟩
    rcases h23.2 o p cc2 hm2 with ⟨cc3, hm3, hcc3⟩
    exact ⟨cc3, hm3, fun h => hcc2 (hcc3 h)⟩⟩

private theorem normalizeProv_origins_mem' (P : SlotProv) (o : String) (p : List FieldStep) :
    (∃ cc, (o, p, cc) ∈ (normalizeProv P).origins) ↔ (∃ cc, (o, p, cc) ∈ P.origins) := by
  unfold normalizeProv
  split
  · exact Iff.rfl
  · constructor
    · rintro ⟨cc, hm⟩
      rcases List.mem_map.mp hm with ⟨⟨o', p', cc'⟩, hin, heq⟩
      injection heq with ho hrest; injection hrest with hp _
      subst ho; subst hp; exact ⟨cc', hin⟩
    · rintro ⟨cc, hm⟩
      exact ⟨false, List.mem_map.mpr ⟨(o, p, cc), hm, rfl⟩⟩

private theorem list_any_congr {α : Type} {f g : α -> Bool} {xs : List α}
    (h : ∀ x ∈ xs, f x = g x) : xs.any f = xs.any g := by
  induction xs with
  | nil => rfl
  | cons a rest ih =>
    simp only [List.any_cons, h a (List.Mem.head _), ih (fun x hx => h x (List.Mem.tail _ hx))]

private theorem tyMayCarryBorrow_go_eq (prog : CoreProgram) (fuel : Nat)
    (visited : List String) (t : Ty) :
    tyMayCarryBorrow.go prog fuel visited t = tyCanCarryBorrowCore.go prog fuel visited t := by
  induction fuel generalizing visited t with
  | zero => rfl
  | succ f' ih =>
    cases t with
    | int | int32 | uint32 | uint64 | byte | float | float32 | vec2 | vec3 | vec4
    | bool | char | string | unit | console | file | scope
    | arenaId _ | slotId _ | compactSlotId _ | gcId _
    | borrow _ | slice _ | strSlice | fn _ _ => rfl
    | array e | box e | arena e | slotMap e | compactSlotMap e | gcArena e
    | sender e | receiver e | reply e | awaiter e | secondaryMap _ e =>
      exact ih visited e
    | reqSender q r | reqReceiver q r =>
      simp only [tyMayCarryBorrow.go, tyCanCarryBorrowCore.go, ih visited q, ih visited r]
    | tuple es =>
      simp only [tyMayCarryBorrow.go, tyCanCarryBorrowCore.go]
      exact list_any_congr (fun a _ => ih visited a)
    | record mn =>
      simp only [tyMayCarryBorrow.go, tyCanCarryBorrowCore.go]
      split
      · rfl
      · cases prog.records.find? (fun r => r.monoName == mn) with
        | none => rfl
        | some mrec => exact list_any_congr (fun f _ => ih (mn :: visited) f.2)
    | adt mn =>
      simp only [tyMayCarryBorrow.go, tyCanCarryBorrowCore.go]
      split
      · rfl
      · cases prog.adts.find? (fun a => a.monoName == mn) with
        | none => rfl
        | some madt =>
          dsimp only
          cases madt.repr with
          | fieldlessEnum => rfl
          | unboxedWrapper inner => exact ih (mn :: visited) inner
          | unboxedTagged =>
            exact list_any_congr (fun c _ => list_any_congr (fun ft _ => ih (mn :: visited) ft))

theorem tyMayCarryBorrow_eq_tyCanCarryBorrowCore (prog : CoreProgram) (t : Ty) :
    tyMayCarryBorrow prog t = tyCanCarryBorrowCore prog t :=
  tyMayCarryBorrow_go_eq prog 64 [] t

private theorem tyCanCarryBorrowCore_of_isBorrow' (prog : CoreProgram) (t : Ty)
    (hB : t.isBorrow = true) : tyCanCarryBorrowCore prog t = true := by
  cases t <;> simp [Ty.isBorrow] at hB
  rfl

def EnvCoversSlots (env : AliasEnv) (S : SlotState) : Prop :=
  ∀ c ∈ S.slots, c.rootOwner ∈ varOrigins env c.slotName

def TaintedCoversSlots (d : String) (tainted : List String) (S : SlotState) : Prop :=
  d ∈ tainted ∧ ∀ c ∈ S.slots, c.rootOwner = d → c.slotName ∈ tainted

theorem envCoversSlots_empty : EnvCoversSlots [] SlotState.empty :=
  fun _ h => by cases h

theorem envCoversSlots_implies_taintedCoversSlots {env : AliasEnv} {S : SlotState}
    (hEnv : EnvCoversSlots env S) (d : String) :
    TaintedCoversSlots d (initialTainted env d) S := by
  refine ⟨List.Mem.head _, fun c hc hRoot => ?_⟩
  have hIn := hEnv c hc
  rw [hRoot] at hIn
  unfold varOrigins at hIn
  rcases List.mem_cons.mp hIn with hEq | hTail
  · rw [← hEq]; exact List.Mem.head _
  · cases hFind : env.find? (fun p => p.1 == c.slotName) with
    | none => simp [hFind] at hTail
    | some p =>
      rw [hFind] at hTail
      simp only [Option.map_some, Option.getD_some] at hTail
      have hpMem : p ∈ env := List.mem_of_find?_eq_some hFind
      have hpName : p.1 = c.slotName := beq_iff_eq.mp (List.find?_eq_some_iff_append.mp hFind).1
      have hpFilt : p ∈ env.filter (fun q => q.2.contains d) :=
        List.mem_filter.mpr ⟨hpMem, List.contains_iff_mem.mpr hTail⟩
      exact List.Mem.tail _ (List.mem_map.mpr ⟨p, hpFilt, hpName⟩)

def notDrpRetName (s : String) : Prop := isDrpRetName s = false

def noDrpRetInH (H : List String) : Prop :=
  ∀ n ∈ H, notDrpRetName n

def noDrpRetInState (S : SlotState) : Prop :=
  (∀ c ∈ S.slots, notDrpRetName c.slotName ∧ notDrpRetName c.rootOwner) ∧
  (∀ cp ∈ S.consumed, notDrpRetName cp.1)

mutual
  def branchesNoDivLetRhs : List (Int × CoreExpr) -> Bool
    | [] => true
    | (_, b) :: rest => noDivergingLetRhs b && branchesNoDivLetRhs rest

  def noDivergingLetRhs : CoreExpr -> Bool
    | .letVal _ _ rhs body => !exprDiverges rhs && noDivergingLetRhs rhs && noDivergingLetRhs body
    | .caseBool _ t f _ => noDivergingLetRhs t && noDivergingLetRhs f
    | .caseInt _ brs d _ => branchesNoDivLetRhs brs && noDivergingLetRhs d
    | _ => true
end

private theorem isDrpPrefix_chars_append_r (cs : List Char)
    (h : (match cs with | '_' :: 'd' :: 'r' :: 'p' :: '_' :: _ => true | _ => false) = true) :
    (match cs ++ ['_', 'r'] with | '_' :: 'd' :: 'r' :: 'p' :: '_' :: _ => true | _ => false) = true := by
  match cs with
  | '_' :: 'd' :: 'r' :: 'p' :: '_' :: _ => rfl
  | [] | [_] | [_, _] | [_, _, _] | [_, _, _, _] => simp at h
  | c1 :: c2 :: c3 :: c4 :: c5 :: rest =>
    split at h
    · rename_i r' hEq
      simp only [List.cons.injEq] at hEq
      rcases hEq with ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩; rfl
    · cases h

private theorem isDrpPrefix_append_r (s : String) (h : isDrpPrefix s = true) :
    isDrpPrefix s!"{s}_r" = true := by
  have hCat : (s!"{s}_r").toList = s.toList ++ ['_', 'r'] := by
    change (s ++ "_r").toList = _; rw [String.toList_append]; rfl
  unfold isDrpPrefix at h ⊢
  rw [hCat]
  exact isDrpPrefix_chars_append_r s.toList h

private theorem endsWithDrpRet_append_r (s : String) :
    endsWithDrpRet s!"{s}_r" = true := by
  have hCat : (s!"{s}_r").toList = s.toList ++ ['_', 'r'] := by
    change (s ++ "_r").toList = _; rw [String.toList_append]; rfl
  unfold endsWithDrpRet
  rw [hCat, List.reverse_append]
  rfl

theorem isDrpRetName_append_r (s : String) (h : isDrpPrefix s = true) :
    isDrpRetName s!"{s}_r" = true := by
  simp [isDrpRetName, isDrpPrefix_append_r s h, endsWithDrpRet_append_r s]

theorem freshBinderForState_of_noDrpRet {H : List String} {S : SlotState} {drpName : String}
    (hPfx : isDrpPrefix drpName = true)
    (hH : noDrpRetInH H) (hS : noDrpRetInState S) :
    freshBinderForState H S s!"{drpName}_r" := by
  have hRet := isDrpRetName_append_r drpName hPfx
  refine ⟨?_, ?_, ?_⟩
  · intro hm; have h1 := hH _ hm; unfold notDrpRetName at h1; rw [hRet] at h1; cases h1
  · intro c hc
    have ⟨h1, h2⟩ := hS.1 c hc
    exact ⟨(fun heq => by rw [heq] at h1; unfold notDrpRetName at h1; rw [hRet] at h1; cases h1),
           (fun heq => by rw [heq] at h2; unfold notDrpRetName at h2; rw [hRet] at h2; cases h2)⟩
  · intro cp hcp heq
    have h1 := hS.2 cp hcp; rw [heq] at h1; unfold notDrpRetName at h1; rw [hRet] at h1; cases h1

/-! ### 2. Structural Lemmas on `HeapBalanced` -/

mutual
  private theorem branchesBindAny_mono {vs1 vs2 : List String} {brs : List (Int × CoreExpr)}
      (hSub : ∀ x ∈ vs1, x ∈ vs2) (h : branchesBindAny vs1 brs = true) :
      branchesBindAny vs2 brs = true := by
    cases brs with
    | nil => simp [branchesBindAny] at h
    | cons kv rest =>
      rcases kv with ⟨_, b⟩
      simp only [branchesBindAny, Bool.or_eq_true] at h ⊢
      rcases h with hb | hr
      · exact Or.inl (exprBindsAny_mono hSub hb)
      · exact Or.inr (branchesBindAny_mono hSub hr)

  private theorem exprBindsAny_mono {vs1 vs2 : List String} {e : CoreExpr}
      (hSub : ∀ x ∈ vs1, x ∈ vs2) (h : exprBindsAny vs1 e = true) :
      exprBindsAny vs2 e = true := by
    cases e with
    | letVal v _ rhs body =>
      simp only [exprBindsAny, Bool.or_eq_true, List.contains_iff_mem] at h ⊢
      rcases h with (hv | hr) | hb
      · exact Or.inl (Or.inl (hSub v hv))
      · exact Or.inl (Or.inr (exprBindsAny_mono hSub hr))
      · exact Or.inr (exprBindsAny_mono hSub hb)
    | caseBool _ t f _ =>
      simp only [exprBindsAny, Bool.or_eq_true] at h ⊢
      rcases h with ht | hf
      · exact Or.inl (exprBindsAny_mono hSub ht)
      · exact Or.inr (exprBindsAny_mono hSub hf)
    | caseInt _ brs d _ =>
      simp only [exprBindsAny, Bool.or_eq_true] at h ⊢
      rcases h with hb | hd
      · exact Or.inl (branchesBindAny_mono hSub hb)
      · exact Or.inr (exprBindsAny_mono hSub hd)
    | _ => simp [exprBindsAny] at h
end

private theorem exprBindsAny_sub_false {vs1 vs2 : List String} {e : CoreExpr}
    (hSub : ∀ x ∈ vs1, x ∈ vs2) (h : exprBindsAny vs2 e = false) :
    exprBindsAny vs1 e = false := by
  cases hx : exprBindsAny vs1 e with
  | false => rfl
  | true =>
    have := exprBindsAny_mono hSub hx
    rw [h] at this; cases this

private theorem branchesBindAny_get {vars : List String} {brs : List (Int × CoreExpr)}
    (h : branchesBindAny vars brs = false) :
    ∀ (i : Nat) (hi : i < brs.length), exprBindsAny vars brs[i].2 = false := by
  induction brs with
  | nil => intro i hi; cases hi
  | cons kv rest ih =>
    rcases kv with ⟨_, b⟩
    simp only [branchesBindAny, Bool.or_eq_false_iff] at h
    intro i hi
    cases i with
    | zero => exact h.1
    | succ j => exact ih h.2 j (Nat.lt_of_succ_lt_succ hi)

private theorem branchesUseAny_get {vars : List String} {brs : List (Int × CoreExpr)}
    (h : branchesUseAny vars brs = false) :
    ∀ (i : Nat) (hi : i < brs.length), exprUsesAny vars brs[i].2 = false := by
  induction brs with
  | nil => intro i hi; cases hi
  | cons kv rest ih =>
    rcases kv with ⟨_, b⟩
    simp only [branchesUseAny, Bool.or_eq_false_iff] at h
    intro i hi
    cases i with
    | zero => exact h.1
    | succ j => exact ih h.2 j (Nat.lt_of_succ_lt_succ hi)

private theorem branchesNoDivLetRhs_get {brs : List (Int × CoreExpr)}
    (h : branchesNoDivLetRhs brs = true) :
    ∀ (i : Nat) (hi : i < brs.length), noDivergingLetRhs brs[i].2 = true := by
  induction brs with
  | nil => intro i hi; cases hi
  | cons kv rest ih =>
    rcases kv with ⟨_, b⟩
    simp only [branchesNoDivLetRhs, Bool.and_eq_true] at h
    intro i hi
    cases i with
    | zero => exact h.1
    | succ j => exact ih h.2 j (Nat.lt_of_succ_lt_succ hi)

private theorem branchesDiverge_get {brs : List (Int × CoreExpr)}
    (h : branchesDiverge brs = true) :
    ∀ (i : Nat) (hi : i < brs.length), exprDiverges brs[i].2 = true := by
  induction brs with
  | nil => intro i hi; cases hi
  | cons kv rest ih =>
    rcases kv with ⟨_, b⟩
    simp only [branchesDiverge, Bool.and_eq_true] at h
    intro i hi
    cases i with
    | zero => exact h.1
    | succ j => exact ih h.2 j (Nat.lt_of_succ_lt_succ hi)

private theorem exists_nondiv_branch {brs : List (Int × CoreExpr)}
    (h : branchesDiverge brs = false) :
    ∃ (i : Nat) (hi : i < brs.length), exprDiverges brs[i].2 = false := by
  induction brs with
  | nil => simp [branchesDiverge] at h
  | cons kv rest ih =>
    rcases kv with ⟨_, b⟩
    simp only [branchesDiverge, Bool.and_eq_false_iff] at h
    rcases h with hb | hr
    · exact ⟨0, Nat.zero_lt_succ _, hb⟩
    · rcases ih hr with ⟨j, hj, hjd⟩
      exact ⟨j + 1, Nat.succ_lt_succ hj, hjd⟩

private theorem branchesAllVars_get {brs : List (Int × CoreExpr)} :
    ∀ (i : Nat) (hi : i < brs.length) x, x ∈ exprAllVars brs[i].2 → x ∈ branchesAllVars brs := by
  induction brs with
  | nil => intro i hi; cases hi
  | cons kv rest ih =>
    rcases kv with ⟨_, b⟩
    intro i hi x hx
    cases i with
    | zero => exact List.mem_append.mpr (Or.inl hx)
    | succ j => exact List.mem_append.mpr (Or.inr (ih j (Nat.lt_of_succ_lt_succ hi) x hx))

/-- Any diverging (`exprDiverges e = true`) `HeapBalanced` derivation can adopt ANY exit heap `H2`. -/
theorem heapBalanced_diverges_any_exit {prog : CoreProgram} {H H1 : List String}
    {S S1 : SlotState} {e : CoreExpr} {P : SlotProv}
    (hDiv : exprDiverges e = true)
    (hHB : HeapBalanced prog H S e H1 S1 P) :
    ∀ H2, HeapBalanced prog H S e H2 S1 P := by
  induction hHB with
  | trap C' => intro H2; exact .trap C'
  | letVal hR hF hB hBody _ ihB =>
    intro H2
    exact .letVal hR hF hB (ihB hDiv H2)
  | caseBool hRd hPv hT hF hJT hJF hNC hNB hNm hST hSF hOr ihT ihF =>
    intro H2
    simp only [exprDiverges, Bool.and_eq_true] at hDiv
    exact .caseBool hRd hPv (ihT hDiv.1 H2) (ihF hDiv.2 H2) hJT hJF hNC hNB hNm hST hSF hOr
  | caseInt brInfos hRd hPv hLen hBrs hJBs hDef hJD hSD hOr hNC hNB hNm ihBrs ihDef =>
    intro H2
    simp only [exprDiverges, Bool.and_eq_true] at hDiv
    exact .caseInt brInfos hRd hPv hLen
      (fun i h1 h2 => ihBrs i h1 h2 (branchesDiverge_get hDiv.1 i h1) H2)
      hJBs (ihDef hDiv.2 H2) hJD hSD hOr hNC hNB hNm
  | _ => simp [exprDiverges] at hDiv

private theorem exitLetSlotState_consumed (prog : CoreProgram) (name : String) (ty : Ty) (S : SlotState) :
    (exitLetSlotState prog name ty S).consumed = S.consumed := by
  unfold exitLetSlotState; split <;> rfl

private theorem bindSlotProv_consumed (prog : CoreProgram) (S : SlotState) (name : String) (ty : Ty) (P : SlotProv) :
    (bindSlotProv prog S name ty P).consumed = S.consumed := by
  unfold bindSlotProv; split
  · rfl
  · split <;> rfl

private theorem slotOrOwned_consumed_mono {H H' : List String} {S S' : SlotState} {a : Atom}
    (hStep : HeapConsumeSlotOrOwned H S a H' S') : ∀ cp ∈ S.consumed, cp ∈ S'.consumed := by
  cases a with
  | var _ _ =>
    rcases hStep with ⟨_, _, _, _, rfl⟩ | ⟨_, _, ⟨_, _, _, _, _, _, _, rfl⟩⟩
    · exact fun _ h => h
    · exact fun _ h => List.Mem.tail _ h
  | _ => rcases hStep with ⟨_, rfl⟩; exact fun _ h => h

/-- Monotonicity of consumed field history along every non-diverging `HeapBalanced` derivation. -/
theorem heapBalanced_consumed_mono {prog : CoreProgram} {H H1 : List String}
    {S S1 : SlotState} {e : CoreExpr} {P : SlotProv}
    (hNoDiv : noDivergingLetRhs e = true)
    (hNotDiv : exprDiverges e = false)
    (hHB : HeapBalanced prog H S e H1 S1 P) :
    ∀ cp ∈ S.consumed, cp ∈ S1.consumed := by
  induction hHB with
  | trap _ => simp [exprDiverges] at hNotDiv
  | takeOwned hStep | dropVal hStep => exact slotOrOwned_consumed_mono hStep
  | letVal hR hF hB hBody ihR ihB =>
    simp only [noDivergingLetRhs, Bool.and_eq_true, Bool.not_eq_true'] at hNoDiv
    intro cp hcp
    rw [exitLetSlotState_consumed]
    apply ihB hNoDiv.2 hNotDiv
    rw [bindSlotProv_consumed]
    exact ihR hNoDiv.1.2 hNoDiv.1.1 cp hcp
  | caseBool _ _ _ _ hJT hJF _ _ _ _ _ _ ihT ihF =>
    simp only [noDivergingLetRhs, Bool.and_eq_true] at hNoDiv
    simp only [exprDiverges, Bool.and_eq_false_iff] at hNotDiv
    intro cp hcp
    rcases hNotDiv with hTND | hFND
    · exact hJT.2.2 cp (ihT hNoDiv.1 hTND cp hcp)
    · exact hJF.2.2 cp (ihF hNoDiv.2 hFND cp hcp)
  | caseInt brInfos _ _ hLen _ hJBs _ hJD _ _ _ _ _ ihBrs ihDef =>
    simp only [noDivergingLetRhs, Bool.and_eq_true] at hNoDiv
    simp only [exprDiverges, Bool.and_eq_false_iff] at hNotDiv
    intro cp hcp
    rcases hNotDiv with hBrsND | hDefND
    · rcases exists_nondiv_branch hBrsND with ⟨i, hi, hND⟩
      have hi2 : i < brInfos.length := hLen ▸ hi
      exact (hJBs i hi hi2).1.2.2 cp (ihBrs i hi hi2 (branchesNoDivLetRhs_get hNoDiv.1 i hi) hND cp hcp)
    · exact hJD.2.2 cp (ihDef hNoDiv.2 hDefND cp hcp)
  | _ => exact fun _ h => h

private theorem consumeAtom_subset {prog : CoreProgram} {H H' : List String} {S : SlotState} {a : Atom}
    (h : HeapConsumeAtom prog H S a H') : ∀ x ∈ H', x ∈ H := by
  rcases h with ⟨_, _, hM⟩
  cases a with
  | var n t =>
    dsimp only at hM
    split at hM
    · rcases hM with ⟨_, _, rfl⟩; exact fun x hx => (List.mem_filter.mp hx).1
    · subst hM; exact fun _ hx => hx
  | _ => subst hM; exact fun _ hx => hx

private theorem consumeAtomsSeq_subset {prog : CoreProgram} {H H' : List String} {S : SlotState}
    {args : List Atom} (h : HeapConsumeAtomsSeq prog H S args H') : ∀ x ∈ H', x ∈ H := by
  induction h with
  | nil => exact fun _ hx => hx
  | cons h1 _ ih => exact fun x hx => consumeAtom_subset h1 x (ih x hx)

private theorem slotOrOwned_subset {H H' : List String} {S S' : SlotState} {a : Atom}
    (h : HeapConsumeSlotOrOwned H S a H' S') : ∀ x ∈ H', x ∈ H := by
  cases a with
  | var _ _ =>
    rcases h with ⟨_, _, _, rfl, _⟩ | ⟨_, _, ⟨_, _, _, _, _, _, rfl, _⟩⟩
    · exact fun x hx => (List.mem_filter.mp hx).1
    · exact fun _ hx => hx
  | _ => rcases h with ⟨rfl, _⟩; exact fun _ hx => hx

private theorem uncond_subset {H H' : List String} {a : Atom}
    (h : HeapConsumeAtomUncond H a H') : ∀ x ∈ H', x ∈ H := by
  cases a with
  | var _ _ => rcases h with ⟨_, _, rfl⟩; exact fun x hx => (List.mem_filter.mp hx).1
  | _ => subst h; exact fun _ hx => hx

private theorem recordSetInPlace_subset {prog : CoreProgram} {H H' : List String} {S : SlotState}
    {t : Atom} {mn : String} {idx : Nat} {v : Atom}
    (h : HeapRecordSetInPlace prog H S t mn idx v H') : ∀ x ∈ H', x ∈ H := by
  rcases h with ⟨_, hM⟩
  cases t with
  | var _ _ =>
    rcases hM with ⟨_, _, _, _, hV, _⟩
    exact fun x hx => (List.mem_filter.mp (consumeAtom_subset hV x hx)).1
  | _ => cases hM

/-- Any live handle in `H1` after a non-diverging expression that does not bind `d` was ALREADY in `H`. -/
theorem heapBalanced_mem_in_of_mem_out {prog : CoreProgram} {H H1 : List String}
    {S S1 : SlotState} {e : CoreExpr} {P : SlotProv} {d : String}
    (hNoDiv : noDivergingLetRhs e = true)
    (hNotDiv : exprDiverges e = false)
    (hNoBind : exprBindsAny [d] e = false)
    (hHB : HeapBalanced prog H S e H1 S1 P)
    (hMem : d ∈ H1) : d ∈ H := by
  induction hHB with
  | trap _ => simp [exprDiverges] at hNotDiv
  | atom hC | unary hC | arraySwap hC _ _ _ _ => exact consumeAtom_subset hC d hMem
  | binary hC | callDirect hC | callForeign hC | primCall hC | makeClosure hC | callClosure hC _ _
  | makeTuple hC | makeRecord hC | makeCtor hC | makeArray hC | arraySet hC _ _ =>
    exact consumeAtomsSeq_subset hC.1 d hMem
  | recordSetInPlace hC => exact recordSetInPlace_subset hC d hMem
  | takeOwned hC | dropVal hC => exact slotOrOwned_subset hC d hMem
  | freeShallow hC => exact uncond_subset hC d hMem
  | letVal hR hF hB hBody ihR ihB =>
    rename_i H0 Hmid H2 S0 Smid S2 P1 P2 v vty rhs body
    simp only [noDivergingLetRhs, Bool.and_eq_true, Bool.not_eq_true'] at hNoDiv
    simp only [exprBindsAny, Bool.or_eq_false_iff] at hNoBind
    have hVNeD : v ≠ d := fun hEq => by subst hEq; simp at hNoBind
    have hInBodyIn : d ∈ (if prog.needsDrop vty then v :: Hmid else Hmid) :=
      ihB hNoDiv.2 hNotDiv hNoBind.2 hMem
    have hInMid : d ∈ Hmid := by
      split at hInBodyIn
      · rcases List.mem_cons.mp hInBodyIn with hEq | hTail
        · exact absurd hEq.symm hVNeD
        · exact hTail
      · exact hInBodyIn
    exact ihR hNoDiv.1.2 hNoDiv.1.1 hNoBind.1.2 hInMid
  | caseBool _ _ _ _ _ _ _ _ _ _ _ _ ihT ihF =>
    simp only [noDivergingLetRhs, Bool.and_eq_true] at hNoDiv
    simp only [exprDiverges, Bool.and_eq_false_iff] at hNotDiv
    simp only [exprBindsAny, Bool.or_eq_false_iff] at hNoBind
    rcases hNotDiv with hTND | hFND
    · exact ihT hNoDiv.1 hTND hNoBind.1 hMem
    · exact ihF hNoDiv.2 hFND hNoBind.2 hMem
  | caseInt brInfos _ _ hLen _ _ _ _ _ _ _ _ _ ihBrs ihDef =>
    simp only [noDivergingLetRhs, Bool.and_eq_true] at hNoDiv
    simp only [exprDiverges, Bool.and_eq_false_iff] at hNotDiv
    simp only [exprBindsAny, Bool.or_eq_false_iff] at hNoBind
    rcases hNotDiv with hBrsND | hDefND
    · rcases exists_nondiv_branch hBrsND with ⟨i, hi, hND⟩
      have hi2 : i < brInfos.length := hLen ▸ hi
      exact ihBrs i hi hi2 (branchesNoDivLetRhs_get hNoDiv.1 i hi) hND (branchesBindAny_get hNoBind.1 i hi) hMem
    · exact ihDef hNoDiv.2 hDefND hNoBind.2 hMem
  | _ => exact hMem

private theorem resolveSlotTargets_nonEmptyOrUnk' (H : List String) (S : SlotState) (t : Atom) :
    (resolveSlotTargets H S t).origins ≠ [] ∨ (resolveSlotTargets H S t).hasUnknown = true := by
  cases t with
  | var vn _ =>
    unfold resolveSlotTargets
    by_cases hC : H.contains vn = true
    · simp only [hC, ite_true]; left; intro h; cases h
    · simp only [hC]
      by_cases hE : (S.slots.filter (fun c => c.slotName == vn)).isEmpty = true
      · simp only [hE, ite_true]; exact Or.inr rfl
      · simp only [hE]; left
        intro hNil
        have hF : S.slots.filter (fun c => c.slotName == vn) = [] := List.map_eq_nil_iff.mp hNil
        rw [hF] at hE; exact hE rfl
  | _ => exact Or.inr rfl

private theorem carriedBorrowProv_hasUnknown' (prog : CoreProgram) (H : List String) (S : SlotState)
    (resTy : Ty) (atoms : List Atom) :
    (carriedBorrowProv prog H S resTy atoms).hasUnknown = true := by
  unfold carriedBorrowProv; split <;> rfl

/-- Every non-diverging `HeapBalanced` expression has `P.origins ≠ [] ∨ P.hasUnknown = true`
    (so `P` is NEVER `SlotProv.bottom`). -/
theorem heapBalanced_nondiv_prov_nonEmptyOrUnk {prog : CoreProgram} {H H1 : List String}
    {S S1 : SlotState} {e : CoreExpr} {P : SlotProv}
    (hNoDiv : noDivergingLetRhs e = true)
    (hNotDiv : exprDiverges e = false)
    (hHB : HeapBalanced prog H S e H1 S1 P) :
    P.origins ≠ [] ∨ P.hasUnknown = true := by
  induction hHB with
  | trap _ => simp [exprDiverges] at hNotDiv
  | atom _ =>
    rename_i H0 H' S0 a _
    split
    · rw [normalizeProv_hasUnknown, ne_eq, normalizeProv_origins_nil_iff, ← ne_eq]
      cases a with
      | var v t =>
        unfold atomProv
        by_cases hND : prog.needsDrop t = true
        · simp [hND, SlotProv.opaque]
        · simp only [hND, Bool.false_eq_true, ↓reduceIte]
          by_cases hC : H0.contains v = true
          · simp only [hC, ↓reduceIte]; left; intro h; cases h
          · simp only [hC, Bool.false_eq_true, ↓reduceIte]
            by_cases hE : (S0.slots.filter (fun c => c.slotName == v)).isEmpty = true
            · simp [hE, SlotProv.opaque]
            · simp only [hE, Bool.false_eq_true, ↓reduceIte]
              left; intro hNil
              have hF := List.map_eq_nil_iff.mp hNil
              rw [hF] at hE; exact hE rfl
      | _ => right; rfl
    · exact Or.inr (carriedBorrowProv_hasUnknown' _ _ _ _ _)
  | tupleProj _ | recordProj _ | ctorProj _ =>
    split
    · rw [normalizeProv_hasUnknown, ne_eq, normalizeProv_origins_nil_iff, ← ne_eq]
      unfold projProv
      rcases resolveSlotTargets_nonEmptyOrUnk' _ _ _ with hNe | hUnk
      · left; intro hNil
        have hM := (List.append_eq_nil_iff.mp hNil).1
        exact hNe (List.map_eq_nil_iff.mp hM)
      · right; simp [hUnk]
    · exact Or.inr (carriedBorrowProv_hasUnknown' _ _ _ _ _)
  | borrowVal _ =>
    split
    · unfold borrowProv
      rcases resolveSlotTargets_nonEmptyOrUnk' _ _ _ with hNe | hUnk
      · left; intro hNil
        have hM := (List.append_eq_nil_iff.mp hNil).1
        exact hNe (List.map_eq_nil_iff.mp hM)
      · exact Or.inr hUnk
    · exact Or.inr rfl
  | binary _ | callDirect _ | callForeign _ | primCall _ | callClosure _ _ _ =>
    split
    · exact Or.inr rfl
    · exact Or.inr (carriedBorrowProv_hasUnknown' _ _ _ _ _)
  | makeClosure _ | makeTuple _ | makeRecord _ | recordSetInPlace _ | makeCtor _
  | makeArray _ | arraySet _ _ _ | arraySwap _ _ _ _ _ | takeOwned _ | cloneVal _ =>
    exact Or.inr (carriedBorrowProv_hasUnknown' _ _ _ _ _)
  | stringLit | unary _ | ctorTag _ | dropVal _ | freeShallow _ => exact Or.inr rfl
  | letVal _ _ _ _ _ ihB =>
    simp only [noDivergingLetRhs, Bool.and_eq_true] at hNoDiv
    exact ihB hNoDiv.2 hNotDiv
  | caseBool _ _ _ _ _ _ _ _ _ hST hSF _ ihT ihF =>
    simp only [noDivergingLetRhs, Bool.and_eq_true] at hNoDiv
    simp only [exprDiverges, Bool.and_eq_false_iff] at hNotDiv
    rcases hNotDiv with hTND | hFND
    · exact provSub_nonEmptyOrUnk hST (ihT hNoDiv.1 hTND)
    · exact provSub_nonEmptyOrUnk hSF (ihF hNoDiv.2 hFND)
  | caseInt brInfos _ _ hLen _ hJBs _ _ hSD _ _ _ _ ihBrs ihDef =>
    simp only [noDivergingLetRhs, Bool.and_eq_true] at hNoDiv
    simp only [exprDiverges, Bool.and_eq_false_iff] at hNotDiv
    rcases hNotDiv with hBrsND | hDefND
    · rcases exists_nondiv_branch hBrsND with ⟨i, hi, hND⟩
      have hi2 : i < brInfos.length := hLen ▸ hi
      exact provSub_nonEmptyOrUnk (hJBs i hi hi2).2 (ihBrs i hi hi2 (branchesNoDivLetRhs_get hNoDiv.1 i hi) hND)
    · exact provSub_nonEmptyOrUnk hSD (ihDef hNoDiv.2 hDefND)

/-! ### 3. Top-Down `EnvCoversSlots` & Unused-Owner Drop Commutation -/

private theorem varOrigins_self (env : AliasEnv) (x : String) : x ∈ varOrigins env x :=
  List.Mem.head _

private theorem varOrigins_update_ne (env : AliasEnv) (v x : String) (origs : List String)
    (hNe : x ≠ v) :
    varOrigins ((v, origs) :: env.filter (fun p => p.1 != v)) x = varOrigins env x := by
  unfold varOrigins
  have hHead : (v == x) = false := beq_false_of_ne hNe.symm
  simp only [List.find?_cons, hHead]
  congr 2
  induction env with
  | nil => rfl
  | cons p rest ih =>
    simp only [List.filter_cons, List.find?_cons]
    by_cases hpv : p.1 = v
    · subst hpv
      simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, hHead]
      exact ih
    · have hNeP : (p.1 != v) = true := bne_iff_ne.mpr hpv
      simp only [hNeP, ↓reduceIte, List.find?_cons]
      split
      · rfl
      · exact ih

private theorem resolveSlotTargets_in_varOrigins {env : AliasEnv} {H : List String} {S : SlotState}
    {a : Atom} (hEnv : EnvCoversSlots env S) :
    ∀ o p cc, (o, p, cc) ∈ (resolveSlotTargets H S a).origins →
      o ∈ (atomAllVars a).flatMap (varOrigins env) := by
  intro o p cc hm
  cases a with
  | var vn _ =>
    unfold resolveSlotTargets at hm
    simp only [atomAllVars, List.flatMap_cons, List.flatMap_nil, List.append_nil]
    by_cases hC : H.contains vn = true
    · simp only [hC, ↓reduceIte, List.mem_singleton, Prod.mk.injEq] at hm
      rcases hm with ⟨rfl, _, _⟩
      exact varOrigins_self env o
    · simp only [hC, Bool.false_eq_true, ↓reduceIte] at hm
      split at hm
      · cases hm
      · rcases List.mem_map.mp hm with ⟨c, hcF, hEq⟩
        rcases List.mem_filter.mp hcF with ⟨hcIn, hcName⟩
        have hName : c.slotName = vn := beq_iff_eq.mp hcName
        injection hEq with ho _
        subst ho
        rw [← hName]; exact hEnv c hcIn
  | _ => simp [resolveSlotTargets] at hm

private theorem storedSlotsOf_in_varOrigins {env : AliasEnv} {S : SlotState} {a : Atom}
    (hEnv : EnvCoversSlots env S) :
    ∀ o p cc, (o, p, cc) ∈ (storedSlotsOf S a) →
      o ∈ (atomAllVars a).flatMap (varOrigins env) := by
  intro o p cc hm
  cases a with
  | var vn _ =>
    unfold storedSlotsOf at hm
    simp only [atomAllVars, List.flatMap_cons, List.flatMap_nil, List.append_nil]
    rcases List.mem_map.mp hm with ⟨c, hcF, hEq⟩
    rcases List.mem_filter.mp hcF with ⟨hcIn, hcName⟩
    have hName : c.slotName = vn := beq_iff_eq.mp hcName
    injection hEq with ho _
    subst ho
    rw [← hName]; exact hEnv c hcIn
  | _ => simp [storedSlotsOf] at hm

private theorem borrowProv_in_varOrigins {env : AliasEnv} {H : List String} {S : SlotState} {a : Atom}
    (hEnv : EnvCoversSlots env S) :
    ∀ o p cc, (o, p, cc) ∈ (borrowProv H S a).origins →
      o ∈ (atomAllVars a).flatMap (varOrigins env) := by
  intro o p cc hm
  unfold borrowProv at hm
  rcases List.mem_append.mp hm with h1 | h2
  · rcases List.mem_map.mp h1 with ⟨⟨o', p', cc'⟩, hIn, hEq⟩
    injection hEq with ho _; rw [← ho]
    exact resolveSlotTargets_in_varOrigins hEnv o' p' cc' hIn
  · cases a with
    | var vn vt =>
      dsimp only at h2
      split at h2
      · exact storedSlotsOf_in_varOrigins hEnv o p cc h2
      · cases h2
    | _ => cases h2

private theorem projProv_in_varOrigins {env : AliasEnv} {prog : CoreProgram} {H : List String}
    {S : SlotState} {a : Atom} {mn? : Option String} {step : FieldStep}
    (hEnv : EnvCoversSlots env S) :
    ∀ o p cc, (o, p, cc) ∈ (projProv prog H S a mn? step).origins →
      o ∈ (atomAllVars a).flatMap (varOrigins env) := by
  intro o p cc hm
  unfold projProv at hm
  rcases List.mem_append.mp hm with h1 | h2
  · rcases List.mem_map.mp h1 with ⟨⟨o', p', cc'⟩, hIn, hEq⟩
    injection hEq with ho _; rw [← ho]
    exact resolveSlotTargets_in_varOrigins hEnv o' p' cc' hIn
  · cases a with
    | var vn vt =>
      dsimp only at h2
      split at h2
      · exact storedSlotsOf_in_varOrigins hEnv o p cc h2
      · cases h2
    | _ => cases h2

private theorem atomProv_in_varOrigins {env : AliasEnv} {prog : CoreProgram} {H : List String}
    {S : SlotState} {a : Atom} (hEnv : EnvCoversSlots env S) :
    ∀ o p cc, (o, p, cc) ∈ (atomProv prog H S a).origins →
      o ∈ (atomAllVars a).flatMap (varOrigins env) := by
  intro o p cc hm
  cases a with
  | var vn vt =>
    unfold atomProv at hm
    simp only [atomAllVars, List.flatMap_cons, List.flatMap_nil, List.append_nil]
    by_cases hND : prog.needsDrop vt = true
    · simp [hND, SlotProv.opaque] at hm
    · simp only [hND, Bool.false_eq_true, ↓reduceIte] at hm
      by_cases hC : H.contains vn = true
      · simp only [hC, ↓reduceIte] at hm
        rcases List.mem_cons.mp hm with hHead | hTail
        · injection hHead with ho _; subst ho; exact varOrigins_self env o
        · simpa [atomAllVars] using storedSlotsOf_in_varOrigins hEnv o p cc hTail
      · simp only [hC, Bool.false_eq_true, ↓reduceIte] at hm
        split at hm
        · cases hm
        · rcases List.mem_map.mp hm with ⟨c, hcF, hEq⟩
          rcases List.mem_filter.mp hcF with ⟨hcIn, hcName⟩
          have hName : c.slotName = vn := beq_iff_eq.mp hcName
          injection hEq with ho _; rw [← ho]
          rw [← hName]; exact hEnv c hcIn
  | _ => simp [atomProv, SlotProv.opaque] at hm

private theorem carriedBorrowProv_in_varOrigins {env : AliasEnv} {prog : CoreProgram}
    {H : List String} {S : SlotState} {resTy : Ty} {atoms : List Atom}
    (hEnv : EnvCoversSlots env S) :
    ∀ o p cc, (o, p, cc) ∈ (carriedBorrowProv prog H S resTy atoms).origins →
      o ∈ (atoms.flatMap atomAllVars).flatMap (varOrigins env) := by
  intro o p cc hm
  unfold carriedBorrowProv at hm
  split at hm
  · rcases List.mem_flatMap.mp hm with ⟨a, haIn, haOrig⟩
    have hInA : o ∈ (atomAllVars a).flatMap (varOrigins env) := by
      unfold atomCarriedOrigins at haOrig
      split at haOrig
      · exact borrowProv_in_varOrigins hEnv o p cc haOrig
      · exact storedSlotsOf_in_varOrigins hEnv o p cc haOrig
    rcases List.mem_flatMap.mp hInA with ⟨x, hxA, hxO⟩
    exact List.mem_flatMap.mpr ⟨x, List.mem_flatMap.mpr ⟨a, haIn, hxA⟩, hxO⟩
  · cases hm

/-- Every origin in `P.origins` of a `HeapBalanced` expression is covered by `exprOrigins env e`! -/
theorem heapBalanced_origins_in_exprOrigins {prog : CoreProgram} {env : AliasEnv}
    {H H1 : List String} {S S1 : SlotState} {e : CoreExpr} {P : SlotProv}
    (hEnv : EnvCoversSlots env S)
    (hHB : HeapBalanced prog H S e H1 S1 P) :
    ∀ o p cc, (o, p, cc) ∈ P.origins → o ∈ exprOrigins env e := by
  induction hHB generalizing env with
  | atom _ =>
    intro o p cc hm
    unfold exprOrigins exprAllVars
    split at hm
    · rcases (normalizeProv_origins_mem' _ o p).mp ⟨cc, hm⟩ with ⟨c', hc'⟩
      exact atomProv_in_varOrigins hEnv o p c' hc'
    · simpa [List.flatMap_cons, List.flatMap_nil, List.append_nil] using
        carriedBorrowProv_in_varOrigins hEnv o p cc hm
  | stringLit | unary _ | ctorTag _ | dropVal _ | freeShallow _ | trap _ =>
    intro _ _ _ hm; cases hm
  | binary _ =>
    intro o p cc hm
    unfold exprOrigins exprAllVars
    rw [List.flatMap_append]
    split at hm
    · rcases List.mem_append.mp hm with h1 | h2
      · exact List.mem_append.mpr (Or.inl (borrowProv_in_varOrigins hEnv o p cc h1))
      · exact List.mem_append.mpr (Or.inr (borrowProv_in_varOrigins hEnv o p cc h2))
    · have hC := carriedBorrowProv_in_varOrigins hEnv o p cc hm
      simpa [List.flatMap_cons, List.flatMap_nil, List.append_nil, List.flatMap_append] using hC
  | callDirect _ | callForeign _ | primCall _ =>
    intro o p cc hm
    unfold exprOrigins exprAllVars
    split at hm
    · rcases List.mem_flatMap.mp hm with ⟨a, haIn, haO⟩
      rcases List.mem_flatMap.mp (borrowProv_in_varOrigins hEnv o p cc haO) with ⟨x, hxA, hxO⟩
      exact List.mem_flatMap.mpr ⟨x, List.mem_flatMap.mpr ⟨a, haIn, hxA⟩, hxO⟩
    · exact carriedBorrowProv_in_varOrigins hEnv o p cc hm
  | makeClosure _ | makeTuple _ | makeRecord _ | makeCtor _ | makeArray _ =>
    intro o p cc hm
    exact carriedBorrowProv_in_varOrigins hEnv o p cc hm
  | callClosure _ _ _ =>
    intro o p cc hm
    unfold exprOrigins exprAllVars
    rw [List.flatMap_append]
    split at hm
    · rcases List.mem_append.mp hm with h1 | h2
      · exact List.mem_append.mpr (Or.inl (borrowProv_in_varOrigins hEnv o p cc h1))
      · rcases List.mem_flatMap.mp h2 with ⟨a, haIn, haO⟩
        rcases List.mem_flatMap.mp (borrowProv_in_varOrigins hEnv o p cc haO) with ⟨x, hxA, hxO⟩
        exact List.mem_append.mpr (Or.inr (List.mem_flatMap.mpr ⟨x, List.mem_flatMap.mpr ⟨a, haIn, hxA⟩, hxO⟩))
    · have hC := carriedBorrowProv_in_varOrigins hEnv o p cc hm
      simpa [List.flatMap_cons, List.flatMap_append] using hC
  | tupleProj _ | recordProj _ | ctorProj _ =>
    intro o p cc hm
    unfold exprOrigins exprAllVars
    split at hm
    · rcases (normalizeProv_origins_mem' _ o p).mp ⟨cc, hm⟩ with ⟨c', hc'⟩
      exact projProv_in_varOrigins hEnv o p c' hc'
    · simpa [List.flatMap_cons, List.flatMap_nil, List.append_nil] using
        carriedBorrowProv_in_varOrigins hEnv o p cc hm
  | recordSetInPlace _ =>
    intro o p cc hm
    unfold exprOrigins exprAllVars
    have hC := carriedBorrowProv_in_varOrigins hEnv o p cc hm
    simpa [List.flatMap_cons, List.flatMap_nil, List.append_nil, List.flatMap_append] using hC
  | arraySet _ _ _ =>
    intro o p cc hm
    unfold exprOrigins exprAllVars
    have hC := carriedBorrowProv_in_varOrigins hEnv o p cc hm
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, List.flatMap_append, List.mem_append] at hC ⊢
    rcases hC with h1 | h2
    · exact Or.inl (Or.inl h1)
    · exact Or.inr h2
  | arraySwap _ _ _ _ _ =>
    intro o p cc hm
    unfold exprOrigins exprAllVars
    have hC := carriedBorrowProv_in_varOrigins hEnv o p cc hm
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, List.flatMap_append, List.mem_append] at hC ⊢
    exact Or.inl (Or.inl hC)
  | borrowVal _ =>
    intro o p cc hm
    unfold exprOrigins exprAllVars
    split at hm
    · exact borrowProv_in_varOrigins hEnv o p cc hm
    · cases hm
  | takeOwned _ | cloneVal _ =>
    intro o p cc hm
    unfold exprOrigins exprAllVars
    simpa [List.flatMap_cons, List.flatMap_nil, List.append_nil] using
      carriedBorrowProv_in_varOrigins hEnv o p cc hm
  | @letVal H0 Hmid H2 S0 Smid S2 P1 P2 v vty rhs body hR hFresh _ hBody ihR ihB =>
    intro o p cc hm
    have hSl : Smid.slots = S0.slots := heapBalanced_slots_eq hR
    let envBody : AliasEnv :=
      if tyMayCarryBorrow prog vty then (v, exprOrigins env rhs) :: env.filter (fun q => q.1 != v)
      else env
    have hEnvBody : EnvCoversSlots envBody (bindSlotProv prog Smid v vty P1) := by
      intro c hc
      unfold bindSlotProv at hc
      cases hB : vty.isBorrow with
      | true =>
        have hC := tyCanCarryBorrowCore_of_isBorrow' prog vty hB
        have hM : tyMayCarryBorrow prog vty = true := by rw [tyMayCarryBorrow_eq_tyCanCarryBorrowCore]; exact hC
        simp only [hB, ↓reduceIte] at hc
        rcases List.mem_append.mp hc with hNew | hOld
        · rcases List.mem_map.mp hNew with ⟨⟨o', p', cc'⟩, hInN, rfl⟩
          rcases (normalizeProv_origins_mem' _ o' p').mp ⟨cc', hInN⟩ with ⟨c', hc'⟩
          have hInR := ihR hEnv o' p' c' hc'
          dsimp only [envBody]; simp only [hM, ↓reduceIte]
          unfold varOrigins; simp only [List.find?_cons, beq_self_eq_true, Option.map_some, Option.getD_some]
          exact List.Mem.tail _ hInR
        · have hNe : c.slotName ≠ v := ((hFresh (Or.inr hC)).2.1 c hOld).1
          dsimp only [envBody]; simp only [hM, ↓reduceIte, varOrigins_update_ne env v c.slotName _ hNe]
          exact hEnv c (hSl ▸ hOld)
      | false =>
        cases hC : tyCanCarryBorrowCore prog vty with
        | true =>
          have hM : tyMayCarryBorrow prog vty = true := by rw [tyMayCarryBorrow_eq_tyCanCarryBorrowCore]; exact hC
          simp only [hB, hC, Bool.false_eq_true, ↓reduceIte] at hc
          rcases List.mem_append.mp hc with hNew | hOld
          · rcases List.mem_map.mp hNew with ⟨⟨o', p', cc'⟩, hInN, rfl⟩
            rcases (normalizeProv_origins_mem' _ o' p').mp ⟨cc', hInN⟩ with ⟨c', hc'⟩
            have hInR := ihR hEnv o' p' c' hc'
            dsimp only [envBody]; simp only [hM, ↓reduceIte]
            unfold varOrigins; simp only [List.find?_cons, beq_self_eq_true, Option.map_some, Option.getD_some]
            exact List.Mem.tail _ hInR
          · have hNe : c.slotName ≠ v := ((hFresh (Or.inr hC)).2.1 c hOld).1
            dsimp only [envBody]; simp only [hM, ↓reduceIte, varOrigins_update_ne env v c.slotName _ hNe]
            exact hEnv c (hSl ▸ hOld)
        | false =>
          have hM : tyMayCarryBorrow prog vty = false := by rw [tyMayCarryBorrow_eq_tyCanCarryBorrowCore]; exact hC
          simp only [hB, hC, Bool.false_eq_true, ↓reduceIte] at hc
          dsimp only [envBody]; simp only [hM, Bool.false_eq_true, ↓reduceIte]
          exact hEnv c (hSl ▸ hc)
    have hInBody := ihB hEnvBody o p cc hm
    rcases List.mem_flatMap.mp hInBody with ⟨x, hxBody, hxOrig⟩
    unfold exprOrigins exprAllVars
    rw [List.flatMap_append]
    cases hCB : tyMayCarryBorrow prog vty with
    | true =>
      dsimp only [envBody] at hxOrig; simp only [hCB, ↓reduceIte] at hxOrig
      by_cases hxv : x = v
      · subst hxv
        unfold varOrigins at hxOrig
        simp only [List.find?_cons, beq_self_eq_true, Option.map_some, Option.getD_some] at hxOrig
        rcases List.mem_cons.mp hxOrig with rfl | hInRhs
        · exact List.mem_append.mpr (Or.inr (List.mem_flatMap.mpr ⟨o, hxBody, varOrigins_self env o⟩))
        · exact List.mem_append.mpr (Or.inl hInRhs)
      · rw [varOrigins_update_ne env v x _ hxv] at hxOrig
        exact List.mem_append.mpr (Or.inr (List.mem_flatMap.mpr ⟨x, hxBody, hxOrig⟩))
    | false =>
      dsimp only [envBody] at hxOrig; simp only [hCB, Bool.false_eq_true, ↓reduceIte] at hxOrig
      exact List.mem_append.mpr (Or.inr (List.mem_flatMap.mpr ⟨x, hxBody, hxOrig⟩))
  | caseBool _ _ _ _ _ _ _ _ _ _ _ hOr ihT ihF =>
    intro o p cc hm
    unfold exprOrigins exprAllVars
    simp only [List.flatMap_append, List.mem_append]
    rcases hOr o p cc hm with ⟨c1, hc1⟩ | ⟨c2, hc2⟩
    · exact Or.inl (Or.inr (ihT hEnv o p c1 hc1))
    · exact Or.inr (ihF hEnv o p c2 hc2)
  | caseInt brInfos _ _ hLen _ _ _ _ _ hOr _ _ _ ihBrs ihDef =>
    intro o p cc hm
    unfold exprOrigins exprAllVars
    simp only [List.flatMap_append, List.mem_append]
    rcases hOr o p cc hm with ⟨sp, hspMem, c1, hc1⟩ | ⟨c2, hc2⟩
    · rcases List.getElem_of_mem hspMem with ⟨i, hi2, rfl⟩
      have hi1 : i < _ := hLen.symm ▸ hi2
      have hInBr := ihBrs i hi1 hi2 hEnv o p c1 hc1
      rcases List.mem_flatMap.mp hInBr with ⟨x, hxBr, hxO⟩
      exact Or.inl (Or.inr (List.mem_flatMap.mpr ⟨x, branchesAllVars_get i hi1 x hxBr, hxO⟩))
    · exact Or.inr (ihDef hEnv o p c2 hc2)

/-- Helper: updating `AliasEnv` across a `letVal` preserves `EnvCoversSlots`! -/
theorem envCoversSlots_letVal {prog : CoreProgram} {env : AliasEnv}
    {H H1 : List String} {S S1 : SlotState} {v : String} {vty : Ty} {rhs : CoreExpr} {P1 : SlotProv}
    (hEnv : EnvCoversSlots env S)
    (hR : HeapBalanced prog H S rhs H1 S1 P1)
    (hFresh : (prog.needsDrop vty = true ∨ tyCanCarryBorrowCore prog vty = true) → freshBinderForState H1 S1 v) :
    EnvCoversSlots
      (if tyMayCarryBorrow prog vty then (v, exprOrigins env rhs) :: env.filter (fun p => p.1 != v) else env)
      (bindSlotProv prog S1 v vty P1) := by
  intro c hc
  have hSl : S1.slots = S.slots := heapBalanced_slots_eq hR
  rw [tyMayCarryBorrow_eq_tyCanCarryBorrowCore]
  unfold bindSlotProv at hc
  cases hB : vty.isBorrow with
  | true =>
    have hC := tyCanCarryBorrowCore_of_isBorrow' prog vty hB
    simp only [hB, ↓reduceIte] at hc
    rcases List.mem_append.mp hc with hNew | hOld
    · rcases List.mem_map.mp hNew with ⟨⟨o', p', cc'⟩, hInN, rfl⟩
      rcases (normalizeProv_origins_mem' _ o' p').mp ⟨cc', hInN⟩ with ⟨c', hc'⟩
      have hInR := heapBalanced_origins_in_exprOrigins hEnv hR o' p' c' hc'
      simp only [hC, ↓reduceIte]
      unfold varOrigins; simp only [List.find?_cons, beq_self_eq_true, Option.map_some, Option.getD_some]
      exact List.Mem.tail _ hInR
    · have hNe : c.slotName ≠ v := ((hFresh (Or.inr hC)).2.1 c hOld).1
      simp only [hC, ↓reduceIte, varOrigins_update_ne env v c.slotName _ hNe]
      exact hEnv c (hSl ▸ hOld)
  | false =>
    cases hC : tyCanCarryBorrowCore prog vty with
    | true =>
      simp only [hB, hC, Bool.false_eq_true, ↓reduceIte] at hc ⊢
      rcases List.mem_append.mp hc with hNew | hOld
      · rcases List.mem_map.mp hNew with ⟨⟨o', p', cc'⟩, hInN, rfl⟩
        rcases (normalizeProv_origins_mem' _ o' p').mp ⟨cc', hInN⟩ with ⟨c', hc'⟩
        have hInR := heapBalanced_origins_in_exprOrigins hEnv hR o' p' c' hc'
        unfold varOrigins; simp only [List.find?_cons, beq_self_eq_true, Option.map_some, Option.getD_some]
        exact List.Mem.tail _ hInR
      · have hNe : c.slotName ≠ v := ((hFresh (Or.inr hC)).2.1 c hOld).1
        rw [varOrigins_update_ne env v c.slotName _ hNe]
        exact hEnv c (hSl ▸ hOld)
    | false =>
      simp only [hB, hC, Bool.false_eq_true, ↓reduceIte] at hc ⊢
      exact hEnv c (hSl ▸ hc)

/-! ### 4. Commuting Unused Owner Removal (`H.filter (· != d)`) Through `HeapBalanced` -/

private theorem list_flatMap_congr {α β : Type} {f g : α -> List β} {xs : List α}
    (h : ∀ x ∈ xs, f x = g x) : xs.flatMap f = xs.flatMap g := by
  induction xs with
  | nil => rfl
  | cons a rest ih =>
    simp only [List.flatMap_cons, h a (List.Mem.head _), ih (fun x hx => h x (List.Mem.tail _ hx))]

private theorem filter_contains_ne (H : List String) (d x : String) (hNe : x ≠ d) :
    (H.filter (· != d)).contains x = H.contains x := by
  cases h : H.contains x with
  | true =>
    apply List.contains_iff_mem.mpr
    exact List.mem_filter.mpr ⟨List.contains_iff_mem.mp h, bne_iff_ne.mpr hNe⟩
  | false =>
    cases h2 : (H.filter (· != d)).contains x with
    | false => rfl
    | true =>
      have hm := (List.mem_filter.mp (List.contains_iff_mem.mp h2)).1
      rw [List.contains_iff_mem.mpr hm] at h; cases h

private theorem list_filter_comm' {α : Type} (xs : List α) (p q : α -> Bool) :
    (xs.filter p).filter q = (xs.filter q).filter p := by
  induction xs with
  | nil => rfl
  | cons a rest ih =>
    simp only [List.filter_cons]
    cases hp : p a <;> cases hq : q a <;> simp [hp, hq, ih]

private theorem slotIsValid_filter_ne {H : List String} {S : SlotState} {c : SlotCap} {d : String}
    (hNe : c.rootOwner ≠ d) :
    slotIsValid (H.filter (· != d)) S c = slotIsValid H S c := by
  unfold slotIsValid
  rw [filter_contains_ne H d c.rootOwner hNe]

private theorem atom_unused_tainted_helpers {prog : CoreProgram} {H : List String} {S : SlotState}
    {d : String} {tainted : List String} {a : Atom}
    (hCov : TaintedCoversSlots d tainted S)
    (hUn : atomUsesAny tainted a = false) :
    (match a with | .var n _ => n ≠ d ∧ ∀ c ∈ S.slots, c.slotName = n → c.rootOwner ≠ d | _ => True) ∧
    resolveSlotTargets (H.filter (· != d)) S a = resolveSlotTargets H S a ∧
    (∀ o p cc, (o, p, cc) ∈ (resolveSlotTargets H S a).origins → o ≠ d) ∧
    (∀ o p cc, (o, p, cc) ∈ storedSlotsOf S a → o ≠ d) ∧
    borrowProv (H.filter (· != d)) S a = borrowProv H S a ∧
    (∀ o p cc, (o, p, cc) ∈ (borrowProv H S a).origins → o ≠ d) ∧
    (∀ mn? step, projProv prog (H.filter (· != d)) S a mn? step = projProv prog H S a mn? step ∧
      ∀ o p cc, (o, p, cc) ∈ (projProv prog H S a mn? step).origins → o ≠ d) ∧
    atomProv prog (H.filter (· != d)) S a = atomProv prog H S a ∧
    (∀ o p cc, (o, p, cc) ∈ (atomProv prog H S a).origins → o ≠ d) := by
  cases a with
  | var vn vt =>
    simp only [atomUsesAny] at hUn
    have hNotIn : vn ∉ tainted := fun hm => by
      have hT : tainted.contains vn = true := List.contains_iff_mem.mpr hm
      rw [hUn] at hT; cases hT
    have hNeD : vn ≠ d := fun hEq => hNotIn (hEq ▸ hCov.1)
    have hSlotsNe : ∀ c ∈ S.slots, c.slotName = vn → c.rootOwner ≠ d := by
      intro c hc hName hRoot
      exact hNotIn (hName ▸ hCov.2 c hc hRoot)
    have hC : (H.filter (· != d)).contains vn = H.contains vn := filter_contains_ne H d vn hNeD
    have hResEq : resolveSlotTargets (H.filter (· != d)) S (.var vn vt) = resolveSlotTargets H S (.var vn vt) := by
      unfold resolveSlotTargets; rw [hC]
    have hResNe : ∀ o p cc, (o, p, cc) ∈ (resolveSlotTargets H S (.var vn vt)).origins → o ≠ d := by
      intro o p cc hm
      unfold resolveSlotTargets at hm
      by_cases hH : H.contains vn = true
      · simp only [hH, ↓reduceIte, List.mem_singleton, Prod.mk.injEq] at hm
        rcases hm with ⟨rfl, _, _⟩; exact hNeD
      · simp only [hH, Bool.false_eq_true, ↓reduceIte] at hm
        split at hm
        · cases hm
        · rcases List.mem_map.mp hm with ⟨c, hcF, hEq⟩
          rcases List.mem_filter.mp hcF with ⟨hcIn, hcName⟩
          injection hEq with ho _; subst ho
          exact hSlotsNe c hcIn (beq_iff_eq.mp hcName)
    have hStoredNe : ∀ o p cc, (o, p, cc) ∈ storedSlotsOf S (.var vn vt) → o ≠ d := by
      intro o p cc hm
      rcases List.mem_map.mp hm with ⟨c, hcF, hEq⟩
      rcases List.mem_filter.mp hcF with ⟨hcIn, hcName⟩
      injection hEq with ho _; subst ho
      exact hSlotsNe c hcIn (beq_iff_eq.mp hcName)
    have hBorEq : borrowProv (H.filter (· != d)) S (.var vn vt) = borrowProv H S (.var vn vt) := by
      unfold borrowProv; dsimp only; rw [hResEq, hC]
    have hBorNe : ∀ o p cc, (o, p, cc) ∈ (borrowProv H S (.var vn vt)).origins → o ≠ d := by
      intro o p cc hm
      unfold borrowProv at hm
      rcases List.mem_append.mp hm with h1 | h2
      · rcases List.mem_map.mp h1 with ⟨⟨o', p', cc'⟩, hIn, hEq⟩
        injection hEq with ho _; rw [← ho]; exact hResNe o' p' cc' hIn
      · dsimp only at h2; split at h2
        · exact hStoredNe o p cc h2
        · cases h2
    have hProj : ∀ mn? step, projProv prog (H.filter (· != d)) S (.var vn vt) mn? step =
        projProv prog H S (.var vn vt) mn? step ∧
        ∀ o p cc, (o, p, cc) ∈ (projProv prog H S (.var vn vt) mn? step).origins → o ≠ d := by
      intro mn? step
      refine ⟨by unfold projProv; dsimp only; rw [hResEq, hC], ?_⟩
      intro o p cc hm
      unfold projProv at hm
      rcases List.mem_append.mp hm with h1 | h2
      · rcases List.mem_map.mp h1 with ⟨⟨o', p', cc'⟩, hIn, hEq⟩
        injection hEq with ho _; rw [← ho]; exact hResNe o' p' cc' hIn
      · dsimp only at h2; split at h2
        · exact hStoredNe o p cc h2
        · cases h2
    have hAtEq : atomProv prog (H.filter (· != d)) S (.var vn vt) = atomProv prog H S (.var vn vt) := by
      unfold atomProv; rw [hC]
    have hAtNe : ∀ o p cc, (o, p, cc) ∈ (atomProv prog H S (.var vn vt)).origins → o ≠ d := by
      intro o p cc hm
      unfold atomProv at hm
      by_cases hND : prog.needsDrop vt = true
      · simp [hND, SlotProv.opaque] at hm
      · simp only [hND, Bool.false_eq_true, ↓reduceIte] at hm
        by_cases hH : H.contains vn = true
        · simp only [hH, ↓reduceIte] at hm
          rcases List.mem_cons.mp hm with h1 | h2
          · injection h1 with ho _; subst ho; exact hNeD
          · exact hStoredNe o p cc h2
        · simp only [hH, Bool.false_eq_true, ↓reduceIte] at hm
          split at hm
          · cases hm
          · rcases List.mem_map.mp hm with ⟨c, hcF, hEq⟩
            rcases List.mem_filter.mp hcF with ⟨hcIn, hcName⟩
            injection hEq with ho _; subst ho
            exact hSlotsNe c hcIn (beq_iff_eq.mp hcName)
    exact ⟨⟨hNeD, hSlotsNe⟩, hResEq, hResNe, hStoredNe, hBorEq, hBorNe, hProj, hAtEq, hAtNe⟩
  | intLit _ | int32Lit _ | uint32Lit _ | uint64Lit _ | byteLit _
  | floatLit _ | float32Lit _ | boolLit _ | charLit _ | unitLit =>
    refine ⟨trivial, rfl, (fun _ _ _ h => by cases h), (fun _ _ _ h => by cases h),
            rfl, (fun _ _ _ h => by cases h), (fun _ _ => ⟨rfl, fun _ _ _ h => by cases h⟩),
            rfl, (fun _ _ _ h => by cases h)⟩

private theorem provIsValid_filter_ne {H : List String} {S : SlotState} {P : SlotProv} {d : String}
    (hNe : ∀ o p cc, (o, p, cc) ∈ P.origins → o ≠ d)
    (hV : provIsValid H S P) :
    provIsValid (H.filter (· != d)) S P := by
  intro o p cc hm
  rw [slotIsValid_filter_ne (hNe o p cc hm)]
  exact hV o p cc hm

private theorem atomNotDeadSlot_filter_ne {prog : CoreProgram} {H : List String} {S : SlotState}
    {d : String} {tainted : List String} {a : Atom}
    (hCov : TaintedCoversSlots d tainted S)
    (hUn : atomUsesAny tainted a = false)
    (hNotDead : atomNotDeadSlot H S a) :
    atomNotDeadSlot (H.filter (· != d)) S a := by
  have hAux := atom_unused_tainted_helpers (prog := prog) (H := H) hCov hUn
  cases a with
  | var vn vt =>
    intro c hc hName
    rw [slotIsValid_filter_ne (hAux.1.2 c hc hName)]
    exact hNotDead c hc hName
  | _ => trivial

private theorem carriedBorrowProv_filter_ne {prog : CoreProgram} {H : List String} {S : SlotState}
    {resTy : Ty} {atoms : List Atom} {d : String} {tainted : List String}
    (hCov : TaintedCoversSlots d tainted S)
    (hUn : ∀ a ∈ atoms, atomUsesAny tainted a = false) :
    carriedBorrowProv prog (H.filter (· != d)) S resTy atoms = carriedBorrowProv prog H S resTy atoms ∧
    ∀ o p cc, (o, p, cc) ∈ (carriedBorrowProv prog H S resTy atoms).origins → o ≠ d := by
  unfold carriedBorrowProv
  split
  · constructor
    · congr 1
      apply list_flatMap_congr
      intro a ha
      have hAux := atom_unused_tainted_helpers (prog := prog) (H := H) hCov (hUn a ha)
      unfold atomCarriedOrigins; split
      · rw [hAux.2.2.2.2.1]
      · rfl
    · intro o p cc hm
      rcases List.mem_flatMap.mp hm with ⟨a, ha, hInA⟩
      have hAux := atom_unused_tainted_helpers (prog := prog) (H := H) hCov (hUn a ha)
      unfold atomCarriedOrigins at hInA
      split at hInA
      · exact hAux.2.2.2.2.2.1 o p cc hInA
      · exact hAux.2.2.2.1 o p cc hInA
  · exact ⟨rfl, fun _ _ _ h => by cases h⟩

private theorem heapConsumeAtom_filter_ne {prog : CoreProgram} {H H' : List String} {S : SlotState}
    {a : Atom} {d : String} {tainted : List String}
    (hCov : TaintedCoversSlots d tainted S)
    (hUn : atomUsesAny tainted a = false)
    (hC : HeapConsumeAtom prog H S a H') :
    HeapConsumeAtom prog (H.filter (· != d)) S a (H'.filter (· != d)) := by
  have hAux := atom_unused_tainted_helpers (prog := prog) (H := H) hCov hUn
  rcases hC with ⟨hND, hPV, hM⟩
  refine ⟨atomNotDeadSlot_filter_ne (prog := prog) hCov hUn hND, ?_, ?_⟩
  · rw [hAux.2.2.2.2.1]
    exact provIsValid_filter_ne hAux.2.2.2.2.2.1 hPV
  · cases a with
    | var vn vt =>
      dsimp only at hM ⊢
      by_cases hDrop : prog.needsDrop vt = true
      · simp only [hDrop, ↓reduceIte] at hM ⊢
        rcases hM with ⟨hIn, hNoC, rfl⟩
        exact ⟨List.mem_filter.mpr ⟨hIn, bne_iff_ne.mpr hAux.1.1⟩, hNoC, list_filter_comm' H _ _⟩
      · simp only [hDrop, Bool.false_eq_true, ↓reduceIte] at hM ⊢
        subst hM; rfl
    | _ => subst hM; rfl

private theorem heapConsumeAtomsSeq_filter_ne {prog : CoreProgram} {H H' : List String} {S : SlotState}
    {args : List Atom} {d : String} {tainted : List String}
    (hCov : TaintedCoversSlots d tainted S)
    (hUn : ∀ a ∈ args, atomUsesAny tainted a = false)
    (hSeq : HeapConsumeAtomsSeq prog H S args H') :
    HeapConsumeAtomsSeq prog (H.filter (· != d)) S args (H'.filter (· != d)) := by
  induction hSeq with
  | nil => exact .nil
  | cons h1 _ ih =>
    exact .cons
      (heapConsumeAtom_filter_ne hCov (hUn _ (List.Mem.head _)) h1)
      (ih hCov (fun a ha => hUn a (List.Mem.tail _ ha)))

private theorem heapConsumeAtoms_filter_ne {prog : CoreProgram} {H H' : List String} {S : SlotState}
    {args : List Atom} {d : String} {tainted : List String}
    (hCov : TaintedCoversSlots d tainted S)
    (hUn : ∀ a ∈ args, atomUsesAny tainted a = false)
    (hC : HeapConsumeAtoms prog H S args H') :
    HeapConsumeAtoms prog (H.filter (· != d)) S args (H'.filter (· != d)) := by
  refine ⟨heapConsumeAtomsSeq_filter_ne hCov hUn hC.1, fun a ha hND => ?_⟩
  have hAux := atom_unused_tainted_helpers (prog := prog) (H := H) hCov (hUn a ha)
  rw [hAux.2.2.2.2.1]
  exact provIsValid_filter_ne hAux.2.2.2.2.2.1 (hC.2 a ha hND)

private theorem heapReadAtom_filter_ne {prog : CoreProgram} {H : List String} {S : SlotState}
    {a : Atom} {d : String} {tainted : List String}
    (hCov : TaintedCoversSlots d tainted S)
    (hUn : atomUsesAny tainted a = false)
    (hR : HeapReadAtom prog H S a) :
    HeapReadAtom prog (H.filter (· != d)) S a := by
  have hAux := atom_unused_tainted_helpers (prog := prog) (H := H) hCov hUn
  refine ⟨atomNotDeadSlot_filter_ne (prog := prog) hCov hUn hR.1, ?_⟩
  cases a with
  | var vn vt =>
    intro hND
    exact List.mem_filter.mpr ⟨hR.2 hND, bne_iff_ne.mpr hAux.1.1⟩
  | _ => trivial

private theorem heapReadWholeAtom_filter_ne {prog : CoreProgram} {H : List String} {S : SlotState}
    {a : Atom} {d : String} {tainted : List String}
    (hCov : TaintedCoversSlots d tainted S)
    (hUn : atomUsesAny tainted a = false)
    (hR : HeapReadWholeAtom prog H S a) :
    HeapReadWholeAtom prog (H.filter (· != d)) S a := by
  have hAux := atom_unused_tainted_helpers (prog := prog) (H := H) hCov hUn
  refine ⟨atomNotDeadSlot_filter_ne (prog := prog) hCov hUn hR.1, ?_, ?_⟩
  · rw [hAux.2.2.2.2.1]
    exact provIsValid_filter_ne hAux.2.2.2.2.2.1 hR.2.1
  · cases a with
    | var vn vt =>
      intro hND
      exact ⟨List.mem_filter.mpr ⟨(hR.2.2 hND).1, bne_iff_ne.mpr hAux.1.1⟩, (hR.2.2 hND).2⟩
    | _ => trivial

private theorem heapReadProjField_filter_ne {prog : CoreProgram} {H : List String} {S : SlotState}
    {a : Atom} {step : FieldStep} {d : String} {tainted : List String}
    (hCov : TaintedCoversSlots d tainted S)
    (hUn : atomUsesAny tainted a = false)
    (hR : HeapReadProjField prog H S a step) :
    HeapReadProjField prog (H.filter (· != d)) S a step := by
  have hAux := atom_unused_tainted_helpers (prog := prog) (H := H) hCov hUn
  refine ⟨heapReadAtom_filter_ne hCov hUn hR.1, ?_⟩
  rw [hAux.2.1]; exact hR.2

private theorem heapConsumeSlotOrOwned_filter_ne {prog : CoreProgram} {H H' : List String}
    {S S' : SlotState} {a : Atom} {d : String} {tainted : List String}
    (hCov : TaintedCoversSlots d tainted S)
    (hUn : atomUsesAny tainted a = false)
    (hC : HeapConsumeSlotOrOwned H S a H' S') :
    HeapConsumeSlotOrOwned (H.filter (· != d)) S a (H'.filter (· != d)) S' := by
  have hAux := atom_unused_tainted_helpers (prog := prog) (H := H) hCov hUn
  cases a with
  | var vn vt =>
    rcases hC with ⟨hNB, hIn, hNoC, rfl, rfl⟩ | ⟨hB, hNotIn, ⟨c, hcIn, hcName, hcCC, hcVal, hcUniq, rfl, rfl⟩⟩
    · exact Or.inl ⟨hNB, List.mem_filter.mpr ⟨hIn, bne_iff_ne.mpr hAux.1.1⟩, hNoC, list_filter_comm' H _ _, rfl⟩
    · refine Or.inr ⟨hB, fun hm => hNotIn (List.mem_filter.mp hm).1,
        ⟨c, hcIn, hcName, hcCC, ?_, hcUniq, rfl, rfl⟩⟩
      rw [slotIsValid_filter_ne (hAux.1.2 c hcIn hcName)]; exact hcVal
  | _ => rcases hC with ⟨rfl, rfl⟩; exact ⟨rfl, rfl⟩

/-- **Core Drop-Commutation Theorem (`heapBalanced_unused_tainted`):**
    If `e` neither references nor binds any variable in `tainted` (which covers `d` and every
    live lexical slot rooted at `d`), then:
    1. No origin in `P.origins` can have root `d`, AND
    2. Dropping `d` BEFORE `e` (running `e` from `H.filter (· != d)`) preserves `HeapBalanced`
       with exact exit heap `H'.filter (· != d)`, exact exit slot state `S'`, and exact provenance `P`! -/
theorem heapBalanced_unused_tainted {prog : CoreProgram} {H H' : List String}
    {S S' : SlotState} {e : CoreExpr} {P : SlotProv} {d : String} {tainted : List String}
    (hCov : TaintedCoversSlots d tainted S)
    (hUn : exprUsesAny tainted e = false)
    (hNB : exprBindsAny tainted e = false)
    (hHB : HeapBalanced prog H S e H' S' P) :
    (∀ o p cc, (o, p, cc) ∈ P.origins → o ≠ d) ∧
    HeapBalanced prog (H.filter (· != d)) S e (H'.filter (· != d)) S' P := by
  induction hHB with
  | atom hC =>
    rename_i H0 H1 S0 a
    have hAux := atom_unused_tainted_helpers (prog := prog) (H := H0) hCov hUn
    have hCB := carriedBorrowProv_filter_ne (prog := prog) (H := H0) (resTy := a.ty)
      (atoms := [a]) hCov (fun x hx => by simp at hx; subst hx; exact hUn)
    constructor
    · intro o p cc hm
      split at hm
      · rcases (normalizeProv_origins_mem' _ o p).mp ⟨cc, hm⟩ with ⟨c', hc'⟩
        exact hAux.2.2.2.2.2.2.2.2 o p c' hc'
      · exact hCB.2 o p cc hm
    · have hEq :
          (if a.ty.isBorrow then normalizeProv (atomProv prog (H0.filter (· != d)) S0 a)
           else carriedBorrowProv prog (H0.filter (· != d)) S0 a.ty [a]) =
          (if a.ty.isBorrow then normalizeProv (atomProv prog H0 S0 a)
           else carriedBorrowProv prog H0 S0 a.ty [a]) := by
        rw [hAux.2.2.2.2.2.2.2.1, hCB.1]
      rw [← hEq]
      exact .atom (heapConsumeAtom_filter_ne hCov hUn hC)
  | stringLit => exact ⟨(fun _ _ _ h => by cases h), .stringLit⟩
  | unary hC => exact ⟨(fun _ _ _ h => by cases h), .unary (heapConsumeAtom_filter_ne hCov hUn hC)⟩
  | binary hC =>
    rename_i H0 H1 S0 op l r ty
    simp only [exprUsesAny, Bool.or_eq_false_iff] at hUn
    have hAl := atom_unused_tainted_helpers (prog := prog) (H := H0) hCov hUn.1
    have hAr := atom_unused_tainted_helpers (prog := prog) (H := H0) hCov hUn.2
    have hUnL : ∀ a ∈ [l, r], atomUsesAny tainted a = false := fun a ha => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
      rcases ha with rfl | rfl
      · exact hUn.1
      · exact hUn.2
    have hCB := carriedBorrowProv_filter_ne (prog := prog) (H := H0) (resTy := ty) hCov hUnL
    constructor
    · intro o p cc hm
      split at hm
      · rcases List.mem_append.mp hm with h1 | h2
        · exact hAl.2.2.2.2.2.1 o p cc h1
        · exact hAr.2.2.2.2.2.1 o p cc h2
      · exact hCB.2 o p cc hm
    · have hEq :
          (if ty.isBorrow then
            { origins := (borrowProv (H0.filter (· != d)) S0 l).origins ++ (borrowProv (H0.filter (· != d)) S0 r).origins, hasUnknown := true }
           else carriedBorrowProv prog (H0.filter (· != d)) S0 ty [l, r]) =
          (if ty.isBorrow then
            { origins := (borrowProv H0 S0 l).origins ++ (borrowProv H0 S0 r).origins, hasUnknown := true }
           else carriedBorrowProv prog H0 S0 ty [l, r]) := by
        rw [hAl.2.2.2.2.1, hAr.2.2.2.2.1, hCB.1]
      rw [← hEq]
      exact .binary (heapConsumeAtoms_filter_ne hCov hUnL hC)
  | callDirect hC =>
    rename_i H0 H1 S0 fn args ty
    have hUnL : ∀ a ∈ args, atomUsesAny tainted a = false := fun a ha => by
      cases hu : atomUsesAny tainted a with
      | false => rfl
      | true =>
        have : args.any (atomUsesAny tainted) = true := List.any_eq_true.mpr ⟨a, ha, hu⟩
        simp only [exprUsesAny] at hUn; rw [hUn] at this; cases this
    have hCB := carriedBorrowProv_filter_ne (prog := prog) (H := H0) (resTy := ty) hCov hUnL
    constructor
    · intro o p cc hm
      split at hm
      · rcases List.mem_flatMap.mp hm with ⟨a, ha, hInA⟩
        exact (atom_unused_tainted_helpers (prog := prog) (H := H0) hCov (hUnL a ha)).2.2.2.2.2.1 o p cc hInA
      · exact hCB.2 o p cc hm
    · have hEq :
          (if ty.isBorrow then { origins := args.flatMap (fun a => (borrowProv (H0.filter (· != d)) S0 a).origins), hasUnknown := true }
           else carriedBorrowProv prog (H0.filter (· != d)) S0 ty args) =
          (if ty.isBorrow then { origins := args.flatMap (fun a => (borrowProv H0 S0 a).origins), hasUnknown := true }
           else carriedBorrowProv prog H0 S0 ty args) := by
        rw [hCB.1]
        congr 1; congr 1
        apply list_flatMap_congr; intro a ha
        rw [(atom_unused_tainted_helpers (prog := prog) (H := H0) hCov (hUnL a ha)).2.2.2.2.1]
      rw [← hEq]
      exact .callDirect (heapConsumeAtoms_filter_ne hCov hUnL hC)
  | callForeign hC =>
    rename_i H0 H1 S0 cSym args ty
    have hUnL : ∀ a ∈ args, atomUsesAny tainted a = false := fun a ha => by
      cases hu : atomUsesAny tainted a with
      | false => rfl
      | true =>
        have : args.any (atomUsesAny tainted) = true := List.any_eq_true.mpr ⟨a, ha, hu⟩
        simp only [exprUsesAny] at hUn; rw [hUn] at this; cases this
    have hCB := carriedBorrowProv_filter_ne (prog := prog) (H := H0) (resTy := ty) hCov hUnL
    constructor
    · intro o p cc hm
      split at hm
      · rcases List.mem_flatMap.mp hm with ⟨a, ha, hInA⟩
        exact (atom_unused_tainted_helpers (prog := prog) (H := H0) hCov (hUnL a ha)).2.2.2.2.2.1 o p cc hInA
      · exact hCB.2 o p cc hm
    · have hEq :
          (if ty.isBorrow then { origins := args.flatMap (fun a => (borrowProv (H0.filter (· != d)) S0 a).origins), hasUnknown := true }
           else carriedBorrowProv prog (H0.filter (· != d)) S0 ty args) =
          (if ty.isBorrow then { origins := args.flatMap (fun a => (borrowProv H0 S0 a).origins), hasUnknown := true }
           else carriedBorrowProv prog H0 S0 ty args) := by
        rw [hCB.1]
        congr 1; congr 1
        apply list_flatMap_congr; intro a ha
        rw [(atom_unused_tainted_helpers (prog := prog) (H := H0) hCov (hUnL a ha)).2.2.2.2.1]
      rw [← hEq]
      exact .callForeign (heapConsumeAtoms_filter_ne hCov hUnL hC)
  | primCall hC =>
    rename_i H0 H1 S0 op args ty
    have hUnL : ∀ a ∈ args, atomUsesAny tainted a = false := fun a ha => by
      cases hu : atomUsesAny tainted a with
      | false => rfl
      | true =>
        have : args.any (atomUsesAny tainted) = true := List.any_eq_true.mpr ⟨a, ha, hu⟩
        simp only [exprUsesAny] at hUn; rw [hUn] at this; cases this
    have hCB := carriedBorrowProv_filter_ne (prog := prog) (H := H0) (resTy := ty) hCov hUnL
    constructor
    · intro o p cc hm
      split at hm
      · rcases List.mem_flatMap.mp hm with ⟨a, ha, hInA⟩
        exact (atom_unused_tainted_helpers (prog := prog) (H := H0) hCov (hUnL a ha)).2.2.2.2.2.1 o p cc hInA
      · exact hCB.2 o p cc hm
    · have hEq :
          (if ty.isBorrow then { origins := args.flatMap (fun a => (borrowProv (H0.filter (· != d)) S0 a).origins), hasUnknown := true }
           else carriedBorrowProv prog (H0.filter (· != d)) S0 ty args) =
          (if ty.isBorrow then { origins := args.flatMap (fun a => (borrowProv H0 S0 a).origins), hasUnknown := true }
           else carriedBorrowProv prog H0 S0 ty args) := by
        rw [hCB.1]
        congr 1; congr 1
        apply list_flatMap_congr; intro a ha
        rw [(atom_unused_tainted_helpers (prog := prog) (H := H0) hCov (hUnL a ha)).2.2.2.2.1]
      rw [← hEq]
      exact .primCall (heapConsumeAtoms_filter_ne hCov hUnL hC)
  | makeClosure hC =>
    rename_i H0 H1 S0 clo caps ty
    have hUnL : ∀ a ∈ caps, atomUsesAny tainted a = false := fun a ha => by
      cases hu : atomUsesAny tainted a with
      | false => rfl
      | true =>
        have : caps.any (atomUsesAny tainted) = true := List.any_eq_true.mpr ⟨a, ha, hu⟩
        simp only [exprUsesAny] at hUn; rw [hUn] at this; cases this
    have hCB := carriedBorrowProv_filter_ne (prog := prog) (H := H0) (resTy := ty) hCov hUnL
    exact ⟨hCB.2, hCB.1 ▸ .makeClosure (heapConsumeAtoms_filter_ne hCov hUnL hC)⟩
  | callClosure hC hRW hPV =>
    rename_i H0 H1 S0 cal args ty
    simp only [exprUsesAny, Bool.or_eq_false_iff] at hUn
    have hUnCal := hUn.1
    have hUnArgs : ∀ a ∈ args, atomUsesAny tainted a = false := fun a ha => by
      cases hu : atomUsesAny tainted a with
      | false => rfl
      | true =>
        have : args.any (atomUsesAny tainted) = true := List.any_eq_true.mpr ⟨a, ha, hu⟩
        rw [hUn.2] at this; cases this
    have hUnAll : ∀ a ∈ cal :: args, atomUsesAny tainted a = false := fun a ha => by
      rcases List.mem_cons.mp ha with rfl | ht
      · exact hUnCal
      · exact hUnArgs a ht
    have hAcal := atom_unused_tainted_helpers (prog := prog) (H := H0) hCov hUnCal
    have hCB := carriedBorrowProv_filter_ne (prog := prog) (H := H0) (resTy := ty) hCov hUnAll
    constructor
    · intro o p cc hm
      split at hm
      · rcases List.mem_append.mp hm with h1 | h2
        · exact hAcal.2.2.2.2.2.1 o p cc h1
        · rcases List.mem_flatMap.mp h2 with ⟨a, ha, hInA⟩
          exact (atom_unused_tainted_helpers (prog := prog) (H := H0) hCov (hUnArgs a ha)).2.2.2.2.2.1 o p cc hInA
      · exact hCB.2 o p cc hm
    · have hEq :
          (if ty.isBorrow then
            { origins := (borrowProv (H0.filter (· != d)) S0 cal).origins ++ args.flatMap (fun a => (borrowProv (H0.filter (· != d)) S0 a).origins), hasUnknown := true }
           else carriedBorrowProv prog (H0.filter (· != d)) S0 ty (cal :: args)) =
          (if ty.isBorrow then
            { origins := (borrowProv H0 S0 cal).origins ++ args.flatMap (fun a => (borrowProv H0 S0 a).origins), hasUnknown := true }
           else carriedBorrowProv prog H0 S0 ty (cal :: args)) := by
        rw [hAcal.2.2.2.2.1, hCB.1]
        congr 1; congr 1; congr 1
        apply list_flatMap_congr; intro a ha
        rw [(atom_unused_tainted_helpers (prog := prog) (H := H0) hCov (hUnArgs a ha)).2.2.2.2.1]
      rw [← hEq]
      refine .callClosure (heapConsumeAtoms_filter_ne hCov hUnArgs hC)
        (heapReadWholeAtom_filter_ne hCov hUnCal hRW) ?_
      rw [hAcal.2.2.2.2.1]
      exact provIsValid_filter_ne hAcal.2.2.2.2.2.1 hPV
  | makeTuple hC =>
    rename_i H0 H1 S0 elems ty
    have hUnL : ∀ a ∈ elems, atomUsesAny tainted a = false := fun a ha => by
      cases hu : atomUsesAny tainted a with
      | false => rfl
      | true =>
        have : elems.any (atomUsesAny tainted) = true := List.any_eq_true.mpr ⟨a, ha, hu⟩
        simp only [exprUsesAny] at hUn; rw [hUn] at this; cases this
    have hCB := carriedBorrowProv_filter_ne (prog := prog) (H := H0) (resTy := ty) hCov hUnL
    exact ⟨hCB.2, hCB.1 ▸ .makeTuple (heapConsumeAtoms_filter_ne hCov hUnL hC)⟩
  | tupleProj hRP =>
    rename_i H0 S0 t idx ty
    have hAux := atom_unused_tainted_helpers (prog := prog) (H := H0) hCov hUn
    have hCB := carriedBorrowProv_filter_ne (prog := prog) (H := H0) (resTy := ty) (atoms := [t]) hCov
      (fun a ha => by simp at ha; subst ha; exact hUn)
    constructor
    · intro o p cc hm
      split at hm
      · rcases (normalizeProv_origins_mem' _ o p).mp ⟨cc, hm⟩ with ⟨c', hc'⟩
        exact (hAux.2.2.2.2.2.2.1 none (.tuple idx)).2 o p c' hc'
      · exact hCB.2 o p cc hm
    · have hEq :
          (if ty.isBorrow then normalizeProv (projProv prog (H0.filter (· != d)) S0 t none (.tuple idx))
           else carriedBorrowProv prog (H0.filter (· != d)) S0 ty [t]) =
          (if ty.isBorrow then normalizeProv (projProv prog H0 S0 t none (.tuple idx))
           else carriedBorrowProv prog H0 S0 ty [t]) := by
        rw [(hAux.2.2.2.2.2.2.1 none (.tuple idx)).1, hCB.1]
      rw [← hEq]
      exact .tupleProj (heapReadProjField_filter_ne hCov hUn hRP)
  | makeRecord hC =>
    rename_i H0 H1 S0 mn fs ty
    have hUnL : ∀ a ∈ fs, atomUsesAny tainted a = false := fun a ha => by
      cases hu : atomUsesAny tainted a with
      | false => rfl
      | true =>
        have : fs.any (atomUsesAny tainted) = true := List.any_eq_true.mpr ⟨a, ha, hu⟩
        simp only [exprUsesAny] at hUn; rw [hUn] at this; cases this
    have hCB := carriedBorrowProv_filter_ne (prog := prog) (H := H0) (resTy := ty) hCov hUnL
    exact ⟨hCB.2, hCB.1 ▸ .makeRecord (heapConsumeAtoms_filter_ne hCov hUnL hC)⟩
  | recordProj hRP =>
    rename_i H0 S0 t mn idx ty
    have hAux := atom_unused_tainted_helpers (prog := prog) (H := H0) hCov hUn
    have hCB := carriedBorrowProv_filter_ne (prog := prog) (H := H0) (resTy := ty) (atoms := [t]) hCov
      (fun a ha => by simp at ha; subst ha; exact hUn)
    constructor
    · intro o p cc hm
      split at hm
      · rcases (normalizeProv_origins_mem' _ o p).mp ⟨cc, hm⟩ with ⟨c', hc'⟩
        exact (hAux.2.2.2.2.2.2.1 (some mn) (.record idx)).2 o p c' hc'
      · exact hCB.2 o p cc hm
    · have hEq :
          (if ty.isBorrow then normalizeProv (projProv prog (H0.filter (· != d)) S0 t (some mn) (.record idx))
           else carriedBorrowProv prog (H0.filter (· != d)) S0 ty [t]) =
          (if ty.isBorrow then normalizeProv (projProv prog H0 S0 t (some mn) (.record idx))
           else carriedBorrowProv prog H0 S0 ty [t]) := by
        rw [(hAux.2.2.2.2.2.2.1 (some mn) (.record idx)).1, hCB.1]
      rw [← hEq]
      exact .recordProj (heapReadProjField_filter_ne hCov hUn hRP)
  | recordSetInPlace hRS =>
    rename_i H0 H1 S0 t mn idx v ty
    simp only [exprUsesAny, Bool.or_eq_false_iff] at hUn
    have hUnL : ∀ a ∈ [t, v], atomUsesAny tainted a = false := fun a ha => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
      rcases ha with rfl | rfl
      · exact hUn.1
      · exact hUn.2
    have hCB := carriedBorrowProv_filter_ne (prog := prog) (H := H0) (resTy := ty) hCov hUnL
    have hAt := atom_unused_tainted_helpers (prog := prog) (H := H0) hCov hUn.1
    have hAv := atom_unused_tainted_helpers (prog := prog) (H := H0) hCov hUn.2
    refine ⟨hCB.2, hCB.1 ▸ .recordSetInPlace ?_⟩
    rcases hRS with ⟨hND, hM⟩
    refine ⟨atomNotDeadSlot_filter_ne (prog := prog) hCov hUn.1 hND, ?_⟩
    cases t with
    | var vn vt =>
      rcases hM with ⟨hTyEq, hDrop, hIn, hFld, hCv, hPv⟩
      refine ⟨hTyEq, hDrop, List.mem_filter.mpr ⟨hIn, bne_iff_ne.mpr hAt.1.1⟩, hFld, ?_, ?_⟩
      · rw [list_filter_comm' H0 (· != d) (· != vn)]
        exact heapConsumeAtom_filter_ne hCov hUn.2 hCv
      · intro hVND
        rw [hAv.2.2.2.2.1]
        exact provIsValid_filter_ne hAv.2.2.2.2.2.1 (hPv hVND)
    | _ => cases hM
  | makeCtor hC =>
    rename_i H0 H1 S0 mn tag fs ty
    have hUnL : ∀ a ∈ fs, atomUsesAny tainted a = false := fun a ha => by
      cases hu : atomUsesAny tainted a with
      | false => rfl
      | true =>
        have : fs.any (atomUsesAny tainted) = true := List.any_eq_true.mpr ⟨a, ha, hu⟩
        simp only [exprUsesAny] at hUn; rw [hUn] at this; cases this
    have hCB := carriedBorrowProv_filter_ne (prog := prog) (H := H0) (resTy := ty) hCov hUnL
    exact ⟨hCB.2, hCB.1 ▸ .makeCtor (heapConsumeAtoms_filter_ne hCov hUnL hC)⟩
  | ctorTag hR => exact ⟨(fun _ _ _ h => by cases h), .ctorTag (heapReadAtom_filter_ne hCov hUn hR)⟩
  | ctorProj hRP =>
    rename_i H0 S0 t mn tag idx ty
    have hAux := atom_unused_tainted_helpers (prog := prog) (H := H0) hCov hUn
    have hCB := carriedBorrowProv_filter_ne (prog := prog) (H := H0) (resTy := ty) (atoms := [t]) hCov
      (fun a ha => by simp at ha; subst ha; exact hUn)
    constructor
    · intro o p cc hm
      split at hm
      · rcases (normalizeProv_origins_mem' _ o p).mp ⟨cc, hm⟩ with ⟨c', hc'⟩
        exact (hAux.2.2.2.2.2.2.1 (some mn) (.ctor tag idx)).2 o p c' hc'
      · exact hCB.2 o p cc hm
    · have hEq :
          (if ty.isBorrow then normalizeProv (projProv prog (H0.filter (· != d)) S0 t (some mn) (.ctor tag idx))
           else carriedBorrowProv prog (H0.filter (· != d)) S0 ty [t]) =
          (if ty.isBorrow then normalizeProv (projProv prog H0 S0 t (some mn) (.ctor tag idx))
           else carriedBorrowProv prog H0 S0 ty [t]) := by
        rw [(hAux.2.2.2.2.2.2.1 (some mn) (.ctor tag idx)).1, hCB.1]
      rw [← hEq]
      exact .ctorProj (heapReadProjField_filter_ne hCov hUn hRP)
  | makeArray hC =>
    rename_i H0 H1 S0 elems et
    have hUnL : ∀ a ∈ elems, atomUsesAny tainted a = false := fun a ha => by
      cases hu : atomUsesAny tainted a with
      | false => rfl
      | true =>
        have : elems.any (atomUsesAny tainted) = true := List.any_eq_true.mpr ⟨a, ha, hu⟩
        simp only [exprUsesAny] at hUn; rw [hUn] at this; cases this
    have hCB := carriedBorrowProv_filter_ne (prog := prog) (H := H0) (resTy := .array et) hCov hUnL
    exact ⟨hCB.2, hCB.1 ▸ .makeArray (heapConsumeAtoms_filter_ne hCov hUnL hC)⟩
  | arraySet hC hRi hPV =>
    rename_i H0 H1 S0 arr idx val et
    simp only [exprUsesAny, Bool.or_eq_false_iff] at hUn
    have hUnL : ∀ a ∈ [arr, val], atomUsesAny tainted a = false := fun a ha => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
      rcases ha with rfl | rfl
      · exact hUn.1.1
      · exact hUn.2
    have hAi := atom_unused_tainted_helpers (prog := prog) (H := H0) hCov hUn.1.2
    have hCB := carriedBorrowProv_filter_ne (prog := prog) (H := H0) (resTy := .array et) hCov hUnL
    refine ⟨hCB.2, hCB.1 ▸ .arraySet (heapConsumeAtoms_filter_ne hCov hUnL hC)
      (heapReadAtom_filter_ne hCov hUn.1.2 hRi) ?_⟩
    rw [hAi.2.2.2.2.1]
    exact provIsValid_filter_ne hAi.2.2.2.2.2.1 hPV
  | arraySwap hC hRi hRj hPVi hPVj =>
    rename_i H0 H1 S0 arr iA jA et
    simp only [exprUsesAny, Bool.or_eq_false_iff] at hUn
    have hUnL : ∀ a ∈ [arr], atomUsesAny tainted a = false := fun a ha => by
      simp at ha; subst ha; exact hUn.1.1
    have hAi := atom_unused_tainted_helpers (prog := prog) (H := H0) hCov hUn.1.2
    have hAj := atom_unused_tainted_helpers (prog := prog) (H := H0) hCov hUn.2
    have hCB := carriedBorrowProv_filter_ne (prog := prog) (H := H0) (resTy := .array et) hCov hUnL
    refine ⟨hCB.2, hCB.1 ▸ .arraySwap (heapConsumeAtom_filter_ne hCov hUn.1.1 hC)
      (heapReadAtom_filter_ne hCov hUn.1.2 hRi)
      (heapReadAtom_filter_ne hCov hUn.2 hRj) ?_ ?_⟩
    · rw [hAi.2.2.2.2.1]; exact provIsValid_filter_ne hAi.2.2.2.2.2.1 hPVi
    · rw [hAj.2.2.2.2.1]; exact provIsValid_filter_ne hAj.2.2.2.2.2.1 hPVj
  | borrowVal hRW =>
    rename_i H0 S0 t ty
    have hAux := atom_unused_tainted_helpers (prog := prog) (H := H0) hCov hUn
    constructor
    · intro o p cc hm
      split at hm
      · exact hAux.2.2.2.2.2.1 o p cc hm
      · cases hm
    · have hEq :
          (if ty.isBorrow then borrowProv (H0.filter (· != d)) S0 t else SlotProv.opaque) =
          (if ty.isBorrow then borrowProv H0 S0 t else SlotProv.opaque) := by
        rw [hAux.2.2.2.2.1]
      rw [← hEq]
      exact .borrowVal (heapReadWholeAtom_filter_ne hCov hUn hRW)
  | takeOwned hC =>
    rename_i H0 H1 S0 S1 t ty
    have hCB := carriedBorrowProv_filter_ne (prog := prog) (H := H0) (resTy := ty) (atoms := [t]) hCov
      (fun a ha => by simp at ha; subst ha; exact hUn)
    exact ⟨hCB.2, hCB.1 ▸ .takeOwned (heapConsumeSlotOrOwned_filter_ne (prog := prog) hCov hUn hC)⟩
  | cloneVal hRW =>
    rename_i H0 S0 t ty
    have hCB := carriedBorrowProv_filter_ne (prog := prog) (H := H0) (resTy := ty) (atoms := [t]) hCov
      (fun a ha => by simp at ha; subst ha; exact hUn)
    exact ⟨hCB.2, hCB.1 ▸ .cloneVal (heapReadWholeAtom_filter_ne hCov hUn hRW)⟩
  | dropVal hC =>
    exact ⟨(fun _ _ _ h => by cases h), .dropVal (heapConsumeSlotOrOwned_filter_ne (prog := prog) hCov hUn hC)⟩
  | freeShallow hU =>
    rename_i H0 H1 S0 t
    have hAux := atom_unused_tainted_helpers (prog := prog) (H := H0) hCov hUn
    refine ⟨(fun _ _ _ h => by cases h), .freeShallow ?_⟩
    cases t with
    | var vn vt =>
      rcases hU with ⟨hNB, hIn, rfl⟩
      exact ⟨hNB, List.mem_filter.mpr ⟨hIn, bne_iff_ne.mpr hAux.1.1⟩, list_filter_comm' H0 _ _⟩
    | _ => subst hU; rfl
  | trap C' => exact ⟨(fun _ _ _ h => by cases h), .trap C'⟩
  | @letVal H0 H1 H2 S0 S1 S2 P1 P2 v vty rhs body hR hFresh hBor hBody ihR ihB =>
    simp only [exprBindsAny, Bool.or_eq_false_iff] at hNB
    simp only [exprUsesAny, Bool.or_eq_false_iff] at hUn
    have hVNotT : v ∉ tainted := fun hm => by
      have hT : tainted.contains v = true := List.contains_iff_mem.mpr hm
      rw [hNB.1.1] at hT; cases hT
    have hVNeD : v ≠ d := fun hEq => hVNotT (hEq ▸ hCov.1)
    have hFiltT : tainted.filter (· != v) = tainted :=
      List.filter_eq_self.mpr (fun x hx => bne_iff_ne.mpr (fun hEq => hVNotT (hEq ▸ hx)))
    rw [hFiltT] at hUn
    rcases ihR hCov hUn.1 hNB.1.2 with ⟨hP1Ne, hR'⟩
    have hFresh' : (prog.needsDrop vty = true ∨ tyCanCarryBorrowCore prog vty = true) →
        freshBinderForState (H1.filter (· != d)) S1 v := fun hCond =>
      let ⟨hNH, hNS, hNC⟩ := hFresh hCond
      ⟨fun hm => hNH (List.mem_filter.mp hm).1, hNS, hNC⟩
    have hSl : S1.slots = S0.slots := heapBalanced_slots_eq hR
    have hCovBody : TaintedCoversSlots d tainted (bindSlotProv prog S1 v vty P1) := by
      refine ⟨hCov.1, fun c hc hRoot => ?_⟩
      unfold bindSlotProv at hc
      split at hc
      · rcases List.mem_append.mp hc with hNew | hOld
        · rcases List.mem_map.mp hNew with ⟨⟨o, p, cc⟩, hInN, rfl⟩
          rcases (normalizeProv_origins_mem' _ o p).mp ⟨cc, hInN⟩ with ⟨c', hc'⟩
          exact absurd hRoot (hP1Ne o p c' hc')
        · exact hCov.2 c (hSl ▸ hOld) hRoot
      · split at hc
        · rcases List.mem_append.mp hc with hNew | hOld
          · rcases List.mem_map.mp hNew with ⟨⟨o, p, cc⟩, hInN, rfl⟩
            rcases (normalizeProv_origins_mem' _ o p).mp ⟨cc, hInN⟩ with ⟨c', hc'⟩
            exact absurd hRoot (hP1Ne o p c' hc')
          · exact hCov.2 c (hSl ▸ hOld) hRoot
        · exact hCov.2 c (hSl ▸ hc) hRoot
    rcases ihB hCovBody hUn.2 hNB.2 with ⟨hP2Ne, hBody'⟩
    have hHBodyEq : (if prog.needsDrop vty then v :: H1 else H1).filter (· != d) =
        if prog.needsDrop vty then v :: (H1.filter (· != d)) else (H1.filter (· != d)) := by
      split
      · simp [bne_iff_ne.mpr hVNeD]
      · rfl
    rw [hHBodyEq] at hBody'
    exact ⟨hP2Ne, .letVal hR' hFresh' hBor hBody'⟩
  | caseBool hRd hPv hT hF hJT hJF hNC hNBp hNm hST hSF hOr ihT ihF =>
    rename_i H0 H1 S0 S1 S2 S_out P1 P2 P_out s onT onF ty
    simp only [exprUsesAny, Bool.or_eq_false_iff] at hUn
    simp only [exprBindsAny, Bool.or_eq_false_iff] at hNB
    have hAs := atom_unused_tainted_helpers (prog := prog) (H := H0) hCov hUn.1.1
    rcases ihT hCov hUn.1.2 hNB.1 with ⟨hP1Ne, hT'⟩
    rcases ihF hCov hUn.2 hNB.2 with ⟨hP2Ne, hF'⟩
    refine ⟨?_, .caseBool (heapReadAtom_filter_ne hCov hUn.1.1 hRd) ?_ hT' hF' hJT hJF hNC hNBp hNm hST hSF hOr⟩
    · intro o p cc hm
      rcases hOr o p cc hm with ⟨c1, hc1⟩ | ⟨c2, hc2⟩
      · exact hP1Ne o p c1 hc1
      · exact hP2Ne o p c2 hc2
    · rw [hAs.2.2.2.2.1]; exact provIsValid_filter_ne hAs.2.2.2.2.2.1 hPv
  | caseInt brInfos hRd hPv hLen hBrs hJBs hDef hJD hSD hOr hNC hNBp hNm ihBrs ihDef =>
    rename_i H0 H1 S0 Sdef S_out Pdef P_out s brs defBr ty
    simp only [exprUsesAny, Bool.or_eq_false_iff] at hUn
    simp only [exprBindsAny, Bool.or_eq_false_iff] at hNB
    have hAs := atom_unused_tainted_helpers (prog := prog) (H := H0) hCov hUn.1.1
    have hBrs' : ∀ (i : Nat) (h1 : i < brs.length) (h2 : i < brInfos.length),
        (∀ o p cc, (o, p, cc) ∈ brInfos[i].2.origins → o ≠ d) ∧
        HeapBalanced prog (H0.filter (· != d)) S0 brs[i].2 (H1.filter (· != d)) brInfos[i].1 brInfos[i].2 :=
      fun i h1 h2 => ihBrs i h1 h2 hCov (branchesUseAny_get hUn.1.2 i h1) (branchesBindAny_get hNB.1 i h1)
    rcases ihDef hCov hUn.2 hNB.2 with ⟨hDefNe, hDef'⟩
    refine ⟨?_, .caseInt brInfos (heapReadAtom_filter_ne hCov hUn.1.1 hRd) ?_ hLen
      (fun i h1 h2 => (hBrs' i h1 h2).2) hJBs hDef' hJD hSD hOr hNC hNBp hNm⟩
    · intro o p cc hm
      rcases hOr o p cc hm with ⟨sp, hspMem, c1, hc1⟩ | ⟨c2, hc2⟩
      · rcases List.getElem_of_mem hspMem with ⟨i, hi2, rfl⟩
        exact (hBrs' i (hLen.symm ▸ hi2) hi2).1 o p c1 hc1
      · exact hDefNe o p c2 hc2
    · rw [hAs.2.2.2.2.1]; exact provIsValid_filter_ne hAs.2.2.2.2.2.1 hPv

/-! ### 5. `HeapBalanced` Preservation for `wrapLeaf` and `pushSingleDrop` -/

private theorem slotIsValid_cons_mono {H : List String} {S : SlotState} {c : SlotCap} {x : String}
    (h : slotIsValid H S c = true) : slotIsValid (x :: H) S c = true := by
  unfold slotIsValid at h ⊢
  simp only [Bool.and_eq_true, List.contains_iff_mem] at h ⊢
  exact ⟨List.Mem.tail _ h.1, h.2⟩

private theorem slotIsValid_consumed_anti {H : List String} {S1 S2 : SlotState} {c : SlotCap}
    (hSub : ∀ cp ∈ S1.consumed, cp ∈ S2.consumed)
    (h : slotIsValid H S2 c = true) : slotIsValid H S1 c = true := by
  unfold slotIsValid at h ⊢
  simp only [Bool.and_eq_true, Bool.not_eq_true'] at h ⊢
  refine ⟨h.1, ?_⟩
  cases ha : S1.consumed.any (fun p => p.1 == c.rootOwner && pathsOverlap p.2 c.path) with
  | false => rfl
  | true =>
    rcases List.any_eq_true.mp ha with ⟨cp, hcp1, hMatch⟩
    have h2 : S2.consumed.any (fun p => p.1 == c.rootOwner && pathsOverlap p.2 c.path) = true :=
      List.any_eq_true.mpr ⟨cp, hSub cp hcp1, hMatch⟩
    rw [h.2] at h2; cases h2

private theorem provIsValid_sub {H : List String} {S1 S2 : SlotState} {P1 P2 : SlotProv}
    (hSubS : ∀ cp ∈ S1.consumed, cp ∈ S2.consumed)
    (hSubP : provSub P1 P2)
    (hV : provIsValid H S2 P2) : provIsValid H S1 P1 := by
  intro o p cc hm
  rcases hSubP.2 o p cc hm with ⟨cc', hm', _⟩
  exact slotIsValid_consumed_anti hSubS (hV o p cc' hm')

private theorem provIsValid_subset_H {H1 H2 : List String} {S : SlotState} {P : SlotProv}
    (hSub : ∀ x ∈ H1, x ∈ H2)
    (hV : provIsValid H1 S P) : provIsValid H2 S P := by
  intro o p cc hm
  have hv := hV o p cc hm
  unfold slotIsValid at hv ⊢
  simp only [Bool.and_eq_true, List.contains_iff_mem] at hv ⊢
  exact ⟨hSub o hv.1, hv.2⟩

private theorem needsDrop_implies_not_borrow' (prog : CoreProgram) (t : Ty)
    (h : prog.needsDrop t = true) : t.isBorrow = false := by
  cases t with
  | borrow _ => unfold CoreProgram.needsDrop tyNeedsDrop tyNeedsDrop.go at h; cases h
  | _ => rfl

private theorem exitLetSlotState_bind_eq' (prog : CoreProgram) (S : SlotState) (name : String) (ty : Ty) (P : SlotProv)
    (hFresh : tyCanCarryBorrowCore prog ty = true → ∀ c ∈ S.slots, c.slotName ≠ name) :
    exitLetSlotState prog name ty (bindSlotProv prog S name ty P) = S := by
  have hCanc : ∀ (xs ys : List SlotCap),
      (∀ c ∈ xs, (c.slotName != name) = false) →
      (∀ c ∈ ys, (c.slotName != name) = true) →
      (xs ++ ys).filter (fun c => c.slotName != name) = ys := fun xs ys hX hY => by
    rw [List.filter_append]
    rw [List.filter_eq_nil_iff.mpr (fun c hc => by simp [hX c hc])]
    rw [List.filter_eq_self.mpr hY, List.nil_append]
  cases S with
  | mk sl co =>
    unfold exitLetSlotState bindSlotProv
    cases hB : ty.isBorrow with
    | true =>
      have hC := tyCanCarryBorrowCore_of_isBorrow' prog ty hB
      simp only [Bool.true_or, ↓reduceIte]
      congr 1
      exact hCanc _ sl
        (fun c hc => by rcases List.mem_map.mp hc with ⟨⟨_, _, _⟩, _, rfl⟩; simp)
        (fun c hc => bne_iff_ne.mpr (hFresh hC c hc))
    | false =>
      cases hC : tyCanCarryBorrowCore prog ty with
      | false => simp
      | true =>
        simp only [Bool.false_eq_true, Bool.false_or, ↓reduceIte]
        congr 1
        exact hCanc _ sl
          (fun c hc => by rcases List.mem_map.mp hc with ⟨⟨_, _, _⟩, _, rfl⟩; simp)
          (fun c hc => bne_iff_ne.mpr (hFresh hC c hc))

private theorem list_filter_not_mem' {α : Type} [BEq α] [LawfulBEq α] (xs : List α) (x : α)
    (hNot : x ∉ xs) : xs.filter (· != x) = xs :=
  List.filter_eq_self.mpr (fun _ hy => bne_iff_ne.mpr (fun hEq => hNot (hEq ▸ hy)))

private theorem resolveSlotTargets_ne {H : List String} {S : SlotState} {a : Atom} {x : String}
    (hNotH : x ∉ H) (hNotS : ∀ c ∈ S.slots, c.rootOwner ≠ x) :
    ∀ o p cc, (o, p, cc) ∈ (resolveSlotTargets H S a).origins → o ≠ x := by
  intro o p cc hm
  cases a with
  | var name _ =>
    unfold resolveSlotTargets at hm
    cases hC : H.contains name with
    | true =>
      simp only [hC, ↓reduceIte, List.mem_singleton, Prod.mk.injEq] at hm
      rcases hm with ⟨rfl, _, _⟩
      exact fun hEq => hNotH (hEq ▸ List.contains_iff_mem.mp hC)
    | false =>
      simp only [hC, Bool.false_eq_true, ↓reduceIte] at hm
      split at hm
      · cases hm
      · rcases List.mem_map.mp hm with ⟨c, hcF, hEq⟩
        rcases List.mem_filter.mp hcF with ⟨hcIn, _⟩
        injection hEq with ho _; subst ho
        exact hNotS c hcIn
  | _ => unfold resolveSlotTargets at hm; cases hm

private theorem storedSlotsOf_ne {S : SlotState} {a : Atom} {x : String}
    (hNotS : ∀ c ∈ S.slots, c.rootOwner ≠ x) :
    ∀ o p cc, (o, p, cc) ∈ storedSlotsOf S a → o ≠ x := by
  intro o p cc hm
  cases a with
  | var vn _ =>
    rcases List.mem_map.mp hm with ⟨c, hcF, hEq⟩
    rcases List.mem_filter.mp hcF with ⟨hcIn, _⟩
    injection hEq with ho _; subst ho
    exact hNotS c hcIn
  | _ => cases hm

private theorem borrowProv_ne {H : List String} {S : SlotState} {a : Atom} {x : String}
    (hNotH : x ∉ H) (hNotS : ∀ c ∈ S.slots, c.rootOwner ≠ x) :
    ∀ o p cc, (o, p, cc) ∈ (borrowProv H S a).origins → o ≠ x := by
  intro o p cc hm
  cases a with
  | var vn vt =>
    unfold borrowProv at hm; dsimp only at hm
    rcases List.mem_append.mp hm with h1 | h2
    · rcases List.mem_map.mp h1 with ⟨⟨o', p', cc'⟩, hIn, hEq⟩
      injection hEq with ho _; subst ho
      exact resolveSlotTargets_ne hNotH hNotS o' p' cc' hIn
    · split at h2
      · exact storedSlotsOf_ne hNotS o p cc h2
      · cases h2
  | _ => unfold borrowProv at hm; cases hm

private theorem atomProv_ne {prog : CoreProgram} {H : List String} {S : SlotState} {a : Atom} {x : String}
    (hNotH : x ∉ H) (hNotS : ∀ c ∈ S.slots, c.rootOwner ≠ x) :
    ∀ o p cc, (o, p, cc) ∈ (atomProv prog H S a).origins → o ≠ x := by
  intro o p cc hm
  cases a with
  | var vn vt =>
    unfold atomProv at hm
    split at hm
    · cases hm
    · split at hm
      · rename_i hCont
        simp only [List.mem_cons] at hm
        rcases hm with hEq | hSt
        · injection hEq with ho _; subst ho
          exact fun hEq => hNotH (hEq ▸ List.contains_iff_mem.mp hCont)
        · exact storedSlotsOf_ne hNotS o p cc hSt
      · dsimp only at hm
        split at hm
        · cases hm
        · rcases List.mem_map.mp hm with ⟨c, hcF, hEq⟩
          rcases List.mem_filter.mp hcF with ⟨hcIn, _⟩
          injection hEq with ho _; subst ho
          exact hNotS c hcIn
  | _ => unfold atomProv at hm; cases hm

private theorem projProv_ne {prog : CoreProgram} {H : List String} {S : SlotState} {a : Atom}
    {mn? : Option String} {step : FieldStep} {x : String}
    (hNotH : x ∉ H) (hNotS : ∀ c ∈ S.slots, c.rootOwner ≠ x) :
    ∀ o p cc, (o, p, cc) ∈ (projProv prog H S a mn? step).origins → o ≠ x := by
  intro o p cc hm
  cases a with
  | var vn vt =>
    unfold projProv at hm; dsimp only at hm
    rcases List.mem_append.mp hm with h1 | h2
    · rcases List.mem_map.mp h1 with ⟨⟨o', p', cc'⟩, hIn, hEq⟩
      injection hEq with ho _; subst ho
      exact resolveSlotTargets_ne hNotH hNotS o' p' cc' hIn
    · split at h2
      · exact storedSlotsOf_ne hNotS o p cc h2
      · cases h2
  | _ => unfold projProv at hm; cases hm

private theorem carriedBorrowProv_ne {prog : CoreProgram} {H : List String} {S : SlotState}
    {resTy : Ty} {atoms : List Atom} {x : String}
    (hNotH : x ∉ H) (hNotS : ∀ c ∈ S.slots, c.rootOwner ≠ x) :
    ∀ o p cc, (o, p, cc) ∈ (carriedBorrowProv prog H S resTy atoms).origins → o ≠ x := by
  intro o p cc hm
  unfold carriedBorrowProv at hm
  split at hm
  · rcases List.mem_flatMap.mp hm with ⟨a, _, haO⟩
    unfold atomCarriedOrigins at haO
    split at haO
    · exact borrowProv_ne hNotH hNotS o p cc haO
    · exact storedSlotsOf_ne hNotS o p cc haO
  · cases hm

/-- A fresh variable `x` (absent from `H`, `S.slots`'s `rootOwner`s, and not bound in `e`)
    cannot appear as a provenance origin in `P.origins` of a `HeapBalanced` expression. -/
private theorem heapBalanced_origins_fresh {prog : CoreProgram} {H H1 : List String} {S S1 : SlotState}
    {e : CoreExpr} {P : SlotProv} {x : String}
    (hNoDiv : noDivergingLetRhs e = true)
    (hNotH : x ∉ H)
    (hNotS : ∀ c ∈ S.slots, c.rootOwner ≠ x)
    (hNoBind : exprBindsAny [x] e = false)
    (hHB : HeapBalanced prog H S e H1 S1 P) :
    ∀ o p cc, (o, p, cc) ∈ P.origins → o ≠ x := by
  induction hHB with
  | atom _ =>
    intro o p cc hm
    split at hm
    · rcases (normalizeProv_origins_mem' _ o p).mp ⟨cc, hm⟩ with ⟨c', hc'⟩
      exact atomProv_ne hNotH hNotS o p c' hc'
    · exact carriedBorrowProv_ne hNotH hNotS o p cc hm
  | stringLit | unary _ | ctorTag _ | dropVal _ | freeShallow _ | trap _ =>
    intro _ _ _ hm; cases hm
  | binary _ =>
    intro o p cc hm
    split at hm
    · rcases List.mem_append.mp hm with h1 | h2
      · exact borrowProv_ne hNotH hNotS o p cc h1
      · exact borrowProv_ne hNotH hNotS o p cc h2
    · exact carriedBorrowProv_ne hNotH hNotS o p cc hm
  | callDirect _ | callForeign _ | primCall _ =>
    intro o p cc hm
    split at hm
    · rcases List.mem_flatMap.mp hm with ⟨_, _, haO⟩
      exact borrowProv_ne hNotH hNotS o p cc haO
    · exact carriedBorrowProv_ne hNotH hNotS o p cc hm
  | makeClosure _ | makeTuple _ | makeRecord _ | makeCtor _ | makeArray _
  | recordSetInPlace _ | arraySet _ _ _ | arraySwap _ _ _ _ _ | takeOwned _ | cloneVal _ =>
    intro o p cc hm
    exact carriedBorrowProv_ne hNotH hNotS o p cc hm
  | callClosure _ _ _ =>
    intro o p cc hm
    split at hm
    · rcases List.mem_append.mp hm with h1 | h2
      · exact borrowProv_ne hNotH hNotS o p cc h1
      · rcases List.mem_flatMap.mp h2 with ⟨_, _, haO⟩
        exact borrowProv_ne hNotH hNotS o p cc haO
    · exact carriedBorrowProv_ne hNotH hNotS o p cc hm
  | tupleProj _ | recordProj _ | ctorProj _ =>
    intro o p cc hm
    split at hm
    · rcases (normalizeProv_origins_mem' _ o p).mp ⟨cc, hm⟩ with ⟨c', hc'⟩
      exact projProv_ne hNotH hNotS o p c' hc'
    · exact carriedBorrowProv_ne hNotH hNotS o p cc hm
  | borrowVal _ =>
    intro o p cc hm
    split at hm
    · exact borrowProv_ne hNotH hNotS o p cc hm
    · cases hm
  | @letVal H0 Hmid H2 S0 Smid S2 P1 P2 v vty rhs body hR _ _ _ ihR ihB =>
    simp only [noDivergingLetRhs, Bool.and_eq_true, Bool.not_eq_true'] at hNoDiv
    simp only [exprBindsAny, Bool.or_eq_false_iff] at hNoBind
    have hVNeX : v ≠ x := fun hEq => by subst hEq; simp at hNoBind
    have hP1Ne := ihR hNoDiv.1.2 hNotH hNotS hNoBind.1.2
    have hNotMid : x ∉ Hmid := fun hm =>
      hNotH (heapBalanced_mem_in_of_mem_out hNoDiv.1.2 hNoDiv.1.1 hNoBind.1.2 hR hm)
    have hNotHBody : x ∉ (if prog.needsDrop vty then v :: Hmid else Hmid) := by
      split
      · intro hm; rcases List.mem_cons.mp hm with hEq | hT
        · exact hVNeX hEq.symm
        · exact hNotMid hT
      · exact hNotMid
    have hSl : Smid.slots = S0.slots := heapBalanced_slots_eq hR
    have hNotSBody : ∀ c ∈ (bindSlotProv prog Smid v vty P1).slots, c.rootOwner ≠ x := by
      intro c hc
      unfold bindSlotProv at hc
      split at hc
      · rcases List.mem_append.mp hc with hNew | hOld
        · rcases List.mem_map.mp hNew with ⟨⟨o', p', cc'⟩, hInN, rfl⟩
          rcases (normalizeProv_origins_mem' _ o' p').mp ⟨cc', hInN⟩ with ⟨c', hc'⟩
          exact hP1Ne o' p' c' hc'
        · exact hNotS c (hSl ▸ hOld)
      · split at hc
        · rcases List.mem_append.mp hc with hNew | hOld
          · rcases List.mem_map.mp hNew with ⟨⟨o', p', cc'⟩, hInN, rfl⟩
            rcases (normalizeProv_origins_mem' _ o' p').mp ⟨cc', hInN⟩ with ⟨c', hc'⟩
            exact hP1Ne o' p' c' hc'
          · exact hNotS c (hSl ▸ hOld)
        · exact hNotS c (hSl ▸ hc)
    exact ihB hNoDiv.2 hNotHBody hNotSBody hNoBind.2
  | caseBool _ _ _ _ _ _ _ _ _ _ _ hOr ihT ihF =>
    simp only [noDivergingLetRhs, Bool.and_eq_true] at hNoDiv
    simp only [exprBindsAny, Bool.or_eq_false_iff] at hNoBind
    intro o p cc hm
    rcases hOr o p cc hm with ⟨c1, hc1⟩ | ⟨c2, hc2⟩
    · exact ihT hNoDiv.1 hNotH hNotS hNoBind.1 o p c1 hc1
    · exact ihF hNoDiv.2 hNotH hNotS hNoBind.2 o p c2 hc2
  | caseInt brInfos _ _ hLen _ _ _ _ _ hOr _ _ _ ihBrs ihDef =>
    simp only [noDivergingLetRhs, Bool.and_eq_true] at hNoDiv
    simp only [exprBindsAny, Bool.or_eq_false_iff] at hNoBind
    intro o p cc hm
    rcases hOr o p cc hm with ⟨sp, hspMem, c1, hc1⟩ | ⟨c2, hc2⟩
    · rcases List.getElem_of_mem hspMem with ⟨i, hi2, rfl⟩
      exact ihBrs i (hLen.symm ▸ hi2) hi2
        (branchesNoDivLetRhs_get hNoDiv.1 i (hLen.symm ▸ hi2))
        hNotH hNotS (branchesBindAny_get hNoBind.1 i (hLen.symm ▸ hi2)) o p c1 hc1
    · exact ihDef hNoDiv.2 hNotH hNotS hNoBind.2 o p c2 hc2

/-- Exact `HeapBalanced` construction for the `atom (.var retName ty)` tail of `wrapLeaf`,
    when `retName` is unconditionally fresh wrt `(H_rem, S1)`. -/
private theorem heapBalanced_atom_bound_ret {prog : CoreProgram} {H_rem : List String} {S1 : SlotState}
    {retName : String} {ty : Ty} {P : SlotProv}
    (hFresh : freshBinderForState H_rem S1 retName)
    (hNorm : normalizeProv P = P)
    (hNonCarry : tyCanCarryBorrowCore prog ty = false → P.origins = [])
    (hNonBor : ty.isBorrow = false → (∀ o p cc, (o, p, cc) ∈ P.origins → cc = false) ∧ (P.origins ≠ [] → P.hasUnknown = true))
    (hNonEmpty : P.origins ≠ [] ∨ P.hasUnknown = true)
    (hPVal : provIsValid H_rem S1 P) :
    let H_in := if prog.needsDrop ty then retName :: H_rem else H_rem
    let S_in := bindSlotProv prog S1 retName ty P
    HeapBalanced prog H_in S_in (.atom (.var retName ty)) H_rem S_in P := by
  intro H_in S_in
  have hS_consumed : S_in.consumed = S1.consumed := bindSlotProv_consumed prog S1 retName ty P
  have hOldNil : S1.slots.filter (fun c => c.slotName == retName) = [] :=
    List.filter_eq_nil_iff.mpr (fun c hc => by simp [beq_false_of_ne (hFresh.2.1 c hc).1])
  have hSlotsFilt : S_in.slots.filter (fun c => c.slotName == retName) =
      if ty.isBorrow then
        P.origins.map (fun (o, p, cc) => { slotName := retName, rootOwner := o, path := p, canConsume := cc, hasUnknown := P.hasUnknown })
      else if tyCanCarryBorrowCore prog ty then
        P.origins.map (fun (o, p, _) => { slotName := retName, rootOwner := o, path := p, canConsume := false, hasUnknown := true })
      else [] := by
    dsimp only [S_in]; unfold bindSlotProv; rw [hNorm]
    cases hB : ty.isBorrow with
    | true =>
      simp only [↓reduceIte, List.filter_append, hOldNil, List.append_nil]
      exact List.filter_eq_self.mpr (fun c hc => by rcases List.mem_map.mp hc with ⟨⟨_, _, _⟩, _, rfl⟩; simp)
    | false =>
      cases hC : tyCanCarryBorrowCore prog ty with
      | true =>
        simp only [Bool.false_eq_true, ↓reduceIte, List.filter_append, hOldNil, List.append_nil]
        exact List.filter_eq_self.mpr (fun c hc => by rcases List.mem_map.mp hc with ⟨⟨_, _, _⟩, _, rfl⟩; simp)
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte, hOldNil]
  have hSlotValHin : ∀ c ∈ S_in.slots, c.slotName = retName → slotIsValid H_in S_in c = true := by
    intro c hc hName
    have hInF : c ∈ S_in.slots.filter (fun x => x.slotName == retName) :=
      List.mem_filter.mpr ⟨hc, beq_iff_eq.mpr hName⟩
    rw [hSlotsFilt] at hInF
    have hLift : ∀ (o : String) (p : List FieldStep) (cc : Bool), (o, p, cc) ∈ P.origins →
        slotIsValid H_in S_in { slotName := retName, rootOwner := o, path := p, canConsume := cc } = true := by
      intro o p cc hm
      have hv := hPVal o p cc hm
      unfold slotIsValid at hv ⊢
      rw [hS_consumed]
      dsimp only [H_in]
      split
      · simp only [Bool.and_eq_true, List.contains_iff_mem] at hv ⊢
        exact ⟨List.Mem.tail _ hv.1, hv.2⟩
      · exact hv
    cases hB : ty.isBorrow with
    | true =>
      simp only [hB, ↓reduceIte] at hInF
      rcases List.mem_map.mp hInF with ⟨⟨o, p, cc⟩, hm, rfl⟩
      simpa [slotIsValid] using hLift o p cc hm
    | false =>
      cases hC : tyCanCarryBorrowCore prog ty with
      | true =>
        simp only [hB, hC, Bool.false_eq_true, ↓reduceIte] at hInF
        rcases List.mem_map.mp hInF with ⟨⟨o, p, cc⟩, hm, rfl⟩
        simpa [slotIsValid] using hLift o p cc hm
      | false =>
        simp only [hB, hC, Bool.false_eq_true, ↓reduceIte] at hInF; cases hInF
  have hHinCont : H_in.contains retName = prog.needsDrop ty := by
    dsimp only [H_in]
    cases hND : prog.needsDrop ty with
    | true => simp
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      cases hc : H_rem.contains retName with
      | false => rfl
      | true => exact absurd (List.contains_iff_mem.mp hc) hFresh.1
  have hNoCRet : noConsumedFields S_in retName := by
    intro p hp; rw [hS_consumed] at hp; exact hFresh.2.2 (retName, p) hp rfl
  have hRetSlotValid : prog.needsDrop ty = true →
      slotIsValid H_in S_in { slotName := "", rootOwner := retName, path := [], canConsume := false } = true := by
    intro hND
    unfold slotIsValid
    simp only [Bool.and_eq_true, Bool.not_eq_true', hHinCont, hND, true_and]
    cases ha : S_in.consumed.any (fun p => p.1 == retName && pathsOverlap p.2 []) with
    | false => rfl
    | true =>
      rcases List.any_eq_true.mp ha with ⟨⟨o, cp⟩, hcp, hM⟩
      simp only [Bool.and_eq_true, beq_iff_eq] at hM
      exact absurd (hM.1 ▸ hcp) (hNoCRet cp)
  have hStoredValid : ∀ o p cc, (o, p, cc) ∈ storedSlotsOf S_in (.var retName ty) →
      slotIsValid H_in S_in { slotName := "", rootOwner := o, path := p, canConsume := cc } = true := by
    intro o p cc hm
    rcases List.mem_map.mp hm with ⟨c, hcF, hEq⟩
    rcases List.mem_filter.mp hcF with ⟨hcIn, hcName⟩
    injection hEq with ho hrest; injection hrest with hp _
    subst ho; subst hp
    simpa [slotIsValid] using hSlotValHin c hcIn (beq_iff_eq.mp hcName)
  have hConsume : HeapConsumeAtom prog H_in S_in (.var retName ty) H_rem := by
    refine ⟨hSlotValHin, ?_, ?_⟩
    · intro o p cc hm
      unfold borrowProv at hm
      rcases List.mem_append.mp hm with h1 | h2
      · rcases List.mem_map.mp h1 with ⟨⟨o', p', cc'⟩, hInR, hEq⟩
        injection hEq with ho hrest; injection hrest with hp _
        subst ho; subst hp
        unfold resolveSlotTargets at hInR
        rw [hHinCont] at hInR
        cases hND : prog.needsDrop ty with
        | true =>
          simp only [hND, ↓reduceIte, List.mem_singleton, Prod.mk.injEq] at hInR
          rcases hInR with ⟨rfl, rfl, _⟩
          simpa [slotIsValid] using hRetSlotValid hND
        | false =>
          simp only [hND, Bool.false_eq_true, ↓reduceIte] at hInR
          split at hInR
          · cases hInR
          · rcases List.mem_map.mp hInR with ⟨c, hcF, hEqC⟩
            rcases List.mem_filter.mp hcF with ⟨hcIn, hcName⟩
            injection hEqC with ho2 hrest2; injection hrest2 with hp2 _
            subst ho2; subst hp2
            simpa [slotIsValid] using hSlotValHin c hcIn (beq_iff_eq.mp hcName)
      · dsimp only at h2
        split at h2
        · exact hStoredValid o p cc h2
        · cases h2
    · dsimp only [H_in]
      cases hND : prog.needsDrop ty with
      | true =>
        simp only [↓reduceIte]
        exact ⟨List.Mem.head _, hNoCRet, by simp [list_filter_not_mem' H_rem retName hFresh.1]⟩
      | false => simp
  have hProvEq :
      (if ty.isBorrow then normalizeProv (atomProv prog H_in S_in (.var retName ty))
       else carriedBorrowProv prog H_in S_in ty [.var retName ty]) = P := by
    cases hB : ty.isBorrow with
    | true =>
      have hND : prog.needsDrop ty = false := by
        cases h : prog.needsDrop ty with
        | false => rfl
        | true => rw [needsDrop_implies_not_borrow' prog ty h] at hB; cases hB
      simp only [↓reduceIte]
      unfold atomProv
      rw [hND, hHinCont, hND]
      simp only [Bool.false_eq_true, ↓reduceIte, hSlotsFilt, hB]
      cases hOs : P.origins with
      | nil =>
        simp only [List.map_nil, List.isEmpty_nil, ↓reduceIte]
        have hUnk : P.hasUnknown = true := by
          rcases hNonEmpty with hNe | hU
          · exact absurd hOs hNe
          · exact hU
        cases P with
        | mk os hu =>
          simp only at hOs hUnk; subst hOs; subst hUnk; rfl
      | cons head tail =>
        have hNE : ((head :: tail).map (fun x =>
            { slotName := retName, rootOwner := x.1, path := x.2.1, canConsume := x.2.2, hasUnknown := P.hasUnknown : SlotCap })).isEmpty = false := rfl
        rw [hNE]; simp only [Bool.false_eq_true, ↓reduceIte]
        have hMapEq : ((head :: tail).map fun x =>
            { slotName := retName, rootOwner := x.1, path := x.2.1, canConsume := x.2.2, hasUnknown := P.hasUnknown : SlotCap }).map
            (fun c => (c.rootOwner, c.path, c.canConsume)) = head :: tail := by
          rw [List.map_map]
          have : ((fun c : SlotCap => (c.rootOwner, c.path, c.canConsume)) ∘
              (fun x : SlotOrigin => { slotName := retName, rootOwner := x.1, path := x.2.1, canConsume := x.2.2, hasUnknown := P.hasUnknown })) = id := by
            funext ⟨o, p, cc⟩; rfl
          rw [this, List.map_id]
        have hAnyEq : (((head :: tail).map fun x =>
            { slotName := retName, rootOwner := x.1, path := x.2.1, canConsume := x.2.2, hasUnknown := P.hasUnknown : SlotCap }).any
            (fun c => c.hasUnknown)) = P.hasUnknown := by
          cases P.hasUnknown <;> simp
        rw [hMapEq, hAnyEq]
        have hPmk : { origins := head :: tail, hasUnknown := P.hasUnknown : SlotProv } = P := by
          cases P with | mk os hu => simp only at hOs; subst hOs; rfl
        rw [hPmk, hNorm]
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      unfold carriedBorrowProv
      cases hC : tyCanCarryBorrowCore prog ty with
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        have hOs := hNonCarry hC
        have hUnk : P.hasUnknown = true := by
          rcases hNonEmpty with hNe | hU
          · exact absurd hOs hNe
          · exact hU
        cases P with | mk os hu => simp only at hOs hUnk; subst hOs; subst hUnk; rfl
      | true =>
        simp only [↓reduceIte, List.flatMap_cons, List.flatMap_nil, List.append_nil,
                   atomCarriedOrigins, Atom.ty, hB, Bool.false_eq_true, storedSlotsOf, hSlotsFilt, hC]
        have ⟨hAllF, hUnkNe⟩ := hNonBor hB
        have hMapEq : ∀ (os : List SlotOrigin), (∀ o p cc, (o, p, cc) ∈ os → cc = false) →
            (os.map (fun x =>
              { slotName := retName, rootOwner := x.1, path := x.2.1, canConsume := false, hasUnknown := true : SlotCap })).map
              (fun c => (c.rootOwner, c.path, false)) = os := by
          intro os hF
          induction os with
          | nil => rfl
          | cons hd tl ih =>
            rcases hd with ⟨o, p, cc⟩
            have hcc := hF o p cc (List.Mem.head _)
            subst hcc
            simp only [List.map_cons, ih (fun o' p' cc' hm => hF o' p' cc' (List.Mem.tail _ hm))]
        rw [hMapEq P.origins hAllF]
        have hUnk : P.hasUnknown = true := by
          rcases hNonEmpty with hNe | hU
          · exact hUnkNe hNe
          · exact hU
        cases P with | mk os hu => simp only at hUnk; subst hUnk; rfl
  rw [← hProvEq]
  exact .atom hConsume

/-- `wrapLeaf` preserves `HeapBalanced` identically (same `S1` and `P`, exit heap `H1.filter (· != d)`). -/
private theorem heapBalanced_wrapLeaf {prog : CoreProgram} {H H1 : List String} {S S1 : SlotState}
    {e : CoreExpr} {P : SlotProv} {drpName d : String} {dty : Ty}
    (hNoDiv : noDivergingLetRhs e = true)
    (hNotDiv : exprDiverges e = false)
    (hDNB : dty.isBorrow = false)
    (hDIn : d ∈ H1)
    (hDNoC : noConsumedFields S1 d)
    (hDNeRet : d ≠ s!"{drpName}_r")
    (hFresh : freshBinderForState H1 S1 s!"{drpName}_r")
    (hPVal : provIsValid (H1.filter (· != d)) S1 P)
    (hHB : HeapBalanced prog H S e H1 S1 P) :
    HeapBalanced prog H S
      (.letVal s!"{drpName}_r" e.ty e
        (.letVal drpName .unit (.dropVal (.var d dty) dty)
          (.atom (.var s!"{drpName}_r" e.ty))))
      (H1.filter (· != d)) S1 P := by
  let leafRet := s!"{drpName}_r"
  let H_b := if prog.needsDrop e.ty then leafRet :: H1 else H1
  let S_b := bindSlotProv prog S1 leafRet e.ty P
  let H_rem := H1.filter (· != d)
  have hHbFilt : H_b.filter (· != d) = if prog.needsDrop e.ty then leafRet :: H_rem else H_rem := by
    dsimp only [H_b, H_rem]
    cases hND : prog.needsDrop e.ty with
    | true => simp [leafRet, hDNeRet.symm]
    | false => rfl
  have hDInHb : d ∈ H_b := by
    dsimp only [H_b]; split
    · exact List.Mem.tail _ hDIn
    · exact hDIn
  have hDrop : HeapBalanced prog H_b S_b (.dropVal (.var d dty) dty) (H_b.filter (· != d)) S_b SlotProv.opaque :=
    .dropVal (Or.inl ⟨hDNB, hDInHb, fun p hp => by rw [bindSlotProv_consumed] at hp; exact hDNoC p hp, rfl, rfl⟩)
  have hFreshRem : freshBinderForState H_rem S1 leafRet :=
    ⟨fun hm => hFresh.1 (List.mem_filter.mp hm).1, hFresh.2.1, hFresh.2.2⟩
  have hAtom : HeapBalanced prog (H_b.filter (· != d)) S_b (.atom (.var leafRet e.ty)) H_rem S_b P := by
    rw [hHbFilt]
    exact heapBalanced_atom_bound_ret hFreshRem
      (heapBalanced_prov_norm hHB)
      (heapBalanced_prov_noncarry hHB)
      (heapBalanced_prov_nonborrow hHB)
      (heapBalanced_nondiv_prov_nonEmptyOrUnk hNoDiv hNotDiv hHB)
      hPVal
  have hBody : HeapBalanced prog H_b S_b
      (.letVal drpName .unit (.dropVal (.var d dty) dty) (.atom (.var leafRet e.ty)))
      H_rem S_b P := by
    have hUnit : prog.needsDrop .unit = false := rfl
    have hUnitC : tyCanCarryBorrowCore prog .unit = false := rfl
    have hAtom' : HeapBalanced prog
        (if prog.needsDrop Ty.unit = true then drpName :: H_b.filter (· != d) else H_b.filter (· != d))
        (bindSlotProv prog S_b drpName Ty.unit SlotProv.opaque)
        (.atom (.var leafRet e.ty)) H_rem S_b P := by
      simpa only [hUnit, Bool.false_eq_true, ↓reduceIte, bindSlotProv, Ty.isBorrow, hUnitC] using hAtom
    have hBodyRaw := @HeapBalanced.letVal prog H_b (H_b.filter (· != d)) H_rem S_b S_b S_b SlotProv.opaque P
      drpName Ty.unit (.dropVal (.var d dty) dty) (.atom (.var leafRet e.ty))
      hDrop
      (fun h => by rcases h with h | h <;> simp [hUnit, hUnitC] at h)
      (fun h => by cases h)
      hAtom'
    simpa only [exitLetSlotState, Ty.isBorrow, hUnitC, Bool.or_self, Bool.false_eq_true, ↓reduceIte] using hBodyRaw
  have hLet := HeapBalanced.letVal hHB (fun _ => hFresh) id hBody
  have hExit : exitLetSlotState prog leafRet e.ty S_b = S1 :=
    exitLetSlotState_bind_eq' prog S1 leafRet e.ty P (fun _ c hc => (hFresh.2.1 c hc).1)
  rwa [hExit] at hLet

/-- Prepending `let drpName = dropVal d in e` before an expression `e` that neither references nor
    binds anything in `tainted` preserves `HeapBalanced` with exit heap `H1.filter (· != d)`. -/
private theorem heapBalanced_prependDrop {prog : CoreProgram} {H H1 : List String} {S S1 : SlotState}
    {e : CoreExpr} {P : SlotProv} {drpName d : String} {dty : Ty} {tainted : List String}
    (hNoDiv : noDivergingLetRhs e = true)
    (hNotDiv : exprDiverges e = false)
    (hDNB : dty.isBorrow = false)
    (hDInOut : d ∈ H1)
    (hDNoCOut : noConsumedFields S1 d)
    (hCov : TaintedCoversSlots d tainted S)
    (hUn : exprUsesAny tainted e = false)
    (hNB : exprBindsAny tainted e = false)
    (hHB : HeapBalanced prog H S e H1 S1 P) :
    HeapBalanced prog H S (.letVal drpName .unit (.dropVal (.var d dty) dty) e) (H1.filter (· != d)) S1 P := by
  have hNoBindD : exprBindsAny [d] e = false :=
    exprBindsAny_sub_false (fun x hx => by simp at hx; subst hx; exact hCov.1) hNB
  have hDIn : d ∈ H := heapBalanced_mem_in_of_mem_out hNoDiv hNotDiv hNoBindD hHB hDInOut
  have hDNoC : noConsumedFields S d := fun p hp =>
    hDNoCOut p (heapBalanced_consumed_mono hNoDiv hNotDiv hHB (d, p) hp)
  have hDrop : HeapBalanced prog H S (.dropVal (.var d dty) dty) (H.filter (· != d)) S SlotProv.opaque :=
    .dropVal (Or.inl ⟨hDNB, hDIn, hDNoC, rfl, rfl⟩)
  have hE' := (heapBalanced_unused_tainted hCov hUn hNB hHB).2
  have hUnit : prog.needsDrop .unit = false := rfl
  have hUnitC : tyCanCarryBorrowCore prog .unit = false := rfl
  have hE'' : HeapBalanced prog
      (if prog.needsDrop Ty.unit = true then drpName :: H.filter (· != d) else H.filter (· != d))
      (bindSlotProv prog S drpName Ty.unit SlotProv.opaque)
      e (H1.filter (· != d)) S1 P := by
    simpa only [hUnit, Bool.false_eq_true, ↓reduceIte, bindSlotProv, Ty.isBorrow, hUnitC] using hE'
  have hLet := @HeapBalanced.letVal prog H (H.filter (· != d)) (H1.filter (· != d)) S S S1 SlotProv.opaque P
    drpName Ty.unit (.dropVal (.var d dty) dty) e
    hDrop
    (fun h => by rcases h with h | h <;> simp [hUnit, hUnitC] at h)
    (fun h => by cases h)
    hE''
  simpa only [exitLetSlotState, Ty.isBorrow, hUnitC, Bool.or_self, Bool.false_eq_true, ↓reduceIte] using hLet

private theorem pushSingleDrop_letVal_other' (prog : CoreProgram) (drpName d : String) (dty : Ty)
    (tainted : List String) (v : String) (vty : Ty) (rhs body : CoreExpr)
    (hNotDiv : exprDiverges (.letVal v vty rhs body) = false)
    (hNotDrop : ¬∃ target targetTy, vty = .unit ∧ rhs = .dropVal target targetTy) :
    pushSingleDrop prog drpName d dty tainted (.letVal v vty rhs body) =
      (if !exprUsesAny tainted rhs && !exprUsesAny tainted body && !exprBindsAny tainted (.letVal v vty rhs body) then
        some (.letVal drpName .unit (.dropVal (.var d dty) dty) (.letVal v vty rhs body))
      else if tainted.contains v || v == drpName then none
      else if exprUsesAny tainted rhs && exprHasBorrowSink prog rhs then none
      else
        let tainted' :=
          if (exprUsesAny tainted rhs || exprBindsAny tainted rhs) && tyMayCarryBorrow prog vty then v :: tainted
          else tainted
        match pushSingleDrop prog drpName d dty tainted' body with
        | some body' => some (.letVal v vty rhs body')
        | none => none) := by
  rw [pushSingleDrop]
  · simp only [hNotDiv, Bool.false_eq_true, ↓reduceIte]; rfl
  · intro target targetTy h1 h2; exact hNotDrop ⟨target, targetTy, h1, h2⟩

private theorem pushDropBranches_len {prog : CoreProgram} {drpName d : String} {dty : Ty}
    {tainted : List String} {brs brs' : List (Int × CoreExpr)}
    (h : pushDropBranches prog drpName d dty tainted brs = some brs') :
    brs'.length = brs.length ∧
    ∀ (i : Nat) (h1 : i < brs.length) (h2 : i < brs'.length),
      pushSingleDrop prog drpName d dty tainted brs[i].2 = some brs'[i].2 := by
  induction brs generalizing brs' with
  | nil =>
    simp only [pushDropBranches, Option.some.injEq] at h; subst h
    exact ⟨rfl, fun _ h1 _ => by cases h1⟩
  | cons kv rest ih =>
    rcases kv with ⟨k, b⟩
    unfold pushDropBranches at h; dsimp only [bind, Option.bind] at h
    cases hb : pushSingleDrop prog drpName d dty tainted b with
    | none => rw [hb] at h; cases h
    | some b' =>
      rw [hb] at h
      cases hr : pushDropBranches prog drpName d dty tainted rest with
      | none => rw [hr] at h; cases h
      | some rest' =>
        rw [hr] at h; injection h with hEq; subst hEq
        rcases ih hr with ⟨hLen, hGet⟩
        refine ⟨congrArg Nat.succ hLen, fun i h1 h2 => ?_⟩
        cases i with
        | zero => exact hb
        | succ j => exact hGet j (Nat.lt_of_succ_lt_succ h1) (Nat.lt_of_succ_lt_succ h2)

private theorem sizeOf_branch_lt {s : Atom} {brs : List (Int × CoreExpr)} {defBr : CoreExpr} {ty : Ty}
    {i : Nat} (hi : i < brs.length) :
    sizeOf brs[i].2 < sizeOf (CoreExpr.caseInt s brs defBr ty) := by
  have h1 : sizeOf brs[i] < sizeOf brs := List.sizeOf_lt_of_mem (List.getElem_mem hi)
  have h2 : sizeOf brs[i].2 < sizeOf brs[i] := by cases brs[i]; simp; omega
  simp; omega

private theorem heapBalanced_pushSingleDrop_leaf {prog : CoreProgram} {drpName d : String} {dty : Ty}
    {H H1 : List String} {S S1 : SlotState} {e e' : CoreExpr} {P : SlotProv}
    {tainted : List String}
    (hDiv : exprDiverges e = false)
    (hNoDiv : noDivergingLetRhs e = true)
    (hNoBindAny : ∀ xs, exprBindsAny xs e = false)
    (hPushEq : pushSingleDrop prog drpName d dty tainted e =
      if exprUsesAny tainted e then
        some (.letVal s!"{drpName}_r" e.ty e
          (.letVal drpName .unit (.dropVal (.var d dty) dty)
            (.atom (.var s!"{drpName}_r" e.ty))))
      else
        some (.letVal drpName .unit (.dropVal (.var d dty) dty) e))
    (hDNB : dty.isBorrow = false)
    (hDInOut : d ∈ H1)
    (hDNoCOut : noConsumedFields S1 d)
    (hDNeRet : d ≠ s!"{drpName}_r")
    (hFreshIn : freshBinderForState H S s!"{drpName}_r")
    (hNoRetCons : ∀ cp ∈ S1.consumed, cp.1 ≠ s!"{drpName}_r")
    (hPVal : provIsValid (H1.filter (· != d)) S1 P)
    (hCov : TaintedCoversSlots d tainted S)
    (hHB : HeapBalanced prog H S e H1 S1 P)
    (hPush : pushSingleDrop prog drpName d dty tainted e = some e') :
    HeapBalanced prog H S e' (H1.filter (· != d)) S1 P := by
  rw [hPushEq] at hPush
  cases hU : exprUsesAny tainted e with
  | true =>
    simp only [hU, ↓reduceIte, Option.some.injEq] at hPush; subst hPush
    have hFreshOut : freshBinderForState H1 S1 s!"{drpName}_r" :=
      ⟨fun hm => hFreshIn.1 (heapBalanced_mem_in_of_mem_out hNoDiv hDiv (hNoBindAny _) hHB hm),
       fun c hc => hFreshIn.2.1 c ((heapBalanced_slots_eq hHB) ▸ hc), hNoRetCons⟩
    exact heapBalanced_wrapLeaf hNoDiv hDiv hDNB hDInOut hDNoCOut hDNeRet hFreshOut hPVal hHB
  | false =>
    simp only [hU, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hPush; subst hPush
    exact heapBalanced_prependDrop hNoDiv hDiv hDNB hDInOut hDNoCOut hCov hU (hNoBindAny _) hHB

/-- **Full `HeapBalanced` Memory-Safety Preservation for `pushSingleDrop`:**
    Pushing an owned drop `(drpName, d, dty)` down into ANY `HeapBalanced` expression `e`
    (with `noDivergingLetRhs e = true`, `TaintedCoversSlots d tainted S`, and fresh `s!"{drpName}_r"`)
    yields a `HeapBalanced` expression `e'` exiting with `H1.filter (· != d)`, exact `S1`, and exact `P`! -/
theorem heapBalanced_pushSingleDrop {prog : CoreProgram} {drpName d : String} {dty : Ty}
    {H H1 : List String} {S S1 : SlotState} {e e' : CoreExpr} {P : SlotProv}
    {tainted : List String}
    (hNoDiv : noDivergingLetRhs e = true)
    (hDNB : dty.isBorrow = false)
    (hDInOut : exprDiverges e = false → d ∈ H1)
    (hDNoCOut : exprDiverges e = false → noConsumedFields S1 d)
    (hDNeRet : d ≠ s!"{drpName}_r")
    (hFreshIn : freshBinderForState H S s!"{drpName}_r")
    (hNoRetCons : ∀ cp ∈ S1.consumed, cp.1 ≠ s!"{drpName}_r")
    (hNoBind : exprBindsAny [d, drpName, s!"{drpName}_r"] e = false)
    (hPVal : provIsValid (H1.filter (· != d)) S1 P)
    (hCov : TaintedCoversSlots d tainted S)
    (hHB : HeapBalanced prog H S e H1 S1 P)
    (hPush : pushSingleDrop prog drpName d dty tainted e = some e') :
    HeapBalanced prog H S e' (H1.filter (· != d)) S1 P := by
  match e with
  | .trap r ty =>
    cases hHB with
    | trap C' =>
      have hDiv : exprDiverges (.trap r ty) = true := rfl
      unfold pushSingleDrop at hPush
      simp only [hDiv, ↓reduceIte, Option.some.injEq] at hPush
      subst hPush; exact .trap C'
  | .letVal v vty rhs body =>
    cases hHB with
    | @letVal _ Hmid _ _ Smid S2 P1 P2 _ _ _ _ hR hFreshV hBor hBody =>
      cases hDiv : exprDiverges (.letVal v vty rhs body) with
      | true =>
        unfold pushSingleDrop at hPush
        simp only [hDiv, ↓reduceIte, Option.some.injEq] at hPush
        subst hPush
        exact heapBalanced_diverges_any_exit hDiv (.letVal hR hFreshV hBor hBody) _
      | false =>
        simp only [noDivergingLetRhs, Bool.and_eq_true, Bool.not_eq_true'] at hNoDiv
        simp only [exprDiverges] at hDiv
        have hExitCons : (exitLetSlotState prog v vty S2).consumed = S2.consumed := exitLetSlotState_consumed prog v vty S2
        have hDIn2 : d ∈ H1 := hDInOut hDiv
        have hDNoC2 : noConsumedFields S2 d := fun p hp =>
          hDNoCOut hDiv p (hExitCons.symm ▸ hp)
        have hNoRetCons2 : ∀ cp ∈ S2.consumed, cp.1 ≠ s!"{drpName}_r" := by
          intro cp hcp; exact hNoRetCons cp (hExitCons.symm ▸ hcp)
        have hPVal2 : provIsValid (H1.filter (· != d)) S2 P := by
          intro o p cc hm
          have hv := hPVal o p cc hm
          unfold slotIsValid at hv ⊢
          rwa [hExitCons] at hv
        simp only [exprBindsAny, Bool.or_eq_false_iff] at hNoBind
        have hVNeAll : v ≠ d ∧ v ≠ drpName ∧ v ≠ s!"{drpName}_r" := by
          have h0 := hNoBind.1.1
          refine ⟨fun h => by subst h; simp at h0, fun h => by subst h; simp at h0, fun h => by subst h; simp at h0⟩
        have hNoBindRetRhs : exprBindsAny [s!"{drpName}_r"] rhs = false :=
          exprBindsAny_sub_false (vs1 := [s!"{drpName}_r"]) (vs2 := [d, drpName, s!"{drpName}_r"])
            (fun x hx => by simp at hx ⊢; exact Or.inr (Or.inr hx)) hNoBind.1.2
        have hSlRhs : Smid.slots = S.slots := heapBalanced_slots_eq hR
        have hFreshMid : freshBinderForState (if prog.needsDrop vty then v :: Hmid else Hmid) (bindSlotProv prog Smid v vty P1) s!"{drpName}_r" := by
          have hNotInMid : s!"{drpName}_r" ∉ Hmid := fun hm =>
            hFreshIn.1 (heapBalanced_mem_in_of_mem_out hNoDiv.1.2 hNoDiv.1.1 hNoBindRetRhs hR hm)
          have hConsMid : ∀ cp ∈ Smid.consumed, cp.1 ≠ s!"{drpName}_r" := fun cp hcp =>
            hNoRetCons2 cp (heapBalanced_consumed_mono hNoDiv.2 hDiv hBody cp (by rwa [bindSlotProv_consumed]))
          have hP1NoRet : ∀ o p cc, (o, p, cc) ∈ P1.origins → o ≠ s!"{drpName}_r" :=
            heapBalanced_origins_fresh hNoDiv.1.2 hFreshIn.1 (fun c hc => (hFreshIn.2.1 c hc).2) hNoBindRetRhs hR
          refine ⟨?_, ?_, ?_⟩
          · split
            · intro hm; rcases List.mem_cons.mp hm with hEq | hTail
              · exact hVNeAll.2.2 hEq.symm
              · exact hNotInMid hTail
            · exact hNotInMid
          · intro c hc
            unfold bindSlotProv at hc
            split at hc
            · rcases List.mem_append.mp hc with hNew | hOld
              · rcases List.mem_map.mp hNew with ⟨⟨o, p, cc⟩, hInN, rfl⟩
                rcases (normalizeProv_origins_mem' _ o p).mp ⟨cc, hInN⟩ with ⟨c', hc'⟩
                exact ⟨hVNeAll.2.2, hP1NoRet o p c' hc'⟩
              · exact hFreshIn.2.1 c (hSlRhs ▸ hOld)
            · split at hc
              · rcases List.mem_append.mp hc with hNew | hOld
                · rcases List.mem_map.mp hNew with ⟨⟨o, p, cc⟩, hInN, rfl⟩
                  rcases (normalizeProv_origins_mem' _ o p).mp ⟨cc, hInN⟩ with ⟨c', hc'⟩
                  exact ⟨hVNeAll.2.2, hP1NoRet o p c' hc'⟩
                · exact hFreshIn.2.1 c (hSlRhs ▸ hOld)
              · exact hFreshIn.2.1 c (hSlRhs ▸ hc)
          · intro cp hcp; rw [bindSlotProv_consumed] at hcp; exact hConsMid cp hcp
        by_cases hDL : ∃ target targetTy, vty = .unit ∧ rhs = .dropVal target targetTy
        · rcases hDL with ⟨target, targetTy, rfl, rfl⟩
          unfold pushSingleDrop at hPush
          simp only [exprDiverges, hDiv, Bool.false_eq_true, ↓reduceIte] at hPush
          split at hPush
          · cases hPush
          · split at hPush
            · cases hPush
            · split at hPush
              · rename_i body' hRec
                injection hPush with hEq; subst hEq
                have hUnitC : tyCanCarryBorrowCore prog .unit = false := rfl
                have hCovB : TaintedCoversSlots d tainted (bindSlotProv prog Smid v .unit P1) := by
                  have hSb : (bindSlotProv prog Smid v .unit P1).slots = S.slots := by
                    simp [bindSlotProv, Ty.isBorrow, hUnitC, hSlRhs]
                  exact ⟨hCov.1, fun c hc hRoot => hCov.2 c (hSb ▸ hc) hRoot⟩
                have hBody' := heapBalanced_pushSingleDrop hNoDiv.2 hDNB (fun _ => hDIn2) (fun _ => hDNoC2) hDNeRet
                  hFreshMid hNoRetCons2 hNoBind.2 hPVal2 hCovB hBody hRec
                exact .letVal hR hFreshV hBor hBody'
              · cases hPush
        · rw [pushSingleDrop_letVal_other' prog drpName d dty tainted v vty rhs body hDiv hDL] at hPush
          split at hPush
          · rename_i hAllUn
            injection hPush with hEq; subst hEq
            simp only [Bool.and_eq_true, Bool.not_eq_true'] at hAllUn
            have hVNotT : v ∉ tainted := fun hm => by
              simp only [exprBindsAny, Bool.or_eq_false_iff] at hAllUn
              have hT : tainted.contains v = true := List.contains_iff_mem.mpr hm
              rw [hAllUn.2.1.1] at hT; cases hT
            have hFiltT : tainted.filter (· != v) = tainted :=
              List.filter_eq_self.mpr (fun x hx => bne_iff_ne.mpr (fun hEq => hVNotT (hEq ▸ hx)))
            have hUnWhole : exprUsesAny tainted (.letVal v vty rhs body) = false := by
              simp only [exprUsesAny, hFiltT, hAllUn.1.1, hAllUn.1.2, Bool.or_self]
            exact heapBalanced_prependDrop
              (by simp [noDivergingLetRhs, hNoDiv]) hDiv hDNB hDIn2
              (hDNoCOut hDiv) hCov hUnWhole hAllUn.2 (.letVal hR hFreshV hBor hBody)
          · split at hPush
            · cases hPush
            · split at hPush
              · cases hPush
              · cases hRec : pushSingleDrop prog drpName d dty
                  (if (exprUsesAny tainted rhs || exprBindsAny tainted rhs) && tyMayCarryBorrow prog vty then v :: tainted
                   else tainted) body with
                | none => dsimp only at hPush; rw [hRec] at hPush; cases hPush
                | some body' =>
                  dsimp only at hPush; rw [hRec] at hPush
                  injection hPush with hEq; subst hEq
                  have hCovB : TaintedCoversSlots d
                      (if (exprUsesAny tainted rhs || exprBindsAny tainted rhs) && tyMayCarryBorrow prog vty then v :: tainted
                       else tainted)
                      (bindSlotProv prog Smid v vty P1) := by
                    cases hUseR : (exprUsesAny tainted rhs || exprBindsAny tainted rhs) with
                    | true =>
                      cases hCB : tyMayCarryBorrow prog vty with
                      | true =>
                        simp only [Bool.and_self, ↓reduceIte]
                        refine ⟨List.Mem.tail _ hCov.1, fun c hc hRoot => ?_⟩
                        unfold bindSlotProv at hc
                        split at hc
                        · rcases List.mem_append.mp hc with hNew | hOld
                          · rcases List.mem_map.mp hNew with ⟨⟨_, _, _⟩, _, rfl⟩; exact List.Mem.head _
                          · exact List.Mem.tail _ (hCov.2 c (hSlRhs ▸ hOld) hRoot)
                        · split at hc
                          · rcases List.mem_append.mp hc with hNew | hOld
                            · rcases List.mem_map.mp hNew with ⟨⟨_, _, _⟩, _, rfl⟩; exact List.Mem.head _
                            · exact List.Mem.tail _ (hCov.2 c (hSlRhs ▸ hOld) hRoot)
                          · exact List.Mem.tail _ (hCov.2 c (hSlRhs ▸ hc) hRoot)
                      | false =>
                        have hCC : tyCanCarryBorrowCore prog vty = false := by
                          rw [← tyMayCarryBorrow_eq_tyCanCarryBorrowCore]; exact hCB
                        have hNBv : vty.isBorrow = false := by
                          cases hb : vty.isBorrow with
                          | false => rfl
                          | true => rw [tyCanCarryBorrowCore_of_isBorrow' prog vty hb] at hCC; cases hCC
                        simp only [Bool.and_false, Bool.false_eq_true, ↓reduceIte]
                        have hSb : (bindSlotProv prog Smid v vty P1).slots = S.slots := by
                          simp [bindSlotProv, hNBv, hCC, hSlRhs]
                        exact ⟨hCov.1, fun c hc hRoot => hCov.2 c (hSb ▸ hc) hRoot⟩
                    | false =>
                      simp only [Bool.or_eq_false_iff] at hUseR
                      simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte]
                      have hP1NeD := (heapBalanced_unused_tainted hCov hUseR.1 hUseR.2 hR).1
                      refine ⟨hCov.1, fun c hc hRoot => ?_⟩
                      unfold bindSlotProv at hc
                      split at hc
                      · rcases List.mem_append.mp hc with hNew | hOld
                        · rcases List.mem_map.mp hNew with ⟨⟨o, p, cc⟩, hInN, rfl⟩
                          rcases (normalizeProv_origins_mem' _ o p).mp ⟨cc, hInN⟩ with ⟨c', hc'⟩
                          exact absurd hRoot (hP1NeD o p c' hc')
                        · exact hCov.2 c (hSlRhs ▸ hOld) hRoot
                      · split at hc
                        · rcases List.mem_append.mp hc with hNew | hOld
                          · rcases List.mem_map.mp hNew with ⟨⟨o, p, cc⟩, hInN, rfl⟩
                            rcases (normalizeProv_origins_mem' _ o p).mp ⟨cc, hInN⟩ with ⟨c', hc'⟩
                            exact absurd hRoot (hP1NeD o p c' hc')
                          · exact hCov.2 c (hSlRhs ▸ hOld) hRoot
                        · exact hCov.2 c (hSlRhs ▸ hc) hRoot
                  have hBody' := heapBalanced_pushSingleDrop hNoDiv.2 hDNB (fun _ => hDIn2) (fun _ => hDNoC2) hDNeRet
                    hFreshMid hNoRetCons2 hNoBind.2 hPVal2 hCovB hBody hRec
                  exact .letVal hR hFreshV hBor hBody'
  | .caseBool s onT onF ty =>
    cases hHB with
    | caseBool hRd hPv hT hF hJT hJF hNC hNBp hNm hST hSF hOr =>
      cases hDiv : exprDiverges (.caseBool s onT onF ty) with
      | true =>
        unfold pushSingleDrop at hPush
        simp only [hDiv, ↓reduceIte, Option.some.injEq] at hPush
        subst hPush
        exact heapBalanced_diverges_any_exit hDiv (.caseBool hRd hPv hT hF hJT hJF hNC hNBp hNm hST hSF hOr) _
      | false =>
        unfold pushSingleDrop at hPush
        simp only [hDiv, Bool.false_eq_true, ↓reduceIte] at hPush
        simp only [noDivergingLetRhs, Bool.and_eq_true] at hNoDiv
        simp only [exprBindsAny, Bool.or_eq_false_iff] at hNoBind
        cases hSU : atomUsesAny tainted s with
        | true =>
          simp only [hSU, ↓reduceIte, Option.some.injEq] at hPush; subst hPush
          have hNoBindRet : exprBindsAny [s!"{drpName}_r"] (.caseBool s onT onF ty) = false :=
            exprBindsAny_sub_false (vs1 := [s!"{drpName}_r"]) (vs2 := [d, drpName, s!"{drpName}_r"])
              (fun x hx => by simp at hx ⊢; exact Or.inr (Or.inr hx))
              (by simp [exprBindsAny, hNoBind])
          have hFreshOut : freshBinderForState H1 S1 s!"{drpName}_r" :=
            ⟨fun hm => hFreshIn.1 (heapBalanced_mem_in_of_mem_out
              (by simp [noDivergingLetRhs, hNoDiv]) hDiv hNoBindRet
              (.caseBool hRd hPv hT hF hJT hJF hNC hNBp hNm hST hSF hOr) hm),
             fun c hc => hFreshIn.2.1 c (hJT.1 ▸ hc), hNoRetCons⟩
          exact heapBalanced_wrapLeaf (by simp [noDivergingLetRhs, hNoDiv]) hDiv hDNB
            (hDInOut hDiv) (hDNoCOut hDiv) hDNeRet hFreshOut hPVal
            (.caseBool hRd hPv hT hF hJT hJF hNC hNBp hNm hST hSF hOr)
        | false =>
          simp only [hSU, Bool.false_eq_true, ↓reduceIte] at hPush
          split at hPush
          · rename_i hBrsUn
            injection hPush with hEq; subst hEq
            simp only [Bool.and_eq_true, Bool.not_eq_true'] at hBrsUn
            have hUnWhole : exprUsesAny tainted (.caseBool s onT onF ty) = false := by
              simp [exprUsesAny, hSU, hBrsUn.1.1, hBrsUn.1.2]
            exact heapBalanced_prependDrop (by simp [noDivergingLetRhs, hNoDiv]) hDiv hDNB
              (hDInOut hDiv) (hDNoCOut hDiv) hCov hUnWhole hBrsUn.2
              (.caseBool hRd hPv hT hF hJT hJF hNC hNBp hNm hST hSF hOr)
          · dsimp only [bind, Option.bind] at hPush
            cases ht : pushSingleDrop prog drpName d dty tainted onT with
            | none => rw [ht] at hPush; cases hPush
            | some t' =>
              rw [ht] at hPush
              cases hf : pushSingleDrop prog drpName d dty tainted onF with
              | none => rw [hf] at hPush; cases hPush
              | some f' =>
                rw [hf] at hPush; injection hPush with hEq; subst hEq
                have hT' := heapBalanced_pushSingleDrop hNoDiv.1 hDNB (fun _ => hDInOut hDiv)
                  (fun _ p hp => hDNoCOut hDiv p (hJT.2.2 _ hp)) hDNeRet hFreshIn
                  (fun cp hcp => hNoRetCons cp (hJT.2.2 _ hcp)) hNoBind.1
                  (provIsValid_sub hJT.2.2 hST hPVal) hCov hT ht
                have hF' := heapBalanced_pushSingleDrop hNoDiv.2 hDNB (fun _ => hDInOut hDiv)
                  (fun _ p hp => hDNoCOut hDiv p (hJF.2.2 _ hp)) hDNeRet hFreshIn
                  (fun cp hcp => hNoRetCons cp (hJF.2.2 _ hcp)) hNoBind.2
                  (provIsValid_sub hJF.2.2 hSF hPVal) hCov hF hf
                exact .caseBool hRd hPv hT' hF' hJT hJF hNC hNBp hNm hST hSF hOr
  | .caseInt s brs defBr ty =>
    cases hHB with
    | caseInt brInfos hRd hPv hLen hBrs hJBs hDef hJD hSD hOr hNC hNBp hNm =>
      cases hDiv : exprDiverges (.caseInt s brs defBr ty) with
      | true =>
        unfold pushSingleDrop at hPush
        simp only [hDiv, ↓reduceIte, Option.some.injEq] at hPush
        subst hPush
        exact heapBalanced_diverges_any_exit hDiv
          (.caseInt brInfos hRd hPv hLen hBrs hJBs hDef hJD hSD hOr hNC hNBp hNm) _
      | false =>
        unfold pushSingleDrop at hPush
        simp only [hDiv, Bool.false_eq_true, ↓reduceIte] at hPush
        simp only [noDivergingLetRhs, Bool.and_eq_true] at hNoDiv
        simp only [exprBindsAny, Bool.or_eq_false_iff] at hNoBind
        cases hSU : atomUsesAny tainted s with
        | true =>
          simp only [hSU, ↓reduceIte, Option.some.injEq] at hPush; subst hPush
          have hNoBindRet : exprBindsAny [s!"{drpName}_r"] (.caseInt s brs defBr ty) = false :=
            exprBindsAny_sub_false (vs1 := [s!"{drpName}_r"]) (vs2 := [d, drpName, s!"{drpName}_r"])
              (fun x hx => by simp at hx ⊢; exact Or.inr (Or.inr hx))
              (by simp [exprBindsAny, hNoBind])
          have hFreshOut : freshBinderForState H1 S1 s!"{drpName}_r" :=
            ⟨fun hm => hFreshIn.1 (heapBalanced_mem_in_of_mem_out
              (by simp [noDivergingLetRhs, hNoDiv]) hDiv hNoBindRet
              (.caseInt brInfos hRd hPv hLen hBrs hJBs hDef hJD hSD hOr hNC hNBp hNm) hm),
             fun c hc => hFreshIn.2.1 c (hJD.1 ▸ hc), hNoRetCons⟩
          exact heapBalanced_wrapLeaf (by simp [noDivergingLetRhs, hNoDiv]) hDiv hDNB
            (hDInOut hDiv) (hDNoCOut hDiv) hDNeRet hFreshOut hPVal
            (.caseInt brInfos hRd hPv hLen hBrs hJBs hDef hJD hSD hOr hNC hNBp hNm)
        | false =>
          simp only [hSU, Bool.false_eq_true, ↓reduceIte] at hPush
          split at hPush
          · rename_i hBrsUn
            injection hPush with hEq; subst hEq
            simp only [Bool.and_eq_true, Bool.not_eq_true'] at hBrsUn
            have hUnWhole : exprUsesAny tainted (.caseInt s brs defBr ty) = false := by
              simp [exprUsesAny, hSU, hBrsUn.1.1, hBrsUn.1.2]
            exact heapBalanced_prependDrop (by simp [noDivergingLetRhs, hNoDiv]) hDiv hDNB
              (hDInOut hDiv) (hDNoCOut hDiv) hCov hUnWhole hBrsUn.2
              (.caseInt brInfos hRd hPv hLen hBrs hJBs hDef hJD hSD hOr hNC hNBp hNm)
          · dsimp only [bind, Option.bind] at hPush
            cases hbrs : pushDropBranches prog drpName d dty tainted brs with
            | none => rw [hbrs] at hPush; cases hPush
            | some brs' =>
              rw [hbrs] at hPush
              cases hdef : pushSingleDrop prog drpName d dty tainted defBr with
              | none => rw [hdef] at hPush; cases hPush
              | some defBr' =>
                rw [hdef] at hPush; injection hPush with hEq; subst hEq
                rcases pushDropBranches_len hbrs with ⟨hLen', hGet'⟩
                have hBrs' : ∀ (i : Nat) (h1 : i < brs'.length) (h2 : i < brInfos.length),
                    HeapBalanced prog H S brs'[i].2 (H1.filter (· != d)) brInfos[i].1 brInfos[i].2 := by
                  intro i h1 h2
                  have h1o : i < brs.length := hLen' ▸ h1
                  have hJB := hJBs i h1o h2
                  have _ : sizeOf brs[i].2 < 1 + sizeOf s + sizeOf brs + sizeOf defBr + sizeOf ty := by
                    have hLt := sizeOf_branch_lt (s := s) (defBr := defBr) (ty := ty) h1o
                    simp only [CoreExpr.caseInt.sizeOf_spec] at hLt
                    omega
                  exact heapBalanced_pushSingleDrop (branchesNoDivLetRhs_get hNoDiv.1 i h1o) hDNB
                    (fun _ => hDInOut hDiv)
                    (fun _ p hp => hDNoCOut hDiv p (hJB.1.2.2 _ hp)) hDNeRet hFreshIn
                    (fun cp hcp => hNoRetCons cp (hJB.1.2.2 _ hcp))
                    (branchesBindAny_get hNoBind.1 i h1o)
                    (provIsValid_sub hJB.1.2.2 hJB.2 hPVal) hCov (hBrs i h1o h2) (hGet' i h1o h1)
                have hDef' := heapBalanced_pushSingleDrop hNoDiv.2 hDNB (fun _ => hDInOut hDiv)
                  (fun _ p hp => hDNoCOut hDiv p (hJD.2.2 _ hp)) hDNeRet hFreshIn
                  (fun cp hcp => hNoRetCons cp (hJD.2.2 _ hcp)) hNoBind.2
                  (provIsValid_sub hJD.2.2 hSD hPVal) hCov hDef hdef
                exact .caseInt brInfos hRd hPv (hLen'.trans hLen) hBrs'
                  (fun i h1 h2 => hJBs i (hLen' ▸ h1) h2) hDef' hJD hSD hOr hNC hNBp hNm
  | .atom _ | .stringLit _ | .unary _ _ _ | .binary _ _ _ _
  | .callDirect _ _ _ | .callForeign _ _ _ | .primCall _ _ _
  | .makeClosure _ _ _ | .callClosure _ _ _
  | .makeTuple _ _ | .tupleProj _ _ _
  | .makeRecord _ _ _ | .recordProj _ _ _ _ | .recordSetInPlace _ _ _ _ _
  | .makeCtor _ _ _ _ | .ctorTag _ _ | .ctorProj _ _ _ _ _
  | .makeArray _ _ | .arraySet _ _ _ _ | .arraySwap _ _ _ _
  | .borrowVal _ _ | .takeOwned _ _ | .cloneVal _ _ | .dropVal _ _ | .freeShallow _ =>
    exact heapBalanced_pushSingleDrop_leaf rfl rfl (fun _ => rfl) rfl
      hDNB (hDInOut rfl) (hDNoCOut rfl) hDNeRet hFreshIn hNoRetCons hPVal hCov hHB hPush
termination_by sizeOf e

/-! ### 6. `HeapBalanced` Preservation for `hoistDropList` and `hoistEarlyDropsExprWith` -/

mutual
  def branchesNoDrpRet : List (Int × CoreExpr) -> Bool
    | [] => true
    | (_, b) :: rest => noDrpRetInExpr b && branchesNoDrpRet rest

  def noDrpRetInExpr : CoreExpr -> Bool
    | .letVal v _ rhs body => !isDrpRetName v && noDrpRetInExpr rhs && noDrpRetInExpr body
    | .caseBool _ t f _ => noDrpRetInExpr t && noDrpRetInExpr f
    | .caseInt _ brs d _ => branchesNoDrpRet brs && noDrpRetInExpr d
    | _ => true
end

private theorem branchesNoDrpRet_get {brs : List (Int × CoreExpr)}
    (h : branchesNoDrpRet brs = true) :
    ∀ (i : Nat) (hi : i < brs.length), noDrpRetInExpr brs[i].2 = true := by
  induction brs with
  | nil => intro i hi; cases hi
  | cons kv rest ih =>
    rcases kv with ⟨_, b⟩
    simp only [branchesNoDrpRet, Bool.and_eq_true] at h
    intro i hi
    cases i with
    | zero => exact h.1
    | succ j => exact ih h.2 j (Nat.lt_of_succ_lt_succ hi)

mutual
  private theorem branchesNoDrpRet_binds_false {brs : List (Int × CoreExpr)} {x : String}
      (hNo : branchesNoDrpRet brs = true) (hIs : isDrpRetName x = true) :
      branchesBindAny [x] brs = false := by
    cases brs with
    | nil => rfl
    | cons kv rest =>
      rcases kv with ⟨_, b⟩
      simp only [branchesNoDrpRet, Bool.and_eq_true] at hNo
      simp only [branchesBindAny, noDrpRetInExpr_binds_false hNo.1 hIs,
                 branchesNoDrpRet_binds_false hNo.2 hIs, Bool.or_self]

  private theorem noDrpRetInExpr_binds_false {e : CoreExpr} {x : String}
      (hNo : noDrpRetInExpr e = true) (hIs : isDrpRetName x = true) :
      exprBindsAny [x] e = false := by
    cases e with
    | letVal v _ rhs body =>
      simp only [noDrpRetInExpr, Bool.and_eq_true, Bool.not_eq_true'] at hNo
      have hNe : v ≠ x := fun hEq => by subst hEq; rw [hIs] at hNo; exact absurd hNo.1.1 (by decide)
      simp only [exprBindsAny, List.contains_cons, List.contains_nil,
                 beq_false_of_ne hNe, noDrpRetInExpr_binds_false hNo.1.2 hIs,
                 noDrpRetInExpr_binds_false hNo.2 hIs, Bool.or_self]
    | caseBool _ t f _ =>
      simp only [noDrpRetInExpr, Bool.and_eq_true] at hNo
      simp only [exprBindsAny, noDrpRetInExpr_binds_false hNo.1 hIs,
                 noDrpRetInExpr_binds_false hNo.2 hIs, Bool.or_self]
    | caseInt _ brs d _ =>
      simp only [noDrpRetInExpr, Bool.and_eq_true] at hNo
      simp only [exprBindsAny, branchesNoDrpRet_binds_false hNo.1 hIs,
                 noDrpRetInExpr_binds_false hNo.2 hIs, Bool.or_self]
    | _ => rfl
end

/-- Strip any phantom `_drp_*_r` entries from `S.consumed` while preserving `S.slots` verbatim. -/
def stripDrpRet (S : SlotState) : SlotState :=
  { S with consumed := S.consumed.filter (fun cp => !isDrpRetName cp.1) }

theorem stripDrpRet_eq_self {S : SlotState} (h : noDrpRetInState S) : stripDrpRet S = S := by
  cases S with
  | mk sl co =>
    unfold stripDrpRet; dsimp only; congr 1
    refine List.filter_eq_self.mpr (fun cp hcp => ?_)
    have h1 := h.2 cp hcp; unfold notDrpRetName at h1; simp [h1]

theorem stripDrpRet_noDrpRetInState {S : SlotState}
    (hSl : ∀ c ∈ S.slots, notDrpRetName c.slotName ∧ notDrpRetName c.rootOwner) :
    noDrpRetInState (stripDrpRet S) := by
  refine ⟨hSl, fun cp hcp => ?_⟩
  have hF := (List.mem_filter.mp hcp).2
  simp only [Bool.not_eq_true'] at hF
  exact hF

private theorem stripDrpRet_bindSlotProv (prog : CoreProgram) (S : SlotState) (name : String)
    (ty : Ty) (P : SlotProv) :
    stripDrpRet (bindSlotProv prog S name ty P) = bindSlotProv prog (stripDrpRet S) name ty P := by
  cases S with
  | mk sl co =>
    unfold stripDrpRet bindSlotProv
    cases ty.isBorrow <;> cases tyCanCarryBorrowCore prog ty <;> rfl

private theorem stripDrpRet_exitLetSlotState (prog : CoreProgram) (name : String) (ty : Ty) (S : SlotState) :
    stripDrpRet (exitLetSlotState prog name ty S) = exitLetSlotState prog name ty (stripDrpRet S) := by
  cases S with
  | mk sl co =>
    unfold stripDrpRet exitLetSlotState
    cases ty.isBorrow <;> cases tyCanCarryBorrowCore prog ty <;> rfl

private theorem stripDrpRet_consumed_sub (S : SlotState) :
    ∀ cp ∈ (stripDrpRet S).consumed, cp ∈ S.consumed :=
  fun _ h => (List.mem_filter.mp h).1

private theorem stripDrpRet_slotStateValidJoin {S Sout Si : SlotState}
    (hJ : slotStateValidJoin S Sout Si) :
    slotStateValidJoin (stripDrpRet S) (stripDrpRet Sout) (stripDrpRet Si) := by
  refine ⟨by simpa [stripDrpRet] using hJ.1, by simpa [stripDrpRet] using hJ.2.1, ?_⟩
  intro cp hcp
  rcases List.mem_filter.mp hcp with ⟨hIn, hPred⟩
  exact List.mem_filter.mpr ⟨hJ.2.2 cp hIn, hPred⟩

private theorem stripDrpRet_heapConsumeAtom {prog : CoreProgram} {H H' : List String} {S : SlotState} {a : Atom}
    (h : HeapConsumeAtom prog H S a H') : HeapConsumeAtom prog H (stripDrpRet S) a H' := by
  refine ⟨?_, ?_, ?_⟩
  · cases a with
    | var vn _ => intro c hc hN; exact slotIsValid_consumed_anti (stripDrpRet_consumed_sub S) (h.1 c hc hN)
    | _ => trivial
  · intro o p cc hm; exact slotIsValid_consumed_anti (stripDrpRet_consumed_sub S) (h.2.1 o p cc hm)
  · cases a with
    | var vn vt =>
      have h3 := h.2.2; dsimp only at h3 ⊢
      cases hND : prog.needsDrop vt with
      | true =>
        simp only [hND, ↓reduceIte] at h3 ⊢
        exact ⟨h3.1, fun p hp => h3.2.1 p (stripDrpRet_consumed_sub S _ hp), h3.2.2⟩
      | false =>
        simp only [hND, Bool.false_eq_true, ↓reduceIte] at h3 ⊢
        exact h3
    | _ => exact h.2.2

private theorem stripDrpRet_heapConsumeAtoms {prog : CoreProgram} {H H' : List String} {S : SlotState}
    {args : List Atom} (h : HeapConsumeAtoms prog H S args H') :
    HeapConsumeAtoms prog H (stripDrpRet S) args H' := by
  refine ⟨?_, fun a ha hND o p cc hm => slotIsValid_consumed_anti (stripDrpRet_consumed_sub S) (h.2 a ha hND o p cc hm)⟩
  have hSeq := h.1
  clear h
  induction hSeq with
  | nil => exact .nil
  | cons hA _ ih => exact .cons (stripDrpRet_heapConsumeAtom hA) ih

private theorem stripDrpRet_heapReadAtom {prog : CoreProgram} {H : List String} {S : SlotState} {a : Atom}
    (h : HeapReadAtom prog H S a) : HeapReadAtom prog H (stripDrpRet S) a := by
  refine ⟨?_, h.2⟩
  cases a with
  | var _ _ => intro c hc hN; exact slotIsValid_consumed_anti (stripDrpRet_consumed_sub S) (h.1 c hc hN)
  | _ => trivial

private theorem stripDrpRet_heapReadProjField {prog : CoreProgram} {H : List String} {S : SlotState}
    {a : Atom} {step : FieldStep} (h : HeapReadProjField prog H S a step) :
    HeapReadProjField prog H (stripDrpRet S) a step :=
  ⟨stripDrpRet_heapReadAtom h.1, fun o bp cc hm cp hcp => h.2 o bp cc hm cp (stripDrpRet_consumed_sub S _ hcp)⟩

private theorem stripDrpRet_heapReadWholeAtom {prog : CoreProgram} {H : List String} {S : SlotState} {a : Atom}
    (h : HeapReadWholeAtom prog H S a) : HeapReadWholeAtom prog H (stripDrpRet S) a := by
  refine ⟨?_, fun o p cc hm => slotIsValid_consumed_anti (stripDrpRet_consumed_sub S) (h.2.1 o p cc hm), ?_⟩
  · cases a with
    | var _ _ => intro c hc hN; exact slotIsValid_consumed_anti (stripDrpRet_consumed_sub S) (h.1 c hc hN)
    | _ => trivial
  · cases a with
    | var vn vt => intro hND; exact ⟨(h.2.2 hND).1, fun p hp => (h.2.2 hND).2 p (stripDrpRet_consumed_sub S _ hp)⟩
    | _ => trivial

private theorem stripDrpRet_heapConsumeSlotOrOwned {H H' : List String} {S S' : SlotState} {a : Atom}
    (hSl : ∀ c ∈ S.slots, notDrpRetName c.slotName ∧ notDrpRetName c.rootOwner)
    (h : HeapConsumeSlotOrOwned H S a H' S') :
    HeapConsumeSlotOrOwned H (stripDrpRet S) a H' (stripDrpRet S') := by
  cases a with
  | var vn vt =>
    rcases h with ⟨hNB, hIn, hNoC, hH', hS'⟩ | ⟨hB, hNIn, c, hcIn, hcName, hcCan, hcVal, hcUniq, hH', hS'⟩
    · exact Or.inl ⟨hNB, hIn, fun p hp => hNoC p (stripDrpRet_consumed_sub S _ hp), hH', congrArg stripDrpRet hS'⟩
    · refine Or.inr ⟨hB, hNIn, c, hcIn, hcName, hcCan,
        slotIsValid_consumed_anti (stripDrpRet_consumed_sub S) hcVal, hcUniq, hH', ?_⟩
      subst hS'
      have hRootOk : (!isDrpRetName c.rootOwner) = true := by
        have hr := (hSl c hcIn).2; unfold notDrpRetName at hr; simp [hr]
      cases S with
      | mk sl co =>
        unfold stripDrpRet; simp [hRootOk]
  | _ => exact ⟨h.1, congrArg stripDrpRet h.2⟩

/-- Stripping phantom `_drp_*_r` entries from `consumed` preserves `HeapBalanced` on any expression
    that binds no `_drp_*_r` names and has no diverging `let` RHSs. -/
theorem heapBalanced_strip_drpRet_consumed {prog : CoreProgram} {H H1 : List String} {S S1 : SlotState}
    {e : CoreExpr} {P : SlotProv}
    (hNoDiv : noDivergingLetRhs e = true)
    (hNoDrpE : noDrpRetInExpr e = true)
    (hNoDrpH : noDrpRetInH H)
    (hNoDrpSl : ∀ c ∈ S.slots, notDrpRetName c.slotName ∧ notDrpRetName c.rootOwner)
    (hHB : HeapBalanced prog H S e H1 S1 P) :
    HeapBalanced prog H (stripDrpRet S) e H1 (stripDrpRet S1) P := by
  induction hHB with
  | atom hC => exact .atom (stripDrpRet_heapConsumeAtom hC)
  | stringLit => exact .stringLit
  | unary hC => exact .unary (stripDrpRet_heapConsumeAtom hC)
  | binary hC => exact .binary (stripDrpRet_heapConsumeAtoms hC)
  | callDirect hC => exact .callDirect (stripDrpRet_heapConsumeAtoms hC)
  | callForeign hC => exact .callForeign (stripDrpRet_heapConsumeAtoms hC)
  | primCall hC => exact .primCall (stripDrpRet_heapConsumeAtoms hC)
  | makeClosure hC => exact .makeClosure (stripDrpRet_heapConsumeAtoms hC)
  | callClosure hC hRW hPV =>
    exact .callClosure (stripDrpRet_heapConsumeAtoms hC) (stripDrpRet_heapReadWholeAtom hRW)
      (fun o p cc hm => slotIsValid_consumed_anti (stripDrpRet_consumed_sub _) (hPV o p cc hm))
  | makeTuple hC => exact .makeTuple (stripDrpRet_heapConsumeAtoms hC)
  | tupleProj hRP => exact .tupleProj (stripDrpRet_heapReadProjField hRP)
  | makeRecord hC => exact .makeRecord (stripDrpRet_heapConsumeAtoms hC)
  | recordProj hRP => exact .recordProj (stripDrpRet_heapReadProjField hRP)
  | recordSetInPlace hRS =>
    rename_i H0 H1 S0 t mn idx v ty
    refine .recordSetInPlace ⟨?_, ?_⟩
    · cases t with
      | var _ _ => intro c hc hN; exact slotIsValid_consumed_anti (stripDrpRet_consumed_sub _) (hRS.1 c hc hN)
      | _ => trivial
    · cases t with
      | var vn vt =>
        rcases hRS.2 with ⟨hTy, hND, hIn, hFld, hCv, hPv⟩
        refine ⟨hTy, hND, hIn, ?_, stripDrpRet_heapConsumeAtom hCv,
          fun hV o p cc hm => slotIsValid_consumed_anti (stripDrpRet_consumed_sub _) (hPv hV o p cc hm)⟩
        split at hFld
        · rename_i hRF; simp only [hRF, ↓reduceIte]
          have hVnOk : (!isDrpRetName vn) = true := by
            have h1 := hNoDrpH vn hIn; unfold notDrpRetName at h1; simp [h1]
          exact ⟨List.mem_filter.mpr ⟨hFld.1, hVnOk⟩,
            fun p hp => hFld.2 p (stripDrpRet_consumed_sub _ _ hp)⟩
        · rename_i hRF; simp only [hRF]
          exact fun p hp => hFld p (stripDrpRet_consumed_sub _ _ hp)
      | _ => exact hRS.2
  | makeCtor hC => exact .makeCtor (stripDrpRet_heapConsumeAtoms hC)
  | ctorTag hR => exact .ctorTag (stripDrpRet_heapReadAtom hR)
  | ctorProj hRP => exact .ctorProj (stripDrpRet_heapReadProjField hRP)
  | makeArray hC => exact .makeArray (stripDrpRet_heapConsumeAtoms hC)
  | arraySet hC hRi hPV =>
    exact .arraySet (stripDrpRet_heapConsumeAtoms hC) (stripDrpRet_heapReadAtom hRi)
      (fun o p cc hm => slotIsValid_consumed_anti (stripDrpRet_consumed_sub _) (hPV o p cc hm))
  | arraySwap hC hRi hRj hPVi hPVj =>
    exact .arraySwap (stripDrpRet_heapConsumeAtom hC) (stripDrpRet_heapReadAtom hRi) (stripDrpRet_heapReadAtom hRj)
      (fun o p cc hm => slotIsValid_consumed_anti (stripDrpRet_consumed_sub _) (hPVi o p cc hm))
      (fun o p cc hm => slotIsValid_consumed_anti (stripDrpRet_consumed_sub _) (hPVj o p cc hm))
  | borrowVal hRW => exact .borrowVal (stripDrpRet_heapReadWholeAtom hRW)
  | takeOwned hC => exact .takeOwned (stripDrpRet_heapConsumeSlotOrOwned hNoDrpSl hC)
  | cloneVal hRW => exact .cloneVal (stripDrpRet_heapReadWholeAtom hRW)
  | dropVal hC => exact .dropVal (stripDrpRet_heapConsumeSlotOrOwned hNoDrpSl hC)
  | freeShallow hU => exact .freeShallow hU
  | trap C' => exact .trap (C'.filter (fun cp => !isDrpRetName cp.1))
  | @letVal H0 Hmid H2 S0 Smid S2 P1 P2 v vty rhs body hR hFreshV hBor hBody ihR ihB =>
    simp only [noDivergingLetRhs, Bool.and_eq_true, Bool.not_eq_true'] at hNoDiv
    simp only [noDrpRetInExpr, Bool.and_eq_true, Bool.not_eq_true'] at hNoDrpE
    have hR' := ihR hNoDiv.1.2 hNoDrpE.1.2 hNoDrpH hNoDrpSl
    have hNoDrpMid : noDrpRetInH Hmid := by
      intro x hx
      cases hIs : isDrpRetName x with
      | false => exact hIs
      | true =>
        have hIn0 := heapBalanced_mem_in_of_mem_out hNoDiv.1.2 hNoDiv.1.1
          (noDrpRetInExpr_binds_false hNoDrpE.1.2 hIs) hR hx
        have h0 := hNoDrpH x hIn0; unfold notDrpRetName at h0; rw [hIs] at h0; cases h0
    have hNoDrpHb : noDrpRetInH (if prog.needsDrop vty then v :: Hmid else Hmid) := by
      intro x hx
      split at hx
      · rcases List.mem_cons.mp hx with rfl | hT
        · exact hNoDrpE.1.1
        · exact hNoDrpMid x hT
      · exact hNoDrpMid x hx
    have hSl : Smid.slots = S0.slots := heapBalanced_slots_eq hR
    have hP1NoDrp : ∀ o p cc, (o, p, cc) ∈ P1.origins → notDrpRetName o := by
      intro o p cc hm
      cases hIs : isDrpRetName o with
      | false => exact hIs
      | true =>
        have hNotH0 : o ∉ H0 := fun hi => by
          have h0 := hNoDrpH o hi; unfold notDrpRetName at h0; rw [hIs] at h0; cases h0
        have hNotS0 : ∀ c ∈ S0.slots, c.rootOwner ≠ o := fun c hc hEq => by
          have h0 := (hNoDrpSl c hc).2; rw [hEq] at h0; unfold notDrpRetName at h0; rw [hIs] at h0; cases h0
        exact absurd rfl (heapBalanced_origins_fresh hNoDiv.1.2 hNotH0 hNotS0
          (noDrpRetInExpr_binds_false hNoDrpE.1.2 hIs) hR o p cc hm)
    have hNoDrpSb : ∀ c ∈ (bindSlotProv prog Smid v vty P1).slots,
        notDrpRetName c.slotName ∧ notDrpRetName c.rootOwner := by
      intro c hc
      unfold bindSlotProv at hc
      split at hc
      · rcases List.mem_append.mp hc with hNew | hOld
        · rcases List.mem_map.mp hNew with ⟨⟨o, p, cc⟩, hInN, rfl⟩
          rcases (normalizeProv_origins_mem' _ o p).mp ⟨cc, hInN⟩ with ⟨c', hc'⟩
          exact ⟨hNoDrpE.1.1, hP1NoDrp o p c' hc'⟩
        · exact hNoDrpSl c (hSl ▸ hOld)
      · split at hc
        · rcases List.mem_append.mp hc with hNew | hOld
          · rcases List.mem_map.mp hNew with ⟨⟨o, p, cc⟩, hInN, rfl⟩
            rcases (normalizeProv_origins_mem' _ o p).mp ⟨cc, hInN⟩ with ⟨c', hc'⟩
            exact ⟨hNoDrpE.1.1, hP1NoDrp o p c' hc'⟩
          · exact hNoDrpSl c (hSl ▸ hOld)
        · exact hNoDrpSl c (hSl ▸ hc)
    have hBody' := ihB hNoDiv.2 hNoDrpE.2 hNoDrpHb hNoDrpSb
    rw [stripDrpRet_bindSlotProv] at hBody'
    rw [stripDrpRet_exitLetSlotState]
    have hFreshV' : (prog.needsDrop vty = true ∨ tyCanCarryBorrowCore prog vty = true) →
        freshBinderForState Hmid (stripDrpRet Smid) v := fun hC =>
      let ⟨h1, h2, h3⟩ := hFreshV hC
      ⟨h1, h2, fun cp hcp => h3 cp (stripDrpRet_consumed_sub Smid cp hcp)⟩
    exact .letVal hR' hFreshV' hBor hBody'
  | caseBool hRd hPv hT hF hJT hJF hNC hNBp hNm hST hSF hOr ihT ihF =>
    simp only [noDivergingLetRhs, Bool.and_eq_true] at hNoDiv
    simp only [noDrpRetInExpr, Bool.and_eq_true] at hNoDrpE
    exact .caseBool (stripDrpRet_heapReadAtom hRd)
      (fun o p cc hm => slotIsValid_consumed_anti (stripDrpRet_consumed_sub _) (hPv o p cc hm))
      (ihT hNoDiv.1 hNoDrpE.1 hNoDrpH hNoDrpSl)
      (ihF hNoDiv.2 hNoDrpE.2 hNoDrpH hNoDrpSl)
      (stripDrpRet_slotStateValidJoin hJT)
      (stripDrpRet_slotStateValidJoin hJF)
      hNC hNBp hNm hST hSF hOr
  | caseInt brInfos hRd hPv hLen hBrs hJBs hDef hJD hSD hOr hNC hNBp hNm ihBrs ihDef =>
    simp only [noDivergingLetRhs, Bool.and_eq_true] at hNoDiv
    simp only [noDrpRetInExpr, Bool.and_eq_true] at hNoDrpE
    let brInfos' := brInfos.map (fun sp => (stripDrpRet sp.1, sp.2))
    refine .caseInt brInfos' (stripDrpRet_heapReadAtom hRd)
      (fun o p cc hm => slotIsValid_consumed_anti (stripDrpRet_consumed_sub _) (hPv o p cc hm))
      (by simp [brInfos', hLen])
      (fun i h1 h2 => by
        have h2o : i < brInfos.length := by simpa [brInfos'] using h2
        simpa [brInfos'] using ihBrs i h1 h2o
          (branchesNoDivLetRhs_get hNoDiv.1 i h1) (branchesNoDrpRet_get hNoDrpE.1 i h1) hNoDrpH hNoDrpSl)
      (fun i h1 h2 => by
        have h2o : i < brInfos.length := by simpa [brInfos'] using h2
        simpa [brInfos'] using ⟨stripDrpRet_slotStateValidJoin (hJBs i h1 h2o).1, (hJBs i h1 h2o).2⟩)
      (ihDef hNoDiv.2 hNoDrpE.2 hNoDrpH hNoDrpSl)
      (stripDrpRet_slotStateValidJoin hJD) hSD ?_ hNC hNBp hNm
    intro o p cc hm
    rcases hOr o p cc hm with ⟨sp, hsp, c1, hc1⟩ | hDefO
    · exact Or.inl ⟨(stripDrpRet sp.1, sp.2), List.mem_map.mpr ⟨sp, hsp, rfl⟩, c1, hc1⟩
    · exact Or.inr hDefO

/-! #### Structural preservation of `exprDiverges` and `noDivergingLetRhs` through `pushSingleDrop` -/

theorem pushSingleDrop_exprDiverges_and_noDiv {prog : CoreProgram} {drpName d : String} {dty : Ty}
    {tainted : List String} {e e' : CoreExpr}
    (hNoDiv : noDivergingLetRhs e = true)
    (hPush : pushSingleDrop prog drpName d dty tainted e = some e') :
    exprDiverges e' = exprDiverges e ∧ noDivergingLetRhs e' = true := by
  match e with
  | .trap r ty =>
    unfold pushSingleDrop at hPush
    simp only [exprDiverges, ↓reduceIte, Option.some.injEq] at hPush
    subst hPush; exact ⟨rfl, rfl⟩
  | .letVal v vty rhs body =>
    cases hDiv : exprDiverges (.letVal v vty rhs body) with
    | true =>
      unfold pushSingleDrop at hPush
      simp only [hDiv, ↓reduceIte, Option.some.injEq] at hPush
      subst hPush; exact ⟨hDiv, hNoDiv⟩
    | false =>
      simp only [noDivergingLetRhs, Bool.and_eq_true, Bool.not_eq_true'] at hNoDiv
      simp only [exprDiverges] at hDiv
      by_cases hDL : ∃ target targetTy, vty = .unit ∧ rhs = .dropVal target targetTy
      · rcases hDL with ⟨target, targetTy, rfl, rfl⟩
        unfold pushSingleDrop at hPush
        simp only [exprDiverges, hDiv, Bool.false_eq_true, ↓reduceIte] at hPush
        split at hPush
        · cases hPush
        · split at hPush
          · cases hPush
          · split at hPush
            · rename_i body' hRec
              injection hPush with hEq; subst hEq
              have ⟨hD, hN⟩ := pushSingleDrop_exprDiverges_and_noDiv hNoDiv.2 hRec
              exact ⟨by simpa [exprDiverges] using hD.trans hDiv, by simp [noDivergingLetRhs, exprDiverges, hN]⟩
            · cases hPush
      · rw [pushSingleDrop_letVal_other' prog drpName d dty tainted v vty rhs body hDiv hDL] at hPush
        split at hPush
        · injection hPush with hEq; subst hEq
          exact ⟨by simp [exprDiverges, hDiv], by simp [noDivergingLetRhs, exprDiverges, hNoDiv]⟩
        · split at hPush
          · cases hPush
          · split at hPush
            · cases hPush
            · cases hRec : pushSingleDrop prog drpName d dty
                (if (exprUsesAny tainted rhs || exprBindsAny tainted rhs) && tyMayCarryBorrow prog vty then v :: tainted
                 else tainted) body with
              | none => dsimp only at hPush; rw [hRec] at hPush; cases hPush
              | some body' =>
                dsimp only at hPush; rw [hRec] at hPush
                injection hPush with hEq; subst hEq
                have ⟨hD, hN⟩ := pushSingleDrop_exprDiverges_and_noDiv hNoDiv.2 hRec
                exact ⟨by simpa [exprDiverges] using hD.trans hDiv, by simp [noDivergingLetRhs, hNoDiv.1.1, hNoDiv.1.2, hN]⟩
  | .caseBool s onT onF ty =>
    cases hDiv : exprDiverges (.caseBool s onT onF ty) with
    | true =>
      unfold pushSingleDrop at hPush
      simp only [hDiv, ↓reduceIte, Option.some.injEq] at hPush
      subst hPush; exact ⟨hDiv, hNoDiv⟩
    | false =>
      unfold pushSingleDrop at hPush
      simp only [hDiv, Bool.false_eq_true, ↓reduceIte] at hPush
      simp only [noDivergingLetRhs, Bool.and_eq_true] at hNoDiv
      split at hPush
      · injection hPush with hEq; subst hEq
        refine ⟨rfl, ?_⟩
        simp only [noDivergingLetRhs, hDiv, Bool.not_false, Bool.true_and, hNoDiv, Bool.and_self]
        rfl
      · split at hPush
        · injection hPush with hEq; subst hEq
          exact ⟨by show exprDiverges (.caseBool s onT onF ty) = false; exact hDiv,
            by simp [noDivergingLetRhs, exprDiverges, hNoDiv]⟩
        · dsimp only [bind, Option.bind] at hPush
          cases ht : pushSingleDrop prog drpName d dty tainted onT with
          | none => rw [ht] at hPush; cases hPush
          | some t' =>
            rw [ht] at hPush
            cases hf : pushSingleDrop prog drpName d dty tainted onF with
            | none => rw [hf] at hPush; cases hPush
            | some f' =>
              rw [hf] at hPush; injection hPush with hEq; subst hEq
              have ⟨hDt, hNt⟩ := pushSingleDrop_exprDiverges_and_noDiv hNoDiv.1 ht
              have ⟨hDf, hNf⟩ := pushSingleDrop_exprDiverges_and_noDiv hNoDiv.2 hf
              exact ⟨by simpa [exprDiverges, hDt, hDf] using hDiv, by simp [noDivergingLetRhs, hNt, hNf]⟩
  | .caseInt s brs defBr ty =>
    cases hDiv : exprDiverges (.caseInt s brs defBr ty) with
    | true =>
      unfold pushSingleDrop at hPush
      simp only [hDiv, ↓reduceIte, Option.some.injEq] at hPush
      subst hPush; exact ⟨hDiv, hNoDiv⟩
    | false =>
      unfold pushSingleDrop at hPush
      simp only [hDiv, Bool.false_eq_true, ↓reduceIte] at hPush
      simp only [noDivergingLetRhs, Bool.and_eq_true] at hNoDiv
      split at hPush
      · injection hPush with hEq; subst hEq
        refine ⟨rfl, ?_⟩
        simp only [noDivergingLetRhs, hDiv, Bool.not_false, Bool.true_and, hNoDiv, Bool.and_self]
        rfl
      · split at hPush
        · injection hPush with hEq; subst hEq
          exact ⟨by show exprDiverges (.caseInt s brs defBr ty) = false; exact hDiv,
            by simp [noDivergingLetRhs, exprDiverges, hNoDiv]⟩
        · dsimp only [bind, Option.bind] at hPush
          cases hbrs : pushDropBranches prog drpName d dty tainted brs with
          | none => rw [hbrs] at hPush; cases hPush
          | some brs' =>
            rw [hbrs] at hPush
            cases hdef : pushSingleDrop prog drpName d dty tainted defBr with
            | none => rw [hdef] at hPush; cases hPush
            | some defBr' =>
              rw [hdef] at hPush; injection hPush with hEq; subst hEq
              rcases pushDropBranches_len hbrs with ⟨hLen', hGet'⟩
              have hEach : ∀ (i : Nat) (h1 : i < brs.length) (h2 : i < brs'.length),
                  exprDiverges brs'[i].2 = exprDiverges brs[i].2 ∧ noDivergingLetRhs brs'[i].2 = true := by
                intro i h1 h2
                have _ : sizeOf brs[i].2 < 1 + sizeOf s + sizeOf brs + sizeOf defBr + sizeOf ty := by
                  have hLt := sizeOf_branch_lt (s := s) (defBr := defBr) (ty := ty) h1
                  simp only [CoreExpr.caseInt.sizeOf_spec] at hLt
                  omega
                exact pushSingleDrop_exprDiverges_and_noDiv (branchesNoDivLetRhs_get hNoDiv.1 i h1) (hGet' i h1 h2)
              have hBrsDiv : branchesDiverge brs' = branchesDiverge brs := by
                have hAux : ∀ (xs ys : List (Int × CoreExpr)),
                    ys.length = xs.length →
                    (∀ i (h1 : i < xs.length) (h2 : i < ys.length), exprDiverges ys[i].2 = exprDiverges xs[i].2) →
                    branchesDiverge ys = branchesDiverge xs := by
                  intro xs
                  induction xs with
                  | nil =>
                    intro ys hL _; cases ys with | nil => rfl | cons _ _ => simp at hL
                  | cons xh xt ih =>
                    intro ys hL hG
                    cases ys with
                    | nil => simp at hL
                    | cons yh yt =>
                      rcases xh with ⟨_, xe⟩; rcases yh with ⟨_, ye⟩
                      have h0 : exprDiverges ye = exprDiverges xe :=
                        hG 0 (Nat.zero_lt_succ _) (Nat.zero_lt_succ _)
                      simp only [branchesDiverge, h0,
                        ih yt (Nat.succ.inj hL) (fun i h1 h2 => hG (i + 1) (Nat.succ_lt_succ h1) (Nat.succ_lt_succ h2))]
                exact hAux brs brs' hLen' (fun i h1 h2 => (hEach i h1 h2).1)
              have hBrsNoDiv : branchesNoDivLetRhs brs' = true := by
                have hAux : ∀ (ys : List (Int × CoreExpr)),
                    (∀ i (h2 : i < ys.length), noDivergingLetRhs ys[i].2 = true) →
                    branchesNoDivLetRhs ys = true := by
                  intro ys
                  induction ys with
                  | nil => intro _; rfl
                  | cons yh yt ih =>
                    intro hG
                    rcases yh with ⟨_, ye⟩
                    have h0 : noDivergingLetRhs ye = true := hG 0 (Nat.zero_lt_succ _)
                    simp only [branchesNoDivLetRhs, h0,
                      ih (fun i h2 => hG (i + 1) (Nat.succ_lt_succ h2)), Bool.and_self]
                exact hAux brs' (fun i h2 => (hEach i (hLen' ▸ h2) h2).2)
              have ⟨hDd, hNd⟩ := pushSingleDrop_exprDiverges_and_noDiv hNoDiv.2 hdef
              exact ⟨by simpa [exprDiverges, hBrsDiv, hDd] using hDiv, by simp [noDivergingLetRhs, hBrsNoDiv, hNd]⟩
  | .atom _ | .stringLit _ | .unary _ _ _ | .binary _ _ _ _
  | .callDirect _ _ _ | .callForeign _ _ _ | .primCall _ _ _
  | .makeClosure _ _ _ | .callClosure _ _ _
  | .makeTuple _ _ | .tupleProj _ _ _
  | .makeRecord _ _ _ | .recordProj _ _ _ _ | .recordSetInPlace _ _ _ _ _
  | .makeCtor _ _ _ _ | .ctorTag _ _ | .ctorProj _ _ _ _ _
  | .makeArray _ _ | .arraySet _ _ _ _ | .arraySwap _ _ _ _
  | .borrowVal _ _ | .takeOwned _ _ | .cloneVal _ _ | .dropVal _ _ | .freeShallow _ =>
    unfold pushSingleDrop at hPush
    simp only [exprDiverges, Bool.false_eq_true, ↓reduceIte] at hPush
    split at hPush
    · injection hPush with hEq; subst hEq
      exact ⟨rfl, by simp [noDivergingLetRhs, exprDiverges]⟩
    · injection hPush with hEq; subst hEq
      exact ⟨rfl, by simp [noDivergingLetRhs, exprDiverges]⟩
termination_by sizeOf e

/-! #### `DropListValid`, `extractDropTail` inversion, `rebuildDropTail`, and `hoistDropList` -/

inductive DropListValid (retName : String) (S : SlotState) :
    List String → List (String × String × Ty) → List String → Prop where
  | nil {H} : DropListValid retName S H [] H
  | cons {H H_end drpName d dty rest} :
      dty.isBorrow = false →
      d ≠ retName →
      drpName ≠ retName →
      isDrpPrefix drpName = true →
      endsWithDrpRet drpName = false →
      d ∈ H →
      noConsumedFields S d →
      DropListValid retName S (H.filter (· != d)) rest H_end →
      DropListValid retName S H ((drpName, d, dty) :: rest) H_end

private theorem dropListValid_subset {retName : String} {S : SlotState} {H H_end : List String}
    {drops : List (String × String × Ty)} (h : DropListValid retName S H drops H_end) :
    ∀ x ∈ H_end, x ∈ H := by
  induction h with
  | nil => intro _ hx; exact hx
  | cons _ _ _ _ _ _ _ _ ih =>
    intro x hx; exact (List.mem_filter.mp (ih x hx)).1

private theorem dropListValid_not_dropped_mem {retName : String} {S : SlotState} {H H_end : List String}
    {drops : List (String × String × Ty)} {d : String}
    (h : DropListValid retName S (H.filter (· != d)) drops H_end) :
    ∀ t ∈ drops, t.2.1 ≠ d := by
  generalize hHf : H.filter (· != d) = Hf at h
  induction h generalizing H with
  | nil => intro _ hm; cases hm
  | @cons _ _ drpName d' dty' rest _ _ _ _ _ hIn _ _ ih =>
    subst hHf
    intro t hm
    rcases List.mem_cons.mp hm with rfl | hT
    · exact bne_iff_ne.mp (List.mem_filter.mp hIn).2
    · exact ih (list_filter_comm' H (· != d') (· != d)) t hT

private theorem dropListValid_filter_comm {retName : String} {S : SlotState} {H H_end : List String}
    {drops : List (String × String × Ty)} {x : String}
    (hNe : ∀ t ∈ drops, t.2.1 ≠ x)
    (h : DropListValid retName S H drops H_end) :
    DropListValid retName S (H.filter (· != x)) drops (H_end.filter (· != x)) := by
  induction h with
  | nil => exact .nil
  | @cons Hcur _ drpName d dty rest hNB hDNe hDrpNe hPfx hEnd hIn hNoC _ ih =>
    have hDx : d ≠ x := hNe _ (List.Mem.head _)
    have hInF : d ∈ Hcur.filter (· != x) := List.mem_filter.mpr ⟨hIn, bne_iff_ne.mpr hDx⟩
    have hRestF := ih (fun t ht => hNe t (List.Mem.tail _ ht))
    rw [list_filter_comm' Hcur (· != d) (· != x)] at hRestF
    exact .cons hNB hDNe hDrpNe hPfx hEnd hInF hNoC hRestF

private theorem dropListValid_unfilter {retName : String} {S : SlotState} {H H_end : List String}
    {drops : List (String × String × Ty)} {d : String}
    (hDIn : d ∈ H)
    (h : DropListValid retName S (H.filter (· != d)) drops H_end) :
    ∃ H_mid, d ∈ H_mid ∧ H_mid.filter (· != d) = H_end ∧ DropListValid retName S H drops H_mid := by
  generalize hHf : H.filter (· != d) = Hf at h
  induction h generalizing H with
  | nil => exact ⟨H, hDIn, hHf, .nil⟩
  | @cons _ H_end drpName d' dty' rest hNB hDNe hDrpNe hPfx hEnd hIn hNoC hRest ih =>
    subst hHf
    have hInH : d' ∈ H := (List.mem_filter.mp hIn).1
    have hD'NeD : d' ≠ d := bne_iff_ne.mp (List.mem_filter.mp hIn).2
    have hDInF : d ∈ H.filter (· != d') := List.mem_filter.mpr ⟨hDIn, bne_iff_ne.mpr hD'NeD.symm⟩
    rcases ih hDInF (list_filter_comm' H (· != d') (· != d)) with ⟨H_mid, hDMid, hMidEq, hRestM⟩
    exact ⟨H_mid, hDMid, hMidEq, .cons hNB hDNe hDrpNe hPfx hEnd hInH hNoC hRestM⟩

private theorem dropListValid_cons_ret {retName : String} {S : SlotState} {H H_end : List String}
    {drops : List (String × String × Ty)}
    (h : DropListValid retName S (retName :: H) drops H_end) :
    ∃ H_end', H_end = retName :: H_end' ∧ DropListValid retName S H drops H_end' := by
  generalize hHc : retName :: H = Hc at h
  induction h generalizing H with
  | nil => exact ⟨H, hHc.symm, .nil⟩
  | @cons _ H_end drpName d dty rest hNB hDNe hDrpNe hPfx hEnd hIn hNoC hRest ih =>
    subst hHc
    have hInH : d ∈ H := by
      rcases List.mem_cons.mp hIn with hEq | hT
      · exact absurd hEq hDNe
      · exact hT
    have hStep : (retName :: H).filter (· != d) = retName :: (H.filter (· != d)) := by
      simp [bne_iff_ne.mpr hDNe.symm]
    rcases ih hStep.symm with ⟨H_end', hEq, hRest'⟩
    exact ⟨H_end', hEq, .cons hNB hDNe hDrpNe hPfx hEnd hInH hNoC hRest'⟩

private theorem dropListValid_add_cons_ret {retName : String} {S : SlotState} {H H_end : List String}
    {drops : List (String × String × Ty)}
    (h : DropListValid retName S H drops H_end) :
    DropListValid retName S (retName :: H) drops (retName :: H_end) := by
  induction h with
  | nil => exact .nil
  | @cons Hcur H_end drpName d dty rest hNB hDNe hDrpNe hPfx hEnd hIn hNoC _ ih =>
    have hStep : (retName :: Hcur).filter (· != d) = retName :: (Hcur.filter (· != d)) := by
      simp [bne_iff_ne.mpr hDNe.symm]
    refine .cons hNB hDNe hDrpNe hPfx hEnd (List.Mem.tail _ hIn) hNoC ?_
    rwa [hStep]

mutual
  private theorem ty_beqList_eq' : ∀ (xs ys : List Ty), Ty.beqList xs ys = true → xs = ys
    | [], [], _ => rfl
    | a :: as, b :: bs, h => by
      simp only [Ty.beqList, Bool.and_eq_true] at h
      rw [ty_beq_eq' a b h.1, ty_beqList_eq' as bs h.2]
    | [], _ :: _, h | _ :: _, [], h => by cases h

  private theorem ty_beq_eq' (a b : Ty) (h : Ty.beq a b = true) : a = b := by
    unfold Ty.beq at h
    split at h <;> first
      | rfl
      | cases h
      | (congr 1; exact ty_beq_eq' _ _ h)
      | (simp only [Bool.and_eq_true] at h; congr 1; exact ty_beq_eq' _ _ h.1; exact ty_beq_eq' _ _ h.2)
      | (congr 1; exact beq_iff_eq.mp h)
      | (congr 1; exact ty_beqList_eq' _ _ h)
      | (simp only [Bool.and_eq_true] at h; congr 1; exact ty_beqList_eq' _ _ h.1; exact ty_beq_eq' _ _ h.2)
end

private theorem ty_eq_of_beq' (a b : Ty) (h : (a == b) = true) : a = b :=
  ty_beq_eq' a b h

private theorem heapBalanced_extractDropTail_inv {prog : CoreProgram}
    {H_in H_out : List String} {S_in S_out : SlotState}
    {e : CoreExpr} {P_out : SlotProv}
    {retName : String} {retTy : Ty} {drops : List (String × String × Ty)}
    (hExt : extractDropTail retName retTy e = some drops)
    (hHB : HeapBalanced prog H_in S_in e H_out S_out P_out) :
    ∃ H_after, S_out = S_in ∧
      DropListValid retName S_in H_in drops H_after ∧
      HeapBalanced prog H_after S_in (.atom (.var retName retTy)) H_out S_in P_out := by
  induction drops generalizing H_in S_in e with
  | nil =>
    cases e with
    | atom a =>
      cases a with
      | var v vty =>
        unfold extractDropTail at hExt
        split at hExt
        · rename_i hEqs
          simp only [Bool.and_eq_true] at hEqs
          have hv : v = retName := beq_iff_eq.mp hEqs.1
          have ht : vty = retTy := ty_eq_of_beq' _ _ hEqs.2
          subst hv; subst ht
          have hSl : S_out = S_in := by cases hHB; rfl
          subst hSl
          exact ⟨H_in, rfl, .nil, hHB⟩
        · cases hExt
      | _ => unfold extractDropTail at hExt; cases hExt
    | letVal drpName vty rhs rest =>
      cases vty with
      | unit =>
        cases rhs with
        | dropVal target dty' =>
          cases target with
          | var d dty =>
            unfold extractDropTail at hExt
            split at hExt
            · cases hM : extractDropTail retName retTy rest with
              | none => rw [hM] at hExt; cases hExt
              | some more => rw [hM] at hExt; cases hExt
            · cases hExt
          | _ => unfold extractDropTail at hExt; cases hExt
        | _ => unfold extractDropTail at hExt; cases hExt
      | _ => unfold extractDropTail at hExt; cases hExt
    | _ => unfold extractDropTail at hExt; cases hExt
  | cons hd rest ih =>
    rcases hd with ⟨drpName, d, dty⟩
    cases e with
    | atom a =>
      cases a with
      | var _ _ => unfold extractDropTail at hExt; split at hExt <;> cases hExt
      | _ => unfold extractDropTail at hExt; cases hExt
    | letVal v vty rhs body =>
      cases vty with
      | unit =>
        cases rhs with
        | dropVal target dty' =>
          cases target with
          | var d0 dty0 =>
            unfold extractDropTail at hExt
            split at hExt
            · rename_i hCond
              cases hM : extractDropTail retName retTy body with
              | none => rw [hM] at hExt; cases hExt
              | some more =>
                rw [hM] at hExt; injection hExt with hEq
                injection hEq with hHd hTl
                injection hHd with h1 h2; injection h2 with h3 h4
                subst h1; subst h3; subst h4; subst hTl
                simp only [Bool.and_eq_true, Bool.not_eq_true', bne_iff_ne] at hCond
                rcases hCond with ⟨⟨⟨⟨⟨hTyBeq, hNB⟩, hDNe⟩, hDrpNe⟩, hPfx⟩, hEnd⟩
                have hTyEq : dty0 = dty' := ty_eq_of_beq' _ _ hTyBeq
                subst hTyEq
                cases hHB with
                | @letVal _ Hmid _ _ Smid S2 P1 _ _ _ _ _ hR _ _ hBody =>
                  cases hR with
                  | dropVal hDrop =>
                    rcases hDrop with ⟨_, hDIn, hDNoC, hHmid, hSmid⟩ | ⟨hB, _⟩
                    · subst hHmid; subst hSmid
                      have hUnit : prog.needsDrop .unit = false := rfl
                      have hUnitC : tyCanCarryBorrowCore prog .unit = false := rfl
                      simp only [hUnit, Bool.false_eq_true, ↓reduceIte, bindSlotProv, Ty.isBorrow, hUnitC] at hBody
                      rcases ih hM hBody with ⟨H_after, hS2, hDL, hAtom⟩
                      have hExit : exitLetSlotState prog v .unit S2 = Smid := by
                        rw [hS2]
                      exact ⟨H_after, hExit, .cons hNB hDNe hDrpNe hPfx hEnd hDIn hDNoC hDL, hAtom⟩
                    · rw [hNB] at hB; cases hB
            · cases hExt
          | _ => unfold extractDropTail at hExt; cases hExt
        | _ => unfold extractDropTail at hExt; cases hExt
      | _ => unfold extractDropTail at hExt; cases hExt
    | _ => unfold extractDropTail at hExt; cases hExt

private theorem heapBalanced_rebuildDropTail {prog : CoreProgram}
    {H_in H_after H_out : List String} {S_in : SlotState} {P_out : SlotProv}
    {retName : String} {retTy : Ty} {rem : List (String × String × Ty)}
    (hDL : DropListValid retName S_in H_in rem H_after)
    (hAtom : HeapBalanced prog H_after S_in (.atom (.var retName retTy)) H_out S_in P_out) :
    HeapBalanced prog H_in S_in (rebuildDropTail retName retTy rem) H_out S_in P_out := by
  induction hDL with
  | nil => exact hAtom
  | @cons Hcur _ drpName d dty rest hNB _ _ _ _ hDIn hDNoC _ ih =>
    unfold rebuildDropTail
    have hUnit : prog.needsDrop .unit = false := rfl
    have hUnitC : tyCanCarryBorrowCore prog .unit = false := rfl
    have hDrop : HeapBalanced prog Hcur S_in (.dropVal (.var d dty) dty) (Hcur.filter (· != d)) S_in SlotProv.opaque :=
      .dropVal (Or.inl ⟨hNB, hDIn, hDNoC, rfl, rfl⟩)
    have hRest' : HeapBalanced prog
        (if prog.needsDrop .unit = true then drpName :: Hcur.filter (· != d) else Hcur.filter (· != d))
        (bindSlotProv prog S_in drpName .unit SlotProv.opaque)
        (rebuildDropTail retName retTy rest) H_out S_in P_out := by
      simpa only [hUnit, Bool.false_eq_true, ↓reduceIte, bindSlotProv, Ty.isBorrow, hUnitC] using ih hAtom
    have hLet := @HeapBalanced.letVal prog Hcur (Hcur.filter (· != d)) H_out S_in S_in S_in SlotProv.opaque P_out
      drpName .unit (.dropVal (.var d dty) dty) (rebuildDropTail retName retTy rest)
      hDrop
      (fun h => by rcases h with h | h <;> simp [hUnit, hUnitC] at h)
      (fun h => by cases h)
      hRest'
    simpa only [exitLetSlotState, Ty.isBorrow, hUnitC, Bool.or_self, Bool.false_eq_true, ↓reduceIte] using hLet

/-- Given a `HeapBalanced` `.atom (.var name ty)` right after binding `name = rhs` (with `rhs`
    having provenance `P1` and `name` not occurring in `P1.origins`), extracts:
    1. exact exit heap `H2 = H_end`,
    2. `provIsValid H_end Smid P1`, and
    3. exact provenance `P2 = P1`. -/
private theorem atom_bound_ret_facts {prog : CoreProgram} {H_end H2 : List String} {Smid : SlotState}
    {name : String} {ty : Ty} {P1 P2 : SlotProv}
    (hFresh : (prog.needsDrop ty = true ∨ tyCanCarryBorrowCore prog ty = true) → freshBinderForState H_end Smid name)
    (hNorm : normalizeProv P1 = P1)
    (hNonCarry : tyCanCarryBorrowCore prog ty = false → P1.origins = [])
    (hNonBor : ty.isBorrow = false → (∀ o p cc, (o, p, cc) ∈ P1.origins → cc = false) ∧ (P1.origins ≠ [] → P1.hasUnknown = true))
    (hNonEmpty : P1.origins ≠ [] ∨ P1.hasUnknown = true)
    (hNoSelf : ∀ o p cc, (o, p, cc) ∈ P1.origins → o ≠ name)
    (hAtom : HeapBalanced prog (if prog.needsDrop ty then name :: H_end else H_end)
      (bindSlotProv prog Smid name ty P1) (.atom (.var name ty)) H2
      (bindSlotProv prog Smid name ty P1) P2) :
    H2 = H_end ∧ provIsValid H_end Smid P1 ∧ P2 = P1 := by
  let H_in := if prog.needsDrop ty then name :: H_end else H_end
  let S_in := bindSlotProv prog Smid name ty P1
  cases hAtom with
  | atom hCons =>
    have hH2 : H2 = H_end := by
      have h3 := hCons.2.2; dsimp only at h3
      cases hND : prog.needsDrop ty with
      | true =>
        simp only [hND, ↓reduceIte] at h3
        have hNotIn : name ∉ H_end := (hFresh (Or.inl hND)).1
        simpa [list_filter_not_mem' H_end name hNotIn] using h3.2.2
      | false =>
        simp only [hND, Bool.false_eq_true, ↓reduceIte] at h3
        exact h3
    have hScons : S_in.consumed = Smid.consumed := bindSlotProv_consumed prog Smid name ty P1
    have hPVal : provIsValid H_end Smid P1 := by
      intro o p cc hm
      cases hC : tyCanCarryBorrowCore prog ty with
      | false => rw [hNonCarry hC] at hm; cases hm
      | true =>
        have hNotDead := hCons.1
        have hInS : ∃ c ∈ S_in.slots, c.slotName = name ∧ c.rootOwner = o ∧ c.path = p := by
          dsimp only [S_in]; unfold bindSlotProv; rw [hNorm]
          cases hB : ty.isBorrow with
          | true =>
            simp only [↓reduceIte]
            exact ⟨{ slotName := name, rootOwner := o, path := p, canConsume := cc, hasUnknown := P1.hasUnknown },
              List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨(o, p, cc), hm, rfl⟩)), rfl, rfl, rfl⟩
          | false =>
            simp only [hC, Bool.false_eq_true, ↓reduceIte]
            exact ⟨{ slotName := name, rootOwner := o, path := p, canConsume := false, hasUnknown := true },
              List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨(o, p, cc), hm, rfl⟩)), rfl, rfl, rfl⟩
        rcases hInS with ⟨c, hcIn, hcN, hcR, hcP⟩
        have hv := hNotDead c hcIn hcN
        unfold slotIsValid at hv ⊢
        rw [hcR, hcP, hScons] at hv
        simp only [Bool.and_eq_true, List.contains_iff_mem] at hv ⊢
        refine ⟨?_, hv.2⟩
        have hInHin := hv.1
        split at hInHin
        · rcases List.mem_cons.mp hInHin with hEq | hT
          · exact absurd hEq (hNoSelf o p cc hm)
          · exact hT
        · exact hInHin
    have hP2 :
        (if ty.isBorrow then normalizeProv (atomProv prog H_in S_in (.var name ty))
         else carriedBorrowProv prog H_in S_in ty [.var name ty]) = P1 := by
      cases hC : tyCanCarryBorrowCore prog ty with
      | false =>
        have hNB : ty.isBorrow = false := by
          cases hb : ty.isBorrow with
          | false => rfl
          | true => rw [tyCanCarryBorrowCore_of_isBorrow' prog ty hb] at hC; cases hC
        simp only [hNB, Bool.false_eq_true, ↓reduceIte, carriedBorrowProv, hC]
        have hOs := hNonCarry hC
        have hUnk : P1.hasUnknown = true := by
          rcases hNonEmpty with hNe | hU
          · exact absurd hOs hNe
          · exact hU
        cases P1 with | mk os hu => simp only at hOs hUnk; subst hOs; subst hUnk; rfl
      | true =>
        have hFr := hFresh (Or.inr hC)
        have hOldNil : Smid.slots.filter (fun c => c.slotName == name) = [] :=
          List.filter_eq_nil_iff.mpr (fun c hc => by simp [beq_false_of_ne (hFr.2.1 c hc).1])
        have hSlotsFilt : S_in.slots.filter (fun c => c.slotName == name) =
            if ty.isBorrow then
              P1.origins.map (fun (o, p, cc) => { slotName := name, rootOwner := o, path := p, canConsume := cc, hasUnknown := P1.hasUnknown })
            else
              P1.origins.map (fun (o, p, _) => { slotName := name, rootOwner := o, path := p, canConsume := false, hasUnknown := true }) := by
          dsimp only [S_in]; unfold bindSlotProv; rw [hNorm]
          cases hB : ty.isBorrow with
          | true =>
            simp only [↓reduceIte, List.filter_append, hOldNil, List.append_nil]
            exact List.filter_eq_self.mpr (fun c hc => by rcases List.mem_map.mp hc with ⟨⟨_, _, _⟩, _, rfl⟩; simp)
          | false =>
            simp only [Bool.false_eq_true, hC, ↓reduceIte, List.filter_append, hOldNil, List.append_nil]
            exact List.filter_eq_self.mpr (fun c hc => by rcases List.mem_map.mp hc with ⟨⟨_, _, _⟩, _, rfl⟩; simp)
        cases hB : ty.isBorrow with
        | true =>
          have hND : prog.needsDrop ty = false := by
            cases h : prog.needsDrop ty with
            | false => rfl
            | true => rw [needsDrop_implies_not_borrow' prog ty h] at hB; cases hB
          have hHinCont : H_in.contains name = false := by
            dsimp only [H_in]; simp only [hND, Bool.false_eq_true, ↓reduceIte]
            cases hc : H_end.contains name with
            | false => rfl
            | true => exact absurd (List.contains_iff_mem.mp hc) hFr.1
          simp only [↓reduceIte]; unfold atomProv; rw [hND, hHinCont]
          simp only [Bool.false_eq_true, ↓reduceIte, hSlotsFilt, hB]
          cases hOs : P1.origins with
          | nil =>
            simp only [List.map_nil, List.isEmpty_nil, ↓reduceIte]
            have hUnk : P1.hasUnknown = true := by
              rcases hNonEmpty with hNe | hU
              · exact absurd hOs hNe
              · exact hU
            cases P1 with | mk os hu => simp only at hOs hUnk; subst hOs; subst hUnk; rfl
          | cons head tail =>
            have hNE : ((head :: tail).map (fun x =>
                { slotName := name, rootOwner := x.1, path := x.2.1, canConsume := x.2.2, hasUnknown := P1.hasUnknown : SlotCap })).isEmpty = false := rfl
            rw [hNE]; simp only [Bool.false_eq_true, ↓reduceIte]
            have hMapEq : ((head :: tail).map fun x =>
                { slotName := name, rootOwner := x.1, path := x.2.1, canConsume := x.2.2, hasUnknown := P1.hasUnknown : SlotCap }).map
                (fun c => (c.rootOwner, c.path, c.canConsume)) = head :: tail := by
              rw [List.map_map]
              have : ((fun c : SlotCap => (c.rootOwner, c.path, c.canConsume)) ∘
                  (fun x : SlotOrigin => { slotName := name, rootOwner := x.1, path := x.2.1, canConsume := x.2.2, hasUnknown := P1.hasUnknown })) = id := by
                funext ⟨o, p, cc⟩; rfl
              rw [this, List.map_id]
            have hAnyEq : (((head :: tail).map fun x =>
                { slotName := name, rootOwner := x.1, path := x.2.1, canConsume := x.2.2, hasUnknown := P1.hasUnknown : SlotCap }).any
                (fun c => c.hasUnknown)) = P1.hasUnknown := by
              cases P1.hasUnknown <;> simp
            rw [hMapEq, hAnyEq]
            have hPmk : { origins := head :: tail, hasUnknown := P1.hasUnknown : SlotProv } = P1 := by
              cases P1 with | mk os hu => simp only at hOs; subst hOs; rfl
            rw [hPmk, hNorm]
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte]; unfold carriedBorrowProv
          simp only [hC, ↓reduceIte, List.flatMap_cons, List.flatMap_nil, List.append_nil,
                     atomCarriedOrigins, Atom.ty, hB, Bool.false_eq_true, storedSlotsOf, hSlotsFilt]
          have ⟨hAllF, hUnkNe⟩ := hNonBor hB
          have hMapEq : ∀ (os : List SlotOrigin), (∀ o p cc, (o, p, cc) ∈ os → cc = false) →
              (os.map (fun x =>
                { slotName := name, rootOwner := x.1, path := x.2.1, canConsume := false, hasUnknown := true : SlotCap })).map
                (fun c => (c.rootOwner, c.path, false)) = os := by
            intro os hF
            induction os with
            | nil => rfl
            | cons hd tl ih =>
              rcases hd with ⟨o, p, cc⟩
              have hcc := hF o p cc (List.Mem.head _)
              subst hcc
              simp only [List.map_cons, ih (fun o' p' cc' hm => hF o' p' cc' (List.Mem.tail _ hm))]
          rw [hMapEq P1.origins hAllF]
          have hUnk : P1.hasUnknown = true := by
            rcases hNonEmpty with hNe | hU
            · exact hUnkNe hNe
            · exact hU
          cases P1 with | mk os hu => simp only at hUnk; subst hUnk; rfl
    exact ⟨hH2, hPVal, hP2⟩

/-- **Full `HeapBalanced` Preservation for `hoistDropList`:**
    Hoisting any valid sequence of owned drops into a non-diverging `HeapBalanced` RHS preserves
    types, non-divergence, `noDivergingLetRhs`, `HeapBalanced` (same `S`, `Smid`, `P1`), a subset
    exit heap `H_final ⊆ Hmid`, and a valid remaining `DropListValid` chain to `H_end`. -/
theorem heapBalanced_hoistDropList {prog : CoreProgram} {env : AliasEnv} {noHoist : List String}
    {H Hmid H_end : List String} {S Smid : SlotState}
    {rhs : CoreExpr} {P1 : SlotProv}
    {retName : String} {drops : List (String × String × Ty)}
    (hNoDiv : noDivergingLetRhs rhs = true)
    (hNotDiv : exprDiverges rhs = false)
    (hEnv : EnvCoversSlots env S)
    (hNoDrpH : noDrpRetInH H)
    (hNoDrpS : noDrpRetInState S)
    (hNoDrpSmid : noDrpRetInState Smid)
    (hPValEnd : provIsValid H_end Smid P1)
    (hHB : HeapBalanced prog H S rhs Hmid Smid P1)
    (hDrops : DropListValid retName Smid Hmid drops H_end) :
    let (rhsFinal, rem) := hoistDropList prog env noHoist rhs drops
    ∃ H_final,
      rhsFinal.ty = rhs.ty ∧
      exprDiverges rhsFinal = false ∧
      noDivergingLetRhs rhsFinal = true ∧
      (∀ x ∈ H_final, x ∈ Hmid) ∧
      (∀ x, (∀ t ∈ drops, t.2.1 ≠ x) → x ∈ Hmid → x ∈ H_final) ∧
      (∀ t ∈ rem, t ∈ drops) ∧
      HeapBalanced prog H S rhsFinal H_final Smid P1 ∧
      DropListValid retName Smid H_final rem H_end := by
  induction drops generalizing noHoist rhs Hmid H_end with
  | nil =>
    cases hDrops
    exact ⟨Hmid, rfl, hNotDiv, hNoDiv, fun _ h => h, fun _ _ h => h, fun _ h => h, hHB, .nil⟩
  | cons hd rest ih =>
    rcases hd with ⟨drpName, d, dty⟩
    cases hDrops with
    | @cons _ _ _ _ _ _ hNB hDNe hDrpNe hPfx hEnd hDIn hDNoC hRestDL =>
      unfold hoistDropList
      dsimp only
      split
      · rename_i rhs' hMatch
        cases hCH : (!noHoist.contains d && !dty.isBorrow && d != drpName && d != s!"{drpName}_r" &&
            !(initialTainted env d).contains drpName && !(initialTainted env d).contains s!"{drpName}_r" &&
            !exprUsesAny [drpName, s!"{drpName}_r"] rhs &&
            !exprBindsAny [d, drpName, s!"{drpName}_r"] rhs &&
            canDropEarly prog d (initialTainted env d) rhs) with
        | false =>
          rw [hCH] at hMatch
          cases hMatch
        | true =>
          rw [hCH] at hMatch
          simp only [↓reduceIte] at hMatch
          simp only [Bool.and_eq_true, Bool.not_eq_true', bne_iff_ne] at hCH
          have hDNeRet : d ≠ s!"{drpName}_r" := hCH.1.1.1.1.1.2
          have hNoBind : exprBindsAny [d, drpName, s!"{drpName}_r"] rhs = false := hCH.1.2
          have hFreshRet : freshBinderForState H S s!"{drpName}_r" :=
            freshBinderForState_of_noDrpRet hPfx hNoDrpH hNoDrpS
          have hNoRetCons : ∀ cp ∈ Smid.consumed, cp.1 ≠ s!"{drpName}_r" := fun cp hcp hEq => by
            have h1 := hNoDrpSmid.2 cp hcp
            rw [hEq] at h1; unfold notDrpRetName at h1
            rw [isDrpRetName_append_r drpName hPfx] at h1; cases h1
          have hPValStep : provIsValid (Hmid.filter (· != d)) Smid P1 :=
            provIsValid_subset_H (dropListValid_subset hRestDL) hPValEnd
          have hRhs'HB := heapBalanced_pushSingleDrop hNoDiv hNB (fun _ => hDIn) (fun _ => hDNoC)
            hDNeRet hFreshRet hNoRetCons hNoBind hPValStep
            (envCoversSlots_implies_taintedCoversSlots hEnv d) hHB hMatch
          have ⟨hDiv', hNoDiv'⟩ := pushSingleDrop_exprDiverges_and_noDiv hNoDiv hMatch
          rw [hNotDiv] at hDiv'
          have hTy' : rhs'.ty = rhs.ty := pushSingleDrop_ty prog drpName d dty (initialTainted env d) rhs rhs' hMatch
          rcases ih (noHoist := noHoist) hNoDiv' hDiv' hPValEnd hRhs'HB hRestDL with
            ⟨H_final, hTyF, hDivF, hNoDivF, hSubF, hKeepF, hRemSub, hFinalHB, hFinalDL⟩
          refine ⟨H_final, hTyF.trans hTy', hDivF, hNoDivF,
            fun x hx => (List.mem_filter.mp (hSubF x hx)).1,
            fun x hNe hx => hKeepF x (fun t ht => hNe t (List.Mem.tail _ ht))
              (List.mem_filter.mpr ⟨hx, bne_iff_ne.mpr (hNe _ (List.Mem.head _)).symm⟩),
            fun t ht => List.Mem.tail _ (hRemSub t ht),
            hFinalHB, hFinalDL⟩
      · rename_i hNone
        rcases dropListValid_unfilter hDIn hRestDL with ⟨H_mid2, hDInMid2, hMid2Eq, hRestUnf⟩
        have hPValMid2 : provIsValid H_mid2 Smid P1 :=
          provIsValid_subset_H (fun x hx => by rw [← hMid2Eq] at hx; exact (List.mem_filter.mp hx).1) hPValEnd
        let noHoist' := if tyMayCarryBorrow prog dty then varOrigins env d ++ noHoist else noHoist
        rcases ih (noHoist := noHoist') hNoDiv hNotDiv hPValMid2 hHB hRestUnf with
          ⟨H_final, hTyF, hDivF, hNoDivF, hSubF, hKeepF, hRemSub, hFinalHB, hFinalDL⟩
        have hRestNeD : ∀ t ∈ rest, t.2.1 ≠ d := dropListValid_not_dropped_mem hRestDL
        have hDInFinal : d ∈ H_final := hKeepF d hRestNeD hDIn
        have hRemNeD : ∀ t ∈ (hoistDropList prog env noHoist' rhs rest).2, t.2.1 ≠ d :=
          fun t ht => hRestNeD t (hRemSub t ht)
        have hFinalDLFilt := dropListValid_filter_comm hRemNeD hFinalDL
        rw [hMid2Eq] at hFinalDLFilt
        exact ⟨H_final, hTyF, hDivF, hNoDivF, hSubF,
          fun x hNe hx => hKeepF x (fun t ht => hNe t (List.Mem.tail _ ht)) hx,
          fun t ht => by
            rcases List.mem_cons.mp ht with rfl | hT
            · exact List.Mem.head _
            · exact List.Mem.tail _ (hRemSub t hT),
          hFinalHB, .cons hNB hDNe hDrpNe hPfx hEnd hDInFinal hDNoC hFinalDLFilt⟩

/-- **Main Expression-Level `HeapBalanced` Preservation for `hoistEarlyDropsExprWith`:**
    For EVERY `HeapBalanced` expression `e` with `noDivergingLetRhs e = true`,
    `noDrpRetInExpr e = true`, `EnvCoversSlots env S`, `noDrpRetInH H`, and `noDrpRetInState S`:
    `hoistEarlyDropsExprWith prog env noHoist e` preserves `exprDiverges`, `noDivergingLetRhs`,
    exact exit heap `H1`, exact exit provenance `P`, and `HeapBalanced` into `stripDrpRet S1`! -/
theorem hoistEarlyDropsExprWith_heap_balanced {prog : CoreProgram} {env : AliasEnv} {noHoist : List String}
    {H H1 : List String} {S S1 : SlotState} {e : CoreExpr} {P : SlotProv}
    (hNoDiv : noDivergingLetRhs e = true)
    (hNoDrpE : noDrpRetInExpr e = true)
    (hEnv : EnvCoversSlots env S)
    (hNoDrpH : noDrpRetInH H)
    (hNoDrpS : noDrpRetInState S)
    (hHB : HeapBalanced prog H S e H1 S1 P) :
    exprDiverges (hoistEarlyDropsExprWith prog env noHoist e) = exprDiverges e ∧
    noDivergingLetRhs (hoistEarlyDropsExprWith prog env noHoist e) = true ∧
    HeapBalanced prog H S (hoistEarlyDropsExprWith prog env noHoist e) H1 (stripDrpRet S1) P := by
  match e with
  | .letVal name ty rhs body =>
    cases hHB with
    | @letVal _ Hmid _ _ Smid S2 P1 _ _ _ _ _ hR hFreshV hBor hBody =>
      simp only [noDivergingLetRhs, Bool.and_eq_true, Bool.not_eq_true'] at hNoDiv
      simp only [noDrpRetInExpr, Bool.and_eq_true, Bool.not_eq_true'] at hNoDrpE
      have ⟨hDivR', hNoDivR', hR'⟩ :=
        hoistEarlyDropsExprWith_heap_balanced (noHoist := noHoist) hNoDiv.1.2 hNoDrpE.1.2 hEnv hNoDrpH hNoDrpS hR
      rw [hNoDiv.1.1] at hDivR'
      let rhs' := hoistEarlyDropsExprWith prog env noHoist rhs
      let noHoistBody := if exprHasBorrowSink prog rhs' then exprOrigins env rhs' ++ noHoist else noHoist
      let envBody :=
        if tyMayCarryBorrow prog ty then (name, exprOrigins env rhs') :: env.filter (fun p => p.1 != name)
        else env
      have hNoDrpMid : noDrpRetInH Hmid := by
        intro x hx
        cases hIs : isDrpRetName x with
        | false => exact hIs
        | true =>
          have hIn0 := heapBalanced_mem_in_of_mem_out hNoDiv.1.2 hNoDiv.1.1
            (noDrpRetInExpr_binds_false hNoDrpE.1.2 hIs) hR hx
          have h0 := hNoDrpH x hIn0; unfold notDrpRetName at h0; rw [hIs] at h0; cases h0
      have hNoDrpHb : noDrpRetInH (if prog.needsDrop ty then name :: Hmid else Hmid) := by
        intro x hx
        split at hx
        · rcases List.mem_cons.mp hx with rfl | hT
          · exact hNoDrpE.1.1
          · exact hNoDrpMid x hT
        · exact hNoDrpMid x hx
      have hSl : Smid.slots = S.slots := heapBalanced_slots_eq hR
      have hNoDrpSmid : noDrpRetInState (stripDrpRet Smid) :=
        stripDrpRet_noDrpRetInState (fun c hc => hNoDrpS.1 c (hSl ▸ hc))
      have hP1NoDrp : ∀ o p cc, (o, p, cc) ∈ P1.origins → notDrpRetName o := by
        intro o p cc hm
        cases hIs : isDrpRetName o with
        | false => exact hIs
        | true =>
          have hNotH0 : o ∉ H := fun hi => by
            have h0 := hNoDrpH o hi; unfold notDrpRetName at h0; rw [hIs] at h0; cases h0
          have hNotS0 : ∀ c ∈ S.slots, c.rootOwner ≠ o := fun c hc hEq => by
            have h0 := (hNoDrpS.1 c hc).2; rw [hEq] at h0; unfold notDrpRetName at h0; rw [hIs] at h0; cases h0
          exact absurd rfl (heapBalanced_origins_fresh hNoDiv.1.2 hNotH0 hNotS0
            (noDrpRetInExpr_binds_false hNoDrpE.1.2 hIs) hR o p cc hm)
      have hNoDrpSb : noDrpRetInState (bindSlotProv prog (stripDrpRet Smid) name ty P1) := by
        refine ⟨?_, fun cp hcp => by rw [bindSlotProv_consumed] at hcp; exact hNoDrpSmid.2 cp hcp⟩
        intro c hc
        unfold bindSlotProv at hc
        split at hc
        · rcases List.mem_append.mp hc with hNew | hOld
          · rcases List.mem_map.mp hNew with ⟨⟨o, p, cc⟩, hInN, rfl⟩
            rcases (normalizeProv_origins_mem' _ o p).mp ⟨cc, hInN⟩ with ⟨c', hc'⟩
            exact ⟨hNoDrpE.1.1, hP1NoDrp o p c' hc'⟩
          · exact hNoDrpS.1 c (hSl ▸ hOld)
        · split at hc
          · rcases List.mem_append.mp hc with hNew | hOld
            · rcases List.mem_map.mp hNew with ⟨⟨o, p, cc⟩, hInN, rfl⟩
              rcases (normalizeProv_origins_mem' _ o p).mp ⟨cc, hInN⟩ with ⟨c', hc'⟩
              exact ⟨hNoDrpE.1.1, hP1NoDrp o p c' hc'⟩
            · exact hNoDrpS.1 c (hSl ▸ hOld)
          · exact hNoDrpS.1 c (hSl ▸ hc)
      have hFreshV' : (prog.needsDrop ty = true ∨ tyCanCarryBorrowCore prog ty = true) →
          freshBinderForState Hmid (stripDrpRet Smid) name := fun hC =>
        let ⟨h1, h2, h3⟩ := hFreshV hC
        ⟨h1, h2, fun cp hcp => h3 cp (stripDrpRet_consumed_sub Smid cp hcp)⟩
      have hEnvBody : EnvCoversSlots envBody (bindSlotProv prog (stripDrpRet Smid) name ty P1) :=
        envCoversSlots_letVal hEnv hR' hFreshV'
      have hBodyStrip : HeapBalanced prog (if prog.needsDrop ty then name :: Hmid else Hmid)
          (bindSlotProv prog (stripDrpRet Smid) name ty P1) body H1 (stripDrpRet S2) P := by
        have hSlB : ∀ c ∈ (bindSlotProv prog Smid name ty P1).slots,
            notDrpRetName c.slotName ∧ notDrpRetName c.rootOwner := by
          intro c hc; exact hNoDrpSb.1 c (by rw [← stripDrpRet_bindSlotProv]; exact hc)
        have hSt := heapBalanced_strip_drpRet_consumed hNoDiv.2 hNoDrpE.2 hNoDrpHb hSlB hBody
        rwa [stripDrpRet_bindSlotProv] at hSt
      have ⟨hDivB', hNoDivB', hB'⟩ :=
        hoistEarlyDropsExprWith_heap_balanced (noHoist := noHoistBody) hNoDiv.2 hNoDrpE.2 hEnvBody hNoDrpHb hNoDrpSb hBodyStrip
      have hStripIdem : stripDrpRet (stripDrpRet S2) = stripDrpRet S2 :=
        stripDrpRet_eq_self (stripDrpRet_noDrpRetInState (fun c hc => hNoDrpSb.1 c ((heapBalanced_slots_eq hBodyStrip) ▸ hc)))
      rw [hStripIdem] at hB'
      have hBor' : ty.isBorrow = true → rhs'.ty.isBorrow = true := by
        rw [hoistEarlyDropsExprWith_ty prog env noHoist rhs]; exact hBor
      have hExitEq : exitLetSlotState prog name ty (stripDrpRet S2) = stripDrpRet (exitLetSlotState prog name ty S2) :=
        (stripDrpRet_exitLetSlotState prog name ty S2).symm
      let body' := hoistEarlyDropsExprWith prog envBody noHoistBody body
      unfold hoistEarlyDropsExprWith
      dsimp only
      change exprDiverges
          (match extractDropTail name ty body' with
           | some drops =>
             if drops.isEmpty || rhs'.ty != ty || (tyMayCarryBorrow prog ty && (exprOrigins env rhs').contains name) then
               .letVal name ty rhs' body'
             else
               let (rhsHoisted, remDrops) := hoistDropList prog env noHoist rhs' drops
               if remDrops.isEmpty then rhsHoisted
               else .letVal name ty rhsHoisted (rebuildDropTail name ty remDrops)
           | none => .letVal name ty rhs' body') = exprDiverges (.letVal name ty rhs body) ∧
        noDivergingLetRhs _ = true ∧
        HeapBalanced prog H S _ H1 (stripDrpRet (exitLetSlotState prog name ty S2)) P
      cases hExt : extractDropTail name ty body' with
      | none =>
        refine ⟨by simpa [exprDiverges] using hDivB', ?_, ?_⟩
        · show noDivergingLetRhs (.letVal name ty rhs' body') = true
          simp only [noDivergingLetRhs, Bool.and_eq_true, Bool.not_eq_true']
          exact ⟨⟨hDivR', hNoDivR'⟩, hNoDivB'⟩
        · rw [← hExitEq]
          exact .letVal hR' hFreshV' hBor' hB'
      | some drops =>
        dsimp only
        split
        · refine ⟨by simpa [exprDiverges] using hDivB', ?_, ?_⟩
          · show noDivergingLetRhs (.letVal name ty rhs' body') = true
            simp only [noDivergingLetRhs, Bool.and_eq_true, Bool.not_eq_true']
            exact ⟨⟨hDivR', hNoDivR'⟩, hNoDivB'⟩
          · rw [← hExitEq]
            exact .letVal hR' hFreshV' hBor' hB'
        · rename_i hGuard
          simp only [Bool.or_eq_true, Bool.and_eq_true, not_or] at hGuard
          have hRhsTyEq : rhs'.ty = ty := by
            cases hBeq : (rhs'.ty == ty) with
            | true => exact ty_eq_of_beq' _ _ hBeq
            | false => exfalso; apply hGuard.1.2; simp [bne, hBeq]
          have hNotSelf : ∀ o p cc, (o, p, cc) ∈ P1.origins → o ≠ name := by
            intro o p cc hm hEq
            subst hEq
            have hInO := heapBalanced_origins_in_exprOrigins hEnv hR' o p cc hm
            cases hCB : tyMayCarryBorrow prog ty with
            | false =>
              have hCC : tyCanCarryBorrowCore prog ty = false := by
                rw [← tyMayCarryBorrow_eq_tyCanCarryBorrowCore]; exact hCB
              have hNil := heapBalanced_prov_noncarry hR' (by rwa [hRhsTyEq])
              rw [hNil] at hm; cases hm
            | true =>
              exact hGuard.2 ⟨hCB, List.contains_iff_mem.mpr hInO⟩
          rcases heapBalanced_extractDropTail_inv hExt hB' with ⟨H_after, hS2Eq, hDLb, hAtomB⟩
          have hSmidEq : stripDrpRet (exitLetSlotState prog name ty S2) = stripDrpRet Smid := by
            rw [← hExitEq, hS2Eq]
            exact exitLetSlotState_bind_eq' prog (stripDrpRet Smid) name ty P1
              (fun hC c hc => ((hFreshV' (Or.inr hC)).2.1 c hc).1)
          have hDL : ∃ H_end,
              (if prog.needsDrop ty then name :: H_end else H_end) = H_after ∧
              DropListValid name (bindSlotProv prog (stripDrpRet Smid) name ty P1) Hmid drops H_end := by
            cases hND : prog.needsDrop ty with
            | true =>
              simp only [hND, ↓reduceIte] at hDLb
              rcases dropListValid_cons_ret hDLb with ⟨H_end, hEq, hDL0⟩
              exact ⟨H_end, by simp [hEq], hDL0⟩
            | false =>
              simp only [hND, Bool.false_eq_true, ↓reduceIte] at hDLb
              exact ⟨H_after, by simp, hDLb⟩
          rcases hDL with ⟨H_end, hHafterEq, hDLmidS⟩
          have hDLmid : DropListValid name (stripDrpRet Smid) Hmid drops H_end := by
            have hAux : ∀ {H_a H_b : List String} {ds : List (String × String × Ty)},
                DropListValid name (bindSlotProv prog (stripDrpRet Smid) name ty P1) H_a ds H_b →
                DropListValid name (stripDrpRet Smid) H_a ds H_b := by
              intro H_a H_b ds hD
              induction hD with
              | nil => exact .nil
              | cons h1 h2 h3 h4 h5 h6 hNoC _ ih =>
                exact .cons h1 h2 h3 h4 h5 h6
                  (fun p hp => hNoC p (by rwa [bindSlotProv_consumed])) ih
            exact hAux hDLmidS
          rw [← hHafterEq] at hAtomB
          have hFreshEnd : (prog.needsDrop ty = true ∨ tyCanCarryBorrowCore prog ty = true) →
              freshBinderForState H_end (stripDrpRet Smid) name := fun hC =>
            let ⟨h1, h2, h3⟩ := hFreshV' hC
            ⟨fun hm => h1 (dropListValid_subset hDLmid _ hm), h2, h3⟩
          have ⟨hH1Eq, hPValEnd, hPEq⟩ := atom_bound_ret_facts hFreshEnd
            (heapBalanced_prov_norm hR')
            (by rw [← hRhsTyEq]; exact heapBalanced_prov_noncarry hR')
            (by rw [← hRhsTyEq]; exact heapBalanced_prov_nonborrow hR')
            (heapBalanced_nondiv_prov_nonEmptyOrUnk hNoDivR' hDivR' hR')
            hNotSelf hAtomB
          subst hH1Eq; subst hPEq
          have hBodyDivFalse : exprDiverges body = false := by
            have hBD : exprDiverges body' = false := by
              have hAux : ∀ (ds : List (String × String × Ty)) (x : CoreExpr),
                  extractDropTail name ty x = some ds → exprDiverges x = false := by
                intro ds
                induction ds with
                | nil =>
                  intro x hx
                  cases x with
                  | atom _ => rfl
                  | letVal _ vty rhs rest =>
                    cases vty <;> try (unfold extractDropTail at hx; cases hx)
                    cases rhs <;> try (unfold extractDropTail at hx; cases hx)
                    rename_i target _; cases target <;> try (unfold extractDropTail at hx; cases hx)
                    unfold extractDropTail at hx; split at hx
                    · cases hm : extractDropTail name ty rest <;> rw [hm] at hx <;> cases hx
                    · cases hx
                  | _ => unfold extractDropTail at hx; cases hx
                | cons _ tl iht =>
                  intro x hx
                  cases x with
                  | atom _ => rfl
                  | letVal _ vty rhs rest =>
                    cases vty <;> try (unfold extractDropTail at hx; cases hx)
                    cases rhs <;> try (unfold extractDropTail at hx; cases hx)
                    rename_i target _; cases target <;> try (unfold extractDropTail at hx; cases hx)
                    unfold extractDropTail at hx; split at hx
                    · cases hm : extractDropTail name ty rest with
                      | none => rw [hm] at hx; cases hx
                      | some more =>
                        rw [hm] at hx; injection hx with heq; injection heq with _ htl; subst htl
                        exact iht rest hm
                    · cases hx
                  | _ => unfold extractDropTail at hx; cases hx
              exact hAux drops body' hExt
            rw [← hDivB']; exact hBD
          have hHoist := heapBalanced_hoistDropList (noHoist := noHoist) hNoDivR' hDivR' hEnv
            hNoDrpH hNoDrpS hNoDrpSmid hPValEnd hR' hDLmid
          cases hHL : hoistDropList prog env noHoist rhs' drops with
          | mk rhsHoisted remDrops =>
            rw [hHL] at hHoist; dsimp only at hHoist
            rcases hHoist with ⟨H_final, hTyH, hDivH, hNoDivH, hSubF, _, _, hHoistHB, hRemDL⟩
            rw [hSmidEq]
            cases remDrops with
            | nil =>
              simp only [List.isEmpty_nil, ↓reduceIte]
              cases hRemDL
              exact ⟨by simpa [exprDiverges, hBodyDivFalse] using hDivH, hNoDivH, hHoistHB⟩
            | cons dHd dTl =>
              simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte]
              have hRebuildDiv : exprDiverges (rebuildDropTail name ty (dHd :: dTl)) = false := by
                have hAux : ∀ (ds : List (String × String × Ty)), exprDiverges (rebuildDropTail name ty ds) = false := by
                  intro ds; induction ds with
                  | nil => rfl
                  | cons _ _ ih => exact ih
                exact hAux (dHd :: dTl)
              have hRebuildNoDiv : noDivergingLetRhs (rebuildDropTail name ty (dHd :: dTl)) = true := by
                have hAux : ∀ (ds : List (String × String × Ty)), noDivergingLetRhs (rebuildDropTail name ty ds) = true := by
                  intro ds; induction ds with
                  | nil => rfl
                  | cons _ _ ih => simp [rebuildDropTail, noDivergingLetRhs, exprDiverges, ih]
                exact hAux (dHd :: dTl)
              have hFreshFinal : (prog.needsDrop ty = true ∨ tyCanCarryBorrowCore prog ty = true) →
                  freshBinderForState H_final (stripDrpRet Smid) name := fun hC =>
                let ⟨h1, h2, h3⟩ := hFreshV' hC
                ⟨fun hm => h1 (hSubF _ hm), h2, h3⟩
              have hRemDLS : DropListValid name (bindSlotProv prog (stripDrpRet Smid) name ty P)
                  (if prog.needsDrop ty then name :: H_final else H_final) (dHd :: dTl)
                  (if prog.needsDrop ty then name :: H1 else H1) := by
                have hLiftS : ∀ {H_a H_b : List String} {ds : List (String × String × Ty)},
                    DropListValid name (stripDrpRet Smid) H_a ds H_b →
                    DropListValid name (bindSlotProv prog (stripDrpRet Smid) name ty P) H_a ds H_b := by
                  intro H_a H_b ds hD
                  induction hD with
                  | nil => exact .nil
                  | cons h1 h2 h3 h4 h5 h6 hNoC _ ih =>
                    exact .cons h1 h2 h3 h4 h5 h6
                      (fun p hp => hNoC p (by rw [bindSlotProv_consumed] at hp; exact hp)) ih
                cases hND : prog.needsDrop ty with
                | true => simp only [↓reduceIte]; exact dropListValid_add_cons_ret (hLiftS hRemDL)
                | false => simp only [Bool.false_eq_true, ↓reduceIte]; exact hLiftS hRemDL
              have hRebHB := heapBalanced_rebuildDropTail hRemDLS hAtomB
              have hBorH : ty.isBorrow = true → rhsHoisted.ty.isBorrow = true := by
                rw [hTyH, hRhsTyEq]; exact id
              have hLetHB := HeapBalanced.letVal hHoistHB hFreshFinal hBorH hRebHB
              have hExitFinal : exitLetSlotState prog name ty (bindSlotProv prog (stripDrpRet Smid) name ty P) =
                  stripDrpRet Smid :=
                exitLetSlotState_bind_eq' prog (stripDrpRet Smid) name ty P
                  (fun hC c hc => ((hFreshV' (Or.inr hC)).2.1 c hc).1)
              rw [hExitFinal] at hLetHB
              exact ⟨by simp [exprDiverges, hBodyDivFalse, hRebuildDiv],
                by simp [noDivergingLetRhs, hDivH, hNoDivH, hRebuildNoDiv], hLetHB⟩
  | .caseBool s onT onF ty =>
    cases hHB with
    | caseBool hRd hPv hT hF hJT hJF hNC hNBp hNm hST hSF hOr =>
      simp only [noDivergingLetRhs, Bool.and_eq_true] at hNoDiv
      simp only [noDrpRetInExpr, Bool.and_eq_true] at hNoDrpE
      have ⟨hDivT, hNoDivT, hT'⟩ :=
        hoistEarlyDropsExprWith_heap_balanced (noHoist := noHoist) hNoDiv.1 hNoDrpE.1 hEnv hNoDrpH hNoDrpS hT
      have ⟨hDivF, hNoDivF, hF'⟩ :=
        hoistEarlyDropsExprWith_heap_balanced (noHoist := noHoist) hNoDiv.2 hNoDrpE.2 hEnv hNoDrpH hNoDrpS hF
      have hSEq : stripDrpRet S = S := stripDrpRet_eq_self hNoDrpS
      refine ⟨by simp [hoistEarlyDropsExprWith, exprDiverges, hDivT, hDivF],
        by simp [hoistEarlyDropsExprWith, noDivergingLetRhs, hNoDivT, hNoDivF], ?_⟩
      unfold hoistEarlyDropsExprWith
      exact .caseBool hRd hPv hT' hF'
        (hSEq ▸ stripDrpRet_slotStateValidJoin hJT)
        (hSEq ▸ stripDrpRet_slotStateValidJoin hJF)
        hNC hNBp hNm hST hSF hOr
  | .caseInt s brs defBr ty =>
    cases hHB with
    | caseInt brInfos hRd hPv hLen hBrs hJBs hDef hJD hSD hOr hNC hNBp hNm =>
      simp only [noDivergingLetRhs, Bool.and_eq_true] at hNoDiv
      simp only [noDrpRetInExpr, Bool.and_eq_true] at hNoDrpE
      have hBrLen : (hoistEarlyDropsBranchesWith prog env noHoist brs).length = brs.length := by
        have hAux : ∀ (xs : List (Int × CoreExpr)), (hoistEarlyDropsBranchesWith prog env noHoist xs).length = xs.length := by
          intro xs; induction xs with
          | nil => rfl
          | cons kv rest ih => rcases kv with ⟨_, _⟩; simp [hoistEarlyDropsBranchesWith, ih]
        exact hAux brs
      have hBrGet : ∀ (i : Nat) (h1 : i < brs.length) (h2 : i < (hoistEarlyDropsBranchesWith prog env noHoist brs).length),
          (hoistEarlyDropsBranchesWith prog env noHoist brs)[i].2 =
            hoistEarlyDropsExprWith prog env noHoist brs[i].2 := by
        have hAux : ∀ (xs : List (Int × CoreExpr)) (i : Nat) (h1 : i < xs.length)
            (h2 : i < (hoistEarlyDropsBranchesWith prog env noHoist xs).length),
            (hoistEarlyDropsBranchesWith prog env noHoist xs)[i].2 =
              hoistEarlyDropsExprWith prog env noHoist xs[i].2 := by
          intro xs
          induction xs with
          | nil => intro i h1; cases h1
          | cons kv rest ih =>
            rcases kv with ⟨_, _⟩
            intro i h1 h2
            cases i with
            | zero => rfl
            | succ j => exact ih j (Nat.lt_of_succ_lt_succ h1) (Nat.lt_of_succ_lt_succ h2)
        exact hAux brs
      have hEach : ∀ (i : Nat) (h1 : i < brs.length) (h2 : i < brInfos.length),
          exprDiverges (hoistEarlyDropsExprWith prog env noHoist brs[i].2) = exprDiverges brs[i].2 ∧
          noDivergingLetRhs (hoistEarlyDropsExprWith prog env noHoist brs[i].2) = true ∧
          HeapBalanced prog H S (hoistEarlyDropsExprWith prog env noHoist brs[i].2) H1 (stripDrpRet brInfos[i].1) brInfos[i].2 := by
        intro i h1 h2
        have _ : sizeOf brs[i].2 < 1 + sizeOf s + sizeOf brs + sizeOf defBr + sizeOf ty := by
          have hLt := sizeOf_branch_lt (s := s) (defBr := defBr) (ty := ty) h1
          simp only [CoreExpr.caseInt.sizeOf_spec] at hLt
          omega
        exact hoistEarlyDropsExprWith_heap_balanced (noHoist := noHoist)
          (branchesNoDivLetRhs_get hNoDiv.1 i h1) (branchesNoDrpRet_get hNoDrpE.1 i h1)
          hEnv hNoDrpH hNoDrpS (hBrs i h1 h2)
      have ⟨hDivD, hNoDivD, hDef'⟩ :=
        hoistEarlyDropsExprWith_heap_balanced (noHoist := noHoist) hNoDiv.2 hNoDrpE.2 hEnv hNoDrpH hNoDrpS hDef
      have hBrsDiv : branchesDiverge (hoistEarlyDropsBranchesWith prog env noHoist brs) = branchesDiverge brs := by
        have hAux : ∀ (xs ys : List (Int × CoreExpr)),
            ys.length = xs.length →
            (∀ i (h1 : i < xs.length) (h2 : i < ys.length), exprDiverges ys[i].2 = exprDiverges xs[i].2) →
            branchesDiverge ys = branchesDiverge xs := by
          intro xs
          induction xs with
          | nil => intro ys hL _; cases ys with | nil => rfl | cons _ _ => simp at hL
          | cons xh xt ih =>
            intro ys hL hG
            cases ys with
            | nil => simp at hL
            | cons yh yt =>
              rcases xh with ⟨_, xe⟩; rcases yh with ⟨_, ye⟩
              have h0 : exprDiverges ye = exprDiverges xe := hG 0 (Nat.zero_lt_succ _) (Nat.zero_lt_succ _)
              simp only [branchesDiverge, h0,
                ih yt (Nat.succ.inj hL) (fun i h1 h2 => hG (i + 1) (Nat.succ_lt_succ h1) (Nat.succ_lt_succ h2))]
        exact hAux brs _ hBrLen (fun i h1 h2 => by
          rw [hBrGet i h1 h2]; exact (hEach i h1 (hLen ▸ h1)).1)
      have hBrsNoDiv : branchesNoDivLetRhs (hoistEarlyDropsBranchesWith prog env noHoist brs) = true := by
        have hAux : ∀ (ys : List (Int × CoreExpr)),
            (∀ i (h2 : i < ys.length), noDivergingLetRhs ys[i].2 = true) →
            branchesNoDivLetRhs ys = true := by
          intro ys
          induction ys with
          | nil => intro _; rfl
          | cons yh yt ih =>
            intro hG
            rcases yh with ⟨_, ye⟩
            have h0 : noDivergingLetRhs ye = true := hG 0 (Nat.zero_lt_succ _)
            simp only [branchesNoDivLetRhs, h0,
              ih (fun i h2 => hG (i + 1) (Nat.succ_lt_succ h2)), Bool.and_self]
        exact hAux _ (fun i h2 => by
          have h1 : i < brs.length := hBrLen ▸ h2
          rw [hBrGet i h1 h2]; exact (hEach i h1 (hLen ▸ h1)).2.1)
      have hSEq : stripDrpRet S = S := stripDrpRet_eq_self hNoDrpS
      let brInfos' := brInfos.map (fun sp => (stripDrpRet sp.1, sp.2))
      refine ⟨by simp [hoistEarlyDropsExprWith, exprDiverges, hBrsDiv, hDivD],
        by simp [hoistEarlyDropsExprWith, noDivergingLetRhs, hBrsNoDiv, hNoDivD], ?_⟩
      unfold hoistEarlyDropsExprWith
      refine .caseInt brInfos' hRd hPv (by simp [brInfos', hBrLen, hLen])
        (fun i h1 h2 => by
          have h1o : i < brs.length := hBrLen ▸ h1
          have h2o : i < brInfos.length := by simpa [brInfos'] using h2
          rw [hBrGet i h1o h1]
          simpa [brInfos'] using (hEach i h1o h2o).2.2)
        (fun i h1 h2 => by
          have h1o : i < brs.length := hBrLen ▸ h1
          have h2o : i < brInfos.length := by simpa [brInfos'] using h2
          simpa [brInfos'] using ⟨hSEq ▸ stripDrpRet_slotStateValidJoin (hJBs i h1o h2o).1, (hJBs i h1o h2o).2⟩)
        hDef' (hSEq ▸ stripDrpRet_slotStateValidJoin hJD) hSD ?_ hNC hNBp hNm
      intro o p cc hm
      rcases hOr o p cc hm with ⟨sp, hsp, c1, hc1⟩ | hDefO
      · exact Or.inl ⟨(stripDrpRet sp.1, sp.2), List.mem_map.mpr ⟨sp, hsp, rfl⟩, c1, hc1⟩
      · exact Or.inr hDefO
  | .atom _ | .stringLit _ | .unary _ _ _ | .binary _ _ _ _
  | .callDirect _ _ _ | .callForeign _ _ _ | .primCall _ _ _
  | .makeClosure _ _ _ | .callClosure _ _ _
  | .makeTuple _ _ | .tupleProj _ _ _
  | .makeRecord _ _ _ | .recordProj _ _ _ _ | .recordSetInPlace _ _ _ _ _
  | .makeCtor _ _ _ _ | .ctorTag _ _ | .ctorProj _ _ _ _ _
  | .makeArray _ _ | .arraySet _ _ _ _ | .arraySwap _ _ _ _
  | .borrowVal _ _ | .takeOwned _ _ | .cloneVal _ _ | .dropVal _ _ | .freeShallow _ | .trap _ _ =>
    exact ⟨rfl, rfl, (stripDrpRet_eq_self hNoDrpS) ▸
      heapBalanced_strip_drpRet_consumed hNoDiv hNoDrpE hNoDrpH hNoDrpS.1 hHB⟩
termination_by sizeOf e

/-! ### 7. End-to-End Composition: `insertFnDrops` / `insertCloDrops` → `hoistEarlyDropsProgram` -/

private theorem toDigitsCore_ne_r (fuel n : Nat) (ds : List Char) (hDs : ∀ c ∈ ds, c ≠ 'r') :
    ∀ c ∈ Nat.toDigitsCore 10 fuel n ds, c ≠ 'r' := by
  induction fuel generalizing n ds with
  | zero => exact hDs
  | succ f' ih =>
    simp only [Nat.toDigitsCore]
    have hDig : Nat.digitChar (n % 10) ≠ 'r' := by
      have hLt : n % 10 < 10 := Nat.mod_lt n (by decide)
      match n % 10, hLt with
      | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ | 8, _ | 9, _ => decide
    split
    · intro c hc
      rcases List.mem_cons.mp hc with rfl | hT
      · exact hDig
      · exact hDs c hT
    · exact ih (n / 10) (Nat.digitChar (n % 10) :: ds) (fun c hc => by
        rcases List.mem_cons.mp hc with rfl | hT
        · exact hDig
        · exact hDs c hT)

private theorem toDigitsCore_nonempty (fuel n : Nat) (ds : List Char) (hF : fuel > 0) :
    Nat.toDigitsCore 10 fuel n ds ≠ [] := by
  induction fuel generalizing n ds with
  | zero => omega
  | succ f' ih =>
    simp only [Nat.toDigitsCore]
    split
    · simp
    · cases f' with
      | zero => simp [Nat.toDigitsCore]
      | succ f'' => exact ih (n / 10) (Nat.digitChar (n % 10) :: ds) (by omega)

private theorem endsWithDrpRet_drp_nat (id : Nat) : endsWithDrpRet s!"_drp_{id}" = false := by
  unfold endsWithDrpRet
  have hCat : (s!"_drp_{id}").toList = "_drp_".toList ++ (toString id).toList := by
    change ("_drp_" ++ toString id).toList = _; exact String.toList_append
  have hDigs : (toString id).toList = Nat.toDigits 10 id := by
    change (String.ofList (Nat.toDigits 10 id)).toList = _
    exact String.toList_ofList
  have hNeNil : (Nat.toDigits 10 id) ≠ [] := toDigitsCore_nonempty (id + 1) id [] (by omega)
  have hRevNeNil : (Nat.toDigits 10 id).reverse ≠ [] := by
    intro h; exact hNeNil (List.reverse_eq_nil_iff.mp h)
  cases hRev : (Nat.toDigits 10 id).reverse with
  | nil => exact absurd hRev hRevNeNil
  | cons ch tl =>
    have hChIn : ch ∈ Nat.toDigits 10 id := by
      have : ch ∈ (Nat.toDigits 10 id).reverse := by rw [hRev]; exact List.Mem.head _
      exact List.mem_reverse.mp this
    have hChNeR : ch ≠ 'r' := toDigitsCore_ne_r (id + 1) id [] (fun _ h => by cases h) ch hChIn
    rw [hCat, hDigs, List.reverse_append, hRev, List.cons_append]
    split
    · rename_i _ hM; injection hM with hR _; exact absurd hR hChNeR
    · rfl

theorem notDrpRetName_drp_nat (id : Nat) : notDrpRetName s!"_drp_{id}" := by
  unfold notDrpRetName isDrpRetName
  rw [endsWithDrpRet_drp_nat id, Bool.and_false]

theorem notDrpRetName_ret_nat (id : Nat) : notDrpRetName s!"_ret_{id}" := by
  unfold notDrpRetName isDrpRetName isDrpPrefix
  have hCat : (s!"_ret_{id}").toList = '_' :: 'r' :: 'e' :: 't' :: '_' :: (toString id).toList := by
    change ("_ret_" ++ toString id).toList = _; rw [String.toList_append]; rfl
  rw [hCat]; rfl

private theorem emitDropChain_structural (drops : LiveSet) (k : CoreExpr) (uid : Nat) :
    exprDiverges (emitDropChain drops k uid).1 = exprDiverges k ∧
    (noDivergingLetRhs k = true → noDivergingLetRhs (emitDropChain drops k uid).1 = true) ∧
    (noDrpRetInExpr k = true → noDrpRetInExpr (emitDropChain drops k uid).1 = true) := by
  induction drops generalizing k uid with
  | nil => exact ⟨rfl, id, id⟩
  | cons d rest ih =>
    rcases d with ⟨n, t⟩
    unfold emitDropChain
    simp only [List.foldl_cons]
    have hRec := ih (.letVal s!"_drp_{uid}" .unit (.dropVal (.var n t) t) k) (uid + 1)
    have hNotDrp : isDrpRetName s!"_drp_{uid}" = false := notDrpRetName_drp_nat uid
    refine ⟨by simpa [emitDropChain, exprDiverges] using hRec.1,
      fun hN => hRec.2.1 (by simp [noDivergingLetRhs, exprDiverges, hN]),
      fun hE => hRec.2.2 ?_⟩
    simp only [noDrpRetInExpr, Bool.and_eq_true, Bool.not_eq_true']
    exact ⟨⟨hNotDrp, trivial⟩, hE⟩

private theorem wrapDropsAtExit_structural (drops : LiveSet) (e : CoreExpr) (uid : Nat)
    (hNotDiv : exprDiverges e = false) (hNoDiv : noDivergingLetRhs e = true)
    (hNoDrp : noDrpRetInExpr e = true) :
    exprDiverges (wrapDropsAtExit drops e uid).1 = false ∧
    noDivergingLetRhs (wrapDropsAtExit drops e uid).1 = true ∧
    noDrpRetInExpr (wrapDropsAtExit drops e uid).1 = true := by
  unfold wrapDropsAtExit
  split
  · exact ⟨hNotDiv, hNoDiv, hNoDrp⟩
  · split
    · rename_i a
      have hS := emitDropChain_structural drops.reverse (.atom a) uid
      exact ⟨by simpa [exprDiverges] using hS.1, hS.2.1 rfl, hS.2.2 rfl⟩
    · have hS := emitDropChain_structural drops.reverse (.atom (.var s!"_ret_{uid}" e.ty)) (uid + 1)
      have hNotRet : isDrpRetName s!"_ret_{uid}" = false := notDrpRetName_ret_nat uid
      refine ⟨by simpa [exprDiverges] using hS.1, ?_, ?_⟩
      · simp only [noDivergingLetRhs, Bool.and_eq_true, Bool.not_eq_true']
        exact ⟨⟨hNotDiv, hNoDiv⟩, hS.2.1 rfl⟩
      · simp only [noDrpRetInExpr, Bool.and_eq_true, Bool.not_eq_true']
        exact ⟨⟨hNotRet, hNoDrp⟩, hS.2.2 rfl⟩

private theorem insertDropsBranches_structural {fuel' : Nat} {prog : CoreProgram}
    {liveIn : LiveSet} {uid : Nat} {brs : List (Int × CoreExpr)}
    (ih : ∀ l u e, exprDepth e ≤ fuel' → noDrpRetInExpr e = true →
      let r := insertDropsExpr fuel' prog l u e
      exprDiverges r.1 = r.2.2.1 ∧ noDivergingLetRhs r.1 = true ∧ noDrpRetInExpr r.1 = true)
    (hDepth : ∀ kv ∈ brs, exprDepth kv.2 ≤ fuel')
    (hNoDrp : branchesNoDrpRet brs = true) :
    ∀ t ∈ (insertDropsBranches fuel' prog liveIn uid brs).1,
      exprDiverges t.2.1 = t.2.2.2 ∧ noDivergingLetRhs t.2.1 = true ∧ noDrpRetInExpr t.2.1 = true := by
  induction brs generalizing uid with
  | nil => intro _ h; cases h
  | cons kv rest ihB =>
    rcases kv with ⟨k, b⟩
    simp only [branchesNoDrpRet, Bool.and_eq_true] at hNoDrp
    unfold insertDropsBranches
    dsimp only
    generalize h1 : insertDropsExpr fuel' prog liveIn uid b = r1
    rcases r1 with ⟨b', l1, d1, u1⟩
    dsimp only
    intro t ht
    rcases List.mem_cons.mp ht with rfl | hT
    · have hRec := ih liveIn uid b (hDepth (k, b) (List.Mem.head _)) hNoDrp.1
      rw [h1] at hRec; exact hRec
    · exact ihB (uid := u1) (fun kv' hkv' => hDepth kv' (List.Mem.tail _ hkv')) hNoDrp.2 t hT

private theorem wrapCaseIntBranches_structural (commonLive : LiveSet) (uid : Nat)
    (processed : List (Int × CoreExpr × LiveSet × Bool))
    (hProc : ∀ t ∈ processed,
      exprDiverges t.2.1 = t.2.2.2 ∧ noDivergingLetRhs t.2.1 = true ∧ noDrpRetInExpr t.2.1 = true) :
    branchesNoDivLetRhs (wrapCaseIntBranches commonLive uid processed).1 = true ∧
    branchesNoDrpRet (wrapCaseIntBranches commonLive uid processed).1 = true ∧
    (branchesDiverge (wrapCaseIntBranches commonLive uid processed).1 = true ↔
      processed.filterMap (fun (_, _, l, d) => if d then none else some l) = []) := by
  induction processed generalizing uid with
  | nil =>
    simp [wrapCaseIntBranches, branchesNoDivLetRhs, branchesNoDrpRet, branchesDiverge]
  | cons hd rest ih =>
    rcases hd with ⟨k, b', lB, dB⟩
    have ⟨hDivB, hNoDivB, hNoDrpB⟩ := hProc (k, b', lB, dB) (List.Mem.head _)
    unfold wrapCaseIntBranches
    dsimp only
    cases hdB : dB with
    | true =>
      simp only [↓reduceIte, List.filterMap_cons_none]
      have ⟨hRN, hRE, hRD⟩ := ih uid (fun t ht => hProc t (List.Mem.tail _ ht))
      refine ⟨by simp [branchesNoDivLetRhs, hNoDivB, hRN],
        by simp [branchesNoDrpRet, hNoDrpB, hRE], ?_⟩
      simp only [branchesDiverge, hDivB, hdB, Bool.true_and]
      exact hRD
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      have hW := wrapDropsAtExit_structural (lB.filter (fun (n, _) => !(commonLive.any (·.1 == n))))
        b' uid (hDivB.trans hdB) hNoDivB hNoDrpB
      have ⟨hRN, hRE, _⟩ := ih (wrapDropsAtExit (lB.filter (fun (n, _) => !(commonLive.any (·.1 == n)))) b' uid).2
        (fun t ht => hProc t (List.Mem.tail _ ht))
      refine ⟨by simp [branchesNoDivLetRhs, hW.2.1, hRN],
        by simp [branchesNoDrpRet, hW.2.2, hRE], ?_⟩
      simp [branchesDiverge, hW.1]

/-- `insertDropsExpr` ALWAYS eliminates every diverging `let` RHS (`noDivergingLetRhs = true`),
    keeps `exprDiverges` synchronized with its `div` flag, and preserves `noDrpRetInExpr`! -/
theorem insertDropsExpr_structural (fuel : Nat) (prog : CoreProgram)
    (liveIn : LiveSet) (uid : Nat) (e : CoreExpr)
    (hDepth : exprDepth e ≤ fuel)
    (hNoDrp : noDrpRetInExpr e = true) :
    let r := insertDropsExpr fuel prog liveIn uid e
    exprDiverges r.1 = r.2.2.1 ∧ noDivergingLetRhs r.1 = true ∧ noDrpRetInExpr r.1 = true := by
  induction fuel generalizing liveIn uid e with
  | zero => cases e <;> simp [exprDepth] at hDepth
  | succ f' ih =>
    cases e with
    | letVal name ty rhs body =>
      simp only [exprDepth, Nat.max_def] at hDepth
      have hDRhs : exprDepth rhs ≤ f' := by split at hDepth <;> omega
      have hDBody : exprDepth body ≤ f' := by split at hDepth <;> omega
      simp only [noDrpRetInExpr, Bool.and_eq_true, Bool.not_eq_true'] at hNoDrp
      have hR := ih liveIn uid rhs hDRhs hNoDrp.1.2
      unfold insertDropsExpr; dsimp only
      generalize hRr : insertDropsExpr f' prog liveIn uid rhs = rR at hR ⊢
      rcases rR with ⟨rhs', lR, dR, u1⟩
      dsimp only at hR ⊢
      cases hdR : dR with
      | true =>
        simp only [↓reduceIte]
        rw [hdR] at hR; exact hR
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        rw [hdR] at hR
        let liveForBody := if prog.needsDrop ty then (name, ty) :: lR else lR
        have hB := ih liveForBody u1 body hDBody hNoDrp.2
        generalize hBr : insertDropsExpr f' prog liveForBody u1 body = rB at hB ⊢
        rcases rB with ⟨body', lB, dB, u2⟩
        dsimp only at hB ⊢
        cases hdB : dB with
        | true =>
          simp only [↓reduceIte]
          rw [hdB] at hB
          exact ⟨by simpa [exprDiverges] using hB.1,
            by simp [noDivergingLetRhs, hR.1, hR.2.1, hB.2.1],
            by simp [noDrpRetInExpr, hNoDrp.1.1, hR.2.2, hB.2.2]⟩
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte]
          rw [hdB] at hB
          cases hLive : lB.any (fun (n, _) => n == name) with
          | true =>
            simp only [↓reduceIte]
            have hW := wrapDropsAtExit_structural [(name, ty)] body' u2 hB.1 hB.2.1 hB.2.2
            exact ⟨by simpa [exprDiverges] using hW.1,
              by simp [noDivergingLetRhs, hR.1, hR.2.1, hW.2.1],
              by simp [noDrpRetInExpr, hNoDrp.1.1, hR.2.2, hW.2.2]⟩
          | false =>
            simp only [Bool.false_eq_true, ↓reduceIte]
            exact ⟨by simpa [exprDiverges] using hB.1,
              by simp [noDivergingLetRhs, hR.1, hR.2.1, hB.2.1],
              by simp [noDrpRetInExpr, hNoDrp.1.1, hR.2.2, hB.2.2]⟩
    | caseBool scrut onT onF resTy =>
      simp only [exprDepth, Nat.max_def] at hDepth
      have hDT : exprDepth onT ≤ f' := by split at hDepth <;> omega
      have hDF : exprDepth onF ≤ f' := by split at hDepth <;> omega
      simp only [noDrpRetInExpr, Bool.and_eq_true] at hNoDrp
      have hT := ih liveIn uid onT hDT hNoDrp.1
      unfold insertDropsExpr; dsimp only
      generalize hTr : insertDropsExpr f' prog liveIn uid onT = rT at hT ⊢
      rcases rT with ⟨t', lT, dT, u1⟩
      dsimp only at hT ⊢
      have hF := ih liveIn u1 onF hDF hNoDrp.2
      generalize hFr : insertDropsExpr f' prog liveIn u1 onF = rF at hF ⊢
      rcases rF with ⟨f', lF, dF, u2⟩
      dsimp only at hF ⊢
      cases hdT : dT <;> cases hdF : dF
      · rw [hdT] at hT; rw [hdF] at hF
        let commonLive := liveIn.filter fun (n, _) => lT.any (·.1 == n) && lF.any (·.1 == n)
        let extraT := lT.filter fun (n, _) => !(commonLive.any (·.1 == n))
        let extraF := lF.filter fun (n, _) => !(commonLive.any (·.1 == n))
        have hWt := wrapDropsAtExit_structural extraT t' u2 hT.1 hT.2.1 hT.2.2
        have hWf := wrapDropsAtExit_structural extraF f' (wrapDropsAtExit extraT t' u2).2 hF.1 hF.2.1 hF.2.2
        change exprDiverges (.caseBool scrut (wrapDropsAtExit extraT t' u2).1 (wrapDropsAtExit extraF f' (wrapDropsAtExit extraT t' u2).2).1 resTy) = false ∧
          noDivergingLetRhs (.caseBool scrut (wrapDropsAtExit extraT t' u2).1 (wrapDropsAtExit extraF f' (wrapDropsAtExit extraT t' u2).2).1 resTy) = true ∧
          noDrpRetInExpr (.caseBool scrut (wrapDropsAtExit extraT t' u2).1 (wrapDropsAtExit extraF f' (wrapDropsAtExit extraT t' u2).2).1 resTy) = true
        exact ⟨by simp [exprDiverges, hWt.1, hWf.1],
          by simp [noDivergingLetRhs, hWt.2.1, hWf.2.1],
          by simp [noDrpRetInExpr, hWt.2.2, hWf.2.2]⟩
      · simp only [Bool.false_eq_true, ↓reduceIte]
        rw [hdT] at hT; rw [hdF] at hF
        exact ⟨by simp [exprDiverges, hT.1, hF.1],
          by simp [noDivergingLetRhs, hT.2.1, hF.2.1],
          by simp [noDrpRetInExpr, hT.2.2, hF.2.2]⟩
      · simp only [↓reduceIte]
        rw [hdT] at hT; rw [hdF] at hF
        exact ⟨by simp [exprDiverges, hT.1, hF.1],
          by simp [noDivergingLetRhs, hT.2.1, hF.2.1],
          by simp [noDrpRetInExpr, hT.2.2, hF.2.2]⟩
      · simp only [Bool.and_self, ↓reduceIte]
        rw [hdT] at hT; rw [hdF] at hF
        exact ⟨by simp [exprDiverges, hT.1, hF.1],
          by simp [noDivergingLetRhs, hT.2.1, hF.2.1],
          by simp [noDrpRetInExpr, hT.2.2, hF.2.2]⟩
    | caseInt scrut brs defBr resTy =>
      simp only [exprDepth, Nat.max_def] at hDepth
      have hDBrs0 : exprBranchesDepth brs ≤ f' := by split at hDepth <;> omega
      have hDDef : exprDepth defBr ≤ f' := by split at hDepth <;> omega
      simp only [noDrpRetInExpr, Bool.and_eq_true] at hNoDrp
      have hBrDepth : ∀ kv ∈ brs, exprDepth kv.2 ≤ f' := by
        have hAux : ∀ (xs : List (Int × CoreExpr)), exprBranchesDepth xs ≤ f' → ∀ kv ∈ xs, exprDepth kv.2 ≤ f' := by
          intro xs
          induction xs with
          | nil => intro _ _ hm; cases hm
          | cons hd tl ihL =>
            intro hD kv hkv
            simp only [exprBranchesDepth, Nat.max_def] at hD
            rcases List.mem_cons.mp hkv with rfl | hT
            · split at hD <;> omega
            · exact ihL (by split at hD <;> omega) kv hT
        exact hAux brs hDBrs0
      have hProc := insertDropsBranches_structural (prog := prog) (liveIn := liveIn) (uid := uid)
        (fun l u e' hD hN => ih l u e' hD hN) hBrDepth hNoDrp.1
      unfold insertDropsExpr; dsimp only
      generalize hBrRes : insertDropsBranches f' prog liveIn uid brs = brRes at hProc ⊢
      rcases brRes with ⟨processed, u1⟩
      dsimp only at hProc ⊢
      have hDef := ih liveIn u1 defBr hDDef hNoDrp.2
      generalize hDefRes : insertDropsExpr f' prog liveIn u1 defBr = defRes at hDef ⊢
      rcases defRes with ⟨def', lDef, dDef, u2⟩
      dsimp only at hDef ⊢
      cases hNonDiv : ((processed.filterMap fun (_, _, l, d) => if d then none else some l) ++
          if dDef then [] else [lDef]) with
      | nil =>
        have hAppNil := List.append_eq_nil_iff.mp hNonDiv
        have hdDefT : dDef = true := by
          cases hd : dDef with
          | true => rfl
          | false => rw [hd] at hAppNil; simp at hAppNil
        have hRawDiv : branchesDiverge (processed.map (fun (k, e, _, _) => (k, e))) = true := by
          have hAux : ∀ (ps : List (Int × CoreExpr × LiveSet × Bool)),
              (∀ t ∈ ps, exprDiverges t.2.1 = t.2.2.2) →
              ps.filterMap (fun (_, _, l, d) => if d then none else some l) = [] →
              branchesDiverge (ps.map (fun (k, e, _, _) => (k, e))) = true := by
            intro ps
            induction ps with
            | nil => intro _ _; rfl
            | cons p rest ihP =>
              rcases p with ⟨k, e', l, d⟩
              intro hE hF
              cases hd : d with
              | false => simp [hd] at hF
              | true =>
                subst hd
                simp only [↓reduceIte, List.filterMap_cons_none] at hF
                have h1 := hE (k, e', l, true) (List.Mem.head _)
                simp only [List.map_cons, branchesDiverge, h1, Bool.true_and]
                exact ihP (fun t ht => hE t (List.Mem.tail _ ht)) hF
          exact hAux processed (fun t ht => (hProc t ht).1) hAppNil.1
        have hRawNoDiv : branchesNoDivLetRhs (processed.map (fun (k, e, _, _) => (k, e))) = true := by
          have hAux : ∀ (ps : List (Int × CoreExpr × LiveSet × Bool)),
              (∀ t ∈ ps, noDivergingLetRhs t.2.1 = true) →
              branchesNoDivLetRhs (ps.map (fun (k, e, _, _) => (k, e))) = true := by
            intro ps
            induction ps with
            | nil => intro _; rfl
            | cons p rest ihP =>
              rcases p with ⟨k, e', l, d⟩
              intro hE
              simp only [List.map_cons, branchesNoDivLetRhs, hE (k, e', l, d) (List.Mem.head _),
                ihP (fun t ht => hE t (List.Mem.tail _ ht)), Bool.and_self]
          exact hAux processed (fun t ht => (hProc t ht).2.1)
        have hRawNoDrp : branchesNoDrpRet (processed.map (fun (k, e, _, _) => (k, e))) = true := by
          have hAux : ∀ (ps : List (Int × CoreExpr × LiveSet × Bool)),
              (∀ t ∈ ps, noDrpRetInExpr t.2.1 = true) →
              branchesNoDrpRet (ps.map (fun (k, e, _, _) => (k, e))) = true := by
            intro ps
            induction ps with
            | nil => intro _; rfl
            | cons p rest ihP =>
              rcases p with ⟨k, e', l, d⟩
              intro hE
              simp only [List.map_cons, branchesNoDrpRet, hE (k, e', l, d) (List.Mem.head _),
                ihP (fun t ht => hE t (List.Mem.tail _ ht)), Bool.and_self]
          exact hAux processed (fun t ht => (hProc t ht).2.2)
        rw [hdDefT] at hDef
        exact ⟨by simp [exprDiverges, hRawDiv, hDef.1],
          by simp [noDivergingLetRhs, hRawNoDiv, hDef.2.1],
          by simp [noDrpRetInExpr, hRawNoDrp, hDef.2.2]⟩
      | cons firstL restLs =>
        let commonLive := liveIn.filter fun (n, _) =>
          (firstL :: restLs).all (fun ls => ls.any (·.1 == n))
        have ⟨hBrNoDiv, hBrNoDrp, hBrDivIff⟩ := wrapCaseIntBranches_structural commonLive u2 processed hProc
        cases hdDef : dDef with
        | true =>
          rw [hdDef] at hDef
          have hProcNonEmpty : processed.filterMap (fun (_, _, l, d) => if d then none else some l) ≠ [] := by
            intro hNil; rw [hNil, hdDef] at hNonDiv; simp at hNonDiv
          have hBrDivFalse : branchesDiverge (wrapCaseIntBranches commonLive u2 processed).1 = false := by
            cases hb : branchesDiverge (wrapCaseIntBranches commonLive u2 processed).1 with
            | false => rfl
            | true => exact absurd (hBrDivIff.mp hb) hProcNonEmpty
          change exprDiverges (.caseInt scrut (wrapCaseIntBranches commonLive u2 processed).1 def' resTy) = false ∧
            noDivergingLetRhs (.caseInt scrut (wrapCaseIntBranches commonLive u2 processed).1 def' resTy) = true ∧
            noDrpRetInExpr (.caseInt scrut (wrapCaseIntBranches commonLive u2 processed).1 def' resTy) = true
          exact ⟨by simp [exprDiverges, hBrDivFalse],
            by simp [noDivergingLetRhs, hBrNoDiv, hDef.2.1],
            by simp [noDrpRetInExpr, hBrNoDrp, hDef.2.2]⟩
        | false =>
          rw [hdDef] at hDef
          let extraDef := lDef.filter (fun (n, _) => !(commonLive.any (·.1 == n)))
          have hWd := wrapDropsAtExit_structural extraDef def' (wrapCaseIntBranches commonLive u2 processed).2 hDef.1 hDef.2.1 hDef.2.2
          change exprDiverges (.caseInt scrut (wrapCaseIntBranches commonLive u2 processed).1 (wrapDropsAtExit extraDef def' (wrapCaseIntBranches commonLive u2 processed).2).1 resTy) = false ∧
            noDivergingLetRhs (.caseInt scrut (wrapCaseIntBranches commonLive u2 processed).1 (wrapDropsAtExit extraDef def' (wrapCaseIntBranches commonLive u2 processed).2).1 resTy) = true ∧
            noDrpRetInExpr (.caseInt scrut (wrapCaseIntBranches commonLive u2 processed).1 (wrapDropsAtExit extraDef def' (wrapCaseIntBranches commonLive u2 processed).2).1 resTy) = true
          exact ⟨by simp [exprDiverges, hWd.1],
            by simp [noDivergingLetRhs, hBrNoDiv, hWd.2.1],
            by simp [noDrpRetInExpr, hBrNoDrp, hWd.2.2]⟩
    | trap _ _ => exact ⟨rfl, rfl, rfl⟩
    | atom _ | stringLit _ | unary _ _ _ | binary _ _ _ _
    | callDirect _ _ _ | callForeign _ _ _ | primCall _ _ _
    | makeClosure _ _ _ | callClosure _ _ _
    | makeTuple _ _ | tupleProj _ _ _
    | makeRecord _ _ _ | recordProj _ _ _ _ | recordSetInPlace _ _ _ _ _
    | makeCtor _ _ _ _ | ctorTag _ _ | ctorProj _ _ _ _ _
    | makeArray _ _ | arraySet _ _ _ _ | arraySwap _ _ _ _
    | borrowVal _ _ | takeOwned _ _ | cloneVal _ _ | dropVal _ _ | freeShallow _ =>
      exact ⟨rfl, rfl, rfl⟩

/-- **End-to-End Function-Level Memory-Safety Theorem (`hoistEarlyDropsFn_zero_leak_zero_double_free`):**
    Composes `insertFnDrops_zero_leak_zero_double_free` and `hoistEarlyDropsExprWith_heap_balanced`
    for the full compiler drop pipeline `hoistEarlyDropsFn prog (insertFnDrops prog fn)`:
    - Every affine-valid user function `fn` starts with all drop-requiring parameters live in reverse
      lexical order (`SlotState.empty`) and exits EVERY path with **empty heap `[]` (zero leaks)**,
      **empty lexical slot scope `[]` (zero escaping borrows)**, **zero double-frees**, **zero
      lexical use-after-free** (even across outer borrows & borrow-carrying containers), and
      **zero dangling local-borrow returns (`origins = []`)**! -/
theorem hoistEarlyDropsFn_zero_leak_zero_double_free (prog : CoreProgram) (fn : CoreFn)
    (S_out : SlotState) (P_out : SlotProv)
    (hUser : fn.isCompilerGenerated = false)
    (hDepth : exprDepth fn.body ≤ 8192)
    (hNd : ((fn.params.filter (fun (_, t) => prog.needsDrop t)).map Prod.fst).Nodup)
    (hNoRet : ∀ n ∈ (fn.params.filter (fun (_, t) => prog.needsDrop t)).map Prod.fst, notRetName n)
    (hNoDrpParams : ∀ n ∈ (fn.params.filter (fun (_, t) => prog.needsDrop t)).map Prod.fst, notDrpRetName n)
    (hNoDrpBody : noDrpRetInExpr fn.body = true)
    (hNoPartial : noConsumedIn (insertDropsExpr 8192 prog (fn.params.filter (fun (_, t) => prog.needsDrop t)).reverse 0 fn.body).2.1 S_out)
    (hNoLocalRet : P_out.origins = [])
    (hAff : AffineValid prog (fn.params.filter (fun (_, t) => prog.needsDrop t)).reverse SlotState.empty fn.body S_out P_out) :
    HeapBalanced prog (((fn.params.filter (fun (_, t) => prog.needsDrop t)).reverse).map Prod.fst) SlotState.empty
      (hoistEarlyDropsFn prog (insertFnDrops prog fn)).body []
      { slots := [], consumed := (stripDrpRet S_out).consumed }
      (if (insertDropsExpr 8192 prog (fn.params.filter (fun (_, t) => prog.needsDrop t)).reverse 0 fn.body).2.2.1
       then SlotProv.bottom else P_out) := by
  have hIns := insertFnDrops_zero_leak_zero_double_free prog fn S_out P_out
    hUser hDepth hNd hNoRet hNoPartial hNoLocalRet hAff
  have hUserIns : (insertFnDrops prog fn).isCompilerGenerated = false := by
    unfold insertFnDrops; simp [hUser]
  unfold hoistEarlyDropsFn
  simp only [hUserIns, Bool.false_eq_true, ↓reduceIte]
  unfold hoistEarlyDropsExpr
  let initLive := (fn.params.filter (fun (_, t) => prog.needsDrop t)).reverse
  have hSt := insertDropsExpr_structural 8192 prog initLive 0 fn.body hDepth hNoDrpBody
  have hInsStruct : noDivergingLetRhs (insertFnDrops prog fn).body = true ∧
      noDrpRetInExpr (insertFnDrops prog fn).body = true := by
    unfold insertFnDrops; simp only [hUser, Bool.false_eq_true, ↓reduceIte]
    cases hRes : insertDropsExpr 8192 prog initLive 0 fn.body with
    | mk b1 rest =>
      rcases rest with ⟨rem, div, u1⟩
      rw [hRes] at hSt; dsimp only at hSt ⊢
      cases div with
      | true => exact ⟨hSt.2.1, hSt.2.2⟩
      | false =>
        have hW := wrapDropsAtExit_structural rem b1 u1 hSt.1 hSt.2.1 hSt.2.2
        exact ⟨hW.2.1, hW.2.2⟩
  have hNoDrpH : noDrpRetInH (initLive.map Prod.fst) := by
    intro n hn
    dsimp only [initLive] at hn
    rw [List.map_reverse, List.mem_reverse] at hn
    exact hNoDrpParams n hn
  have hNoDrpEmpty : noDrpRetInState SlotState.empty := ⟨(fun _ h => by cases h), (fun _ h => by cases h)⟩
  have hHoist := (hoistEarlyDropsExprWith_heap_balanced (noHoist := []) hInsStruct.1 hInsStruct.2
    envCoversSlots_empty hNoDrpH hNoDrpEmpty hIns).2.2
  exact hHoist

/-- **End-to-End Closure-Level Memory-Safety Theorem (`hoistEarlyDropsClo_zero_leak_zero_double_free`):**
    Composes `insertCloDrops_zero_leak_zero_double_free` and `hoistEarlyDropsExprWith_heap_balanced`
    for lifted closure bodies under `hoistEarlyDropsClo prog (insertCloDrops prog clo)`! -/
theorem hoistEarlyDropsClo_zero_leak_zero_double_free (prog : CoreProgram) (clo : CoreClosureFn)
    (S_out : SlotState) (P_out : SlotProv)
    (hDepth : exprDepth clo.body ≤ 8192)
    (hNd : ((clo.params.filter (fun (_, t) => prog.needsDrop t)).map Prod.fst).Nodup)
    (hNoRet : ∀ n ∈ (clo.params.filter (fun (_, t) => prog.needsDrop t)).map Prod.fst, notRetName n)
    (hNoDrpParams : ∀ n ∈ (clo.params.filter (fun (_, t) => prog.needsDrop t)).map Prod.fst, notDrpRetName n)
    (hNoDrpBody : noDrpRetInExpr clo.body = true)
    (hNoPartial : noConsumedIn (insertDropsExpr 8192 prog (clo.params.filter (fun (_, t) => prog.needsDrop t)).reverse 0 clo.body).2.1 S_out)
    (hNoLocalRet : P_out.origins = [])
    (hAff : AffineValid prog (clo.params.filter (fun (_, t) => prog.needsDrop t)).reverse SlotState.empty clo.body S_out P_out) :
    HeapBalanced prog (((clo.params.filter (fun (_, t) => prog.needsDrop t)).reverse).map Prod.fst) SlotState.empty
      (hoistEarlyDropsClo prog (insertCloDrops prog clo)).body []
      { slots := [], consumed := (stripDrpRet S_out).consumed }
      (if (insertDropsExpr 8192 prog (clo.params.filter (fun (_, t) => prog.needsDrop t)).reverse 0 clo.body).2.2.1
       then SlotProv.bottom else P_out) := by
  have hIns := insertCloDrops_zero_leak_zero_double_free prog clo S_out P_out
    hDepth hNd hNoRet hNoPartial hNoLocalRet hAff
  unfold hoistEarlyDropsClo hoistEarlyDropsExpr
  dsimp only
  let initLive := (clo.params.filter (fun (_, t) => prog.needsDrop t)).reverse
  have hSt := insertDropsExpr_structural 8192 prog initLive 0 clo.body hDepth hNoDrpBody
  have hInsStruct : noDivergingLetRhs (insertCloDrops prog clo).body = true ∧
      noDrpRetInExpr (insertCloDrops prog clo).body = true := by
    unfold insertCloDrops; dsimp only
    cases hRes : insertDropsExpr 8192 prog initLive 0 clo.body with
    | mk b1 rest =>
      rcases rest with ⟨rem, div, u1⟩
      rw [hRes] at hSt; dsimp only at hSt ⊢
      cases div with
      | true => exact ⟨hSt.2.1, hSt.2.2⟩
      | false =>
        have hW := wrapDropsAtExit_structural rem b1 u1 hSt.1 hSt.2.1 hSt.2.2
        exact ⟨hW.2.1, hW.2.2⟩
  have hNoDrpH : noDrpRetInH (initLive.map Prod.fst) := by
    intro n hn
    dsimp only [initLive] at hn
    rw [List.map_reverse, List.mem_reverse] at hn
    exact hNoDrpParams n hn
  have hNoDrpEmpty : noDrpRetInState SlotState.empty := ⟨(fun _ h => by cases h), (fun _ h => by cases h)⟩
  have hHoist := (hoistEarlyDropsExprWith_heap_balanced (noHoist := []) hInsStruct.1 hInsStruct.2
    envCoversSlots_empty hNoDrpH hNoDrpEmpty hIns).2.2
  exact hHoist

end Xylem.Core

