import Xylem.Proofs.Core.StringSplit

/-! A mathematical interpretation of `Std.Path.hol`. As in `StringSplit`,
    arrays denote lists. We use the exact character split already established
    there. The reference stack keeps its top at the *head*, unlike the code.
    No filesystem, symlinks or platform-specific rules enter the model. -/
namespace Xylem.Core.LexicalPath
open StringSearch StringRanges

def absolute (p : String) := p.toList.head? == some '/'

def pieces (p : String) := (p.toList.splitOn '/').map String.ofList

private def step (root : Bool) (st : List String) (x : String) : List String :=
  if x = "" ∨ x = "." then st
  else if x = ".." then
    match st with
    | [] => if root then [] else [".."]
    | y :: ys => if y = ".." then ".." :: st else ys
  else x :: st

private def render (root : Bool) (s : String) :=
  if root then "/" ++ s else if s = "" then "." else s

def normalize (p : String) : String :=
  let root := absolute p
  let st := (pieces p).foldl (step root) []
  render root ("/".intercalate st.reverse)

/-- The byte-prefix test in `isAbsolute_exact` really checks the first scalar. -/
theorem absolute_iff (p : String) : absolute p ↔ MatchAt p "/" 0 := by
  simp only [absolute, beq_iff_eq]
  constructor
  · intro h
    obtain ⟨cs, hcs⟩ := List.head?_eq_some_iff.mp h
    have eq : p = "/" ++ String.ofList cs := by
      rw [← String.ofList_toList (s := p), hcs, String.ofList_cons]; rfl
    rw [eq, matchAt_iff_extract, Nat.zero_add, String.toByteArray_append, ByteArray.size_append,
      ByteArray.extract_append_eq_left rfl]
    exact ⟨Nat.le_add_right .., rfl⟩
  · intro h
    obtain ⟨a, b, eq⟩ := hit h (.inl (by decide))
    have e := (endpoints p).2
    have all := adjacent a b e (Nat.zero_le _) h.1
    rw [eq, full] at all
    rw [← all, String.toList_append]; rfl

/-- Even empty pieces are slash-free. -/
private theorem separated (p : String) : ∀ x ∈ pieces p, '/' ∉ x.toList := by
  have aux (cs acc : List Char) (h : '/' ∉ acc) :
      ∀ w ∈ List.splitOnPPrepend (· == '/') cs acc, '/' ∉ w := by
    induction cs generalizing acc with
    | nil => simpa using h
    | cons c cs ih =>
      rw [List.splitOnPPrepend_cons_eq_ite]
      by_cases e : c = '/'
      · subst c
        have rest := ih [] (by simp)
        rw [List.splitOnPPrepend_nil_right] at rest
        simp [h]; exact rest
      · rw [ite_eq_right (fun b => e (eq_of_beq b))]
        exact ih _ (by simp [h, Ne.symm e])
  intro x hx
  obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hx
  rw [String.toList_ofList]
  rw [List.splitOn_eq_splitOnP, List.splitOnP_eq_splitOnPPrepend] at hw
  exact aux _ [] (by simp) w hw

/-- A surviving component is nonempty, slash-free and would be pushed
    again, not skipped or cancelled. Thus a relative `..` can survive only
    above other unmatched `..`s, and an absolute one never survives. -/
private inductive Stable (root : Bool) : List String → Prop where
  | nil : Stable root []
  | push {st x} : Stable root st → x ≠ "" → '/' ∉ x.toList →
      step root st x = x :: st → Stable root (x :: st)

private theorem Stable.advance {root st} (ok : Stable root st) {x} (h : '/' ∉ x.toList) :
    Stable root (step root st x) := by
  by_cases skip : x = "" ∨ x = "."
  · simpa [step, skip] using ok
  have push (e : step root st x = x :: st) : Stable root (step root st x) :=
    e.symm ▸ ok.push (fun e => skip (.inl e)) h e
  by_cases up : x = ".."
  · subst x
    cases st with
    | nil =>
      cases root
      · exact push rfl
      · exact .nil
    | cons y ys =>
      by_cases top : y = ".."
      · exact push (by simp [step, top])
      · cases ok with
        | push prior _ _ _ => simpa [step, top] using prior
  · exact push (by simp [step, skip, up])

private theorem stableFold (root : Bool) (xs st : List String) (sep : ∀ x ∈ xs, '/' ∉ x.toList)
    (ok : Stable root st) : Stable root (xs.foldl (step root) st) := by
  induction xs generalizing st with
  | nil => exact ok
  | cons x xs ih => exact ih _ (fun y h => sep y (by simp [h])) (ok.advance (sep x (by simp)))

private theorem Stable.replay {root st} (ok : Stable root st) :
    st.reverse.foldl (step root) [] = st := by
  induction ok with
  | nil => rfl
  | push _ _ _ pushed ih => rw [List.reverse_cons, List.foldl_append, ih]; exact pushed

private theorem Stable.names {root st} (ok : Stable root st) :
    ∀ x ∈ st.reverse, x ≠ "" ∧ '/' ∉ x.toList := by
  simp only [List.mem_reverse]
  induction ok with
  | nil => simp
  | push _ ne clean _ ih => simpa using And.intro (And.intro ne clean) ih

/-- With at least one kept name, joining introduces no leading slash,
    and splitting recovers the exact stack, not just its length. -/
private theorem joinPieces (xs : List String) (ne : xs ≠ [])
    (ok : ∀ x ∈ xs, x ≠ "" ∧ '/' ∉ x.toList) :
    let s := "/".intercalate xs
    s ≠ "" ∧ absolute s = false ∧ pieces s = xs := by
  have split : pieces ("/".intercalate xs) = xs := by
    have sep : ∀ u ∈ xs.map String.toList, '/' ∉ u := by
      intro u hu; obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hu; exact (ok x hx).2
    rw [pieces, String.toList_intercalate, show "/".toList = ['/'] by rfl,
      List.splitOn_intercalate '/' sep (by simpa), List.map_map]
    simp [Function.comp_def]
  refine ⟨?_, ?_, split⟩
  all_goals
    obtain ⟨x, rest, rfl⟩ := List.exists_cons_of_ne_nil ne
    obtain ⟨hx, clean⟩ := ok x (by simp)
    obtain ⟨c, cs, eq⟩ := List.exists_cons_of_ne_nil (show x.toList ≠ [] from
      fun e => hx (String.toList_inj.mp e))
    have different : c ≠ '/' := fun e => clean (by simp [eq, e])
    cases rest <;> simp [absolute, String.intercalate_cons_cons, eq, hx, different, ← String.toList_inj (s₂ := "")]

private theorem replayRendered (root : Bool) (st : List String) (ok : Stable root st) :
    let s := render root ("/".intercalate st.reverse)
    absolute s = root ∧ (pieces s).foldl (step (absolute s)) [] = st := by
  by_cases empty : st = []
  · subst st; cases root <;> decide
  obtain ⟨ne, rel, split⟩ := joinPieces st.reverse (by simpa) ok.names
  have abs (s : String) : absolute ("/" ++ s) = true := by rw [absolute, String.toList_append]; rfl
  have prefixPieces (s : String) : pieces ("/" ++ s) = "" :: pieces s := by
    simp [pieces, String.toList_append, show "/".toList = ['/'] by rfl, List.splitOn_cons_eq_ite_modifyHead]
  cases root
  · simp [render, ne, rel, split, ok.replay]
  · simp [render, abs, prefixPieces, split, show step true [] "" = [] by rfl, ok.replay]

theorem stable (p : String) : absolute (normalize p) = absolute p ∧ normalize (normalize p) = normalize p := by
  obtain ⟨same, again⟩ := replayRendered (absolute p) _ (stableFold _ _ [] (separated p) .nil)
  refine ⟨same, ?_⟩
  conv => lhs; unfold normalize; dsimp only; rw [again, same]
  rfl

/-- `normLoop` at a fixed split and root flag. We only need the
    specialization to a scan of the whole remaining suffix. `st ++ [x]`
    is the model of `Array.push st x`. -/
abbrev Loop := Nat → Nat → List String → List String

structure LoopLaws (xs : List String) (root : Bool) (run : Loop) : Prop where
  done : ∀ st, run xs.length 0 st = st
  skip : ∀ i n st (hi : i < xs.length), i + (n+1) = xs.length → xs[i] = "" ∨ xs[i] = "." →
    run i (n+1) st = run (i+1) n st
  name : ∀ i n st (hi : i < xs.length), i + (n+1) = xs.length → xs[i] ≠ "" → xs[i] ≠ "." → xs[i] ≠ ".." →
    run i (n+1) st = run (i+1) n (st ++ [xs[i]])
  emptyUp : ∀ i n (hi : i < xs.length), i + (n+1) = xs.length → xs[i] = ".." →
    run i (n+1) [] = run (i+1) n (if root then [] else [".."])
  moreUp : ∀ i n st (hi : i < xs.length), i + (n+1) = xs.length → xs[i] = ".." →
    run i (n+1) (st ++ [".."]) = run (i+1) n (st ++ [".."] ++ [".."])
  pop : ∀ i n st x (hi : i < xs.length), i + (n+1) = xs.length → xs[i] = ".." → x ≠ ".." →
    run i (n+1) (st ++ [x]) = run (i+1) n st

private theorem loopEq {xs root run} (laws : LoopLaws xs root run) (i n : Nat) (st : List String)
    (len : i + n = xs.length) :
    run i n st.reverse = ((xs.drop i).foldl (step root) st).reverse := by
  induction n generalizing i st with
  | zero =>
    rw [Nat.add_zero] at len; subst i; rw [laws.done, List.drop_length]; rfl
  | succ n ih =>
    have hi : i < xs.length := by omega
    rw [List.drop_eq_getElem_cons hi, List.foldl_cons, ← ih _ _ (by omega)]
    by_cases skip : xs[i] = "" ∨ xs[i] = "."
    · simpa [step, skip] using laws.skip i n st.reverse hi len skip
    by_cases up : xs[i] = ".."
    · cases st with
      | nil => cases root <;> simpa [step, up] using laws.emptyUp i n hi len up
      | cons x st =>
        by_cases top : x = ".."
        · subst x; simpa [step, up] using laws.moreUp i n st.reverse hi len up
        · simpa [step, up, top] using laws.pop i n st.reverse x hi len up top
    · simpa [step, skip, up] using laws.name i n st.reverse hi len (fun e => skip (.inl e))
        (fun e => skip (.inr e)) up

/-- The public `Std.String.join_empty` and `join_push` equations at "/". -/
structure JoinLaws (join : List String → String) : Prop where
  empty : join [] = ""
  push : ∀ xs x, join (xs ++ [x]) = if xs = [] then x else join xs ++ "/" ++ x

private theorem joinEq {join} (laws : JoinLaws join) (xs : List String) :
    join xs.reverse = "/".intercalate xs.reverse := by
  induction xs with
  | nil => simpa using laws.empty
  | cons x xs ih =>
    rw [List.reverse_cons, laws.push, ih]
    split
    next e => simp [e]
    next ne => rw [String.intercalate_append_of_ne_nil ne (by simp), String.intercalate_singleton]

/-- `isAbsolute_exact`, `normalizedParts_init` and the two render laws,
    using `StringSplit.exactSegments` for the sequence passed to `run`.
    The HOL test `String.length joined = 0` is byte length, not code points. -/
structure Laws (isAbs : String → Bool) (join : List String → String) (norm : String → String) : Prop where
  prefixTest : ∀ p, isAbs p ↔ MatchAt p "/" 0
  joinLaws : JoinLaws join
  compute : ∀ p, ∃ run, LoopLaws (pieces p) (isAbs p) run ∧
    let s := join (run 0 (pieces p).length [])
    norm p = if isAbs p then (if s.toByteArray.size = 0 then "/" else "/" ++ s)
             else (if s.toByteArray.size = 0 then "." else s)

variable {isAbs join norm} (laws : Laws isAbs join norm)
include laws

theorem exact (p : String) : norm p = normalize p := by
  obtain ⟨run, loop, out⟩ := laws.compute p
  have same : isAbs p = absolute p := Bool.eq_iff_iff.mpr ((laws.prefixTest p).trans (absolute_iff p).symm)
  have runEq := loopEq loop 0 (pieces p).length [] (by simp)
  simp only [List.reverse_nil, List.drop_zero] at runEq
  dsimp only at out
  rw [out, runEq, joinEq laws.joinLaws, same]
  simp only [normalize, render, String.size_toByteArray, String.utf8ByteSize_eq_zero_iff]
  split <;> simp_all only [↓reduceIte]
  split
  next e => rw [e, String.append_empty]
  rfl

/-- Consequence for *any* operations obeying the checked equations. -/
theorem idempotent (p : String) : norm (norm p) = norm p := by
  rw [exact laws, exact laws, (stable p).2]

theorem preservesAbsolute (p : String) : isAbs (norm p) = isAbs p := by
  apply Bool.eq_iff_iff.mpr
  rw [exact laws, laws.prefixTest, laws.prefixTest, ← absolute_iff, ← absolute_iff, (stable p).1]

end Xylem.Core.LexicalPath
