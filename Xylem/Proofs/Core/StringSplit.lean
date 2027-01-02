import Xylem.Proofs.Core.StringRanges

/-! Exactness of the split equations. The byte scan advances *one byte* on
    a non-match, whereas `List.splitOn` consumes a whole Unicode scalar.
    Show that the intervening continuation bytes cannot be delimiters. -/
namespace Xylem.Core.StringSplit
open StringRanges

abbrev width (c : Char) := (String.singleton c).toByteArray.size
abbrev Loop := Nat → Nat → Nat → List String → List String

/-- `split_init`, `splitLoop_done`, `splitLoop_hit`, `splitLoop_skip` at
    nonnegative offsets, with array push interpreted as snoc. -/
structure Laws (s : String) (c : Char) (matchesAt : Nat → Prop) (run : Loop) (result : List String) : Prop where
  entry : result = run 0 0 s.toByteArray.size []
  done : ∀ i n acc, Boundary s i → run i s.toByteArray.size n acc = acc ++ [part s i s.toByteArray.size]
  hit : ∀ i p n acc, Boundary s i → i ≤ p → p < s.toByteArray.size → s.toByteArray.size ≤ p + n → matchesAt p →
    run i p n acc = run (p + width c) (p + width c) (n - 1) (acc ++ [part s i p])
  skip : ∀ i p n acc, Boundary s i → i ≤ p → p < s.toByteArray.size → s.toByteArray.size ≤ p + n → ¬matchesAt p →
    run i p n acc = run i (p + 1) (n - 1) acc

private theorem skipTo {s c matchesAt run result} (laws : Laws s c matchesAt run result)
    {i p k n : Nat} (acc : List String) (a : Boundary s i) (ip : i ≤ p) (pk : p ≤ k)
    (fit : k ≤ s.toByteArray.size) (fuel : s.toByteArray.size ≤ p + n)
    (absent : ∀ j, p ≤ j → j < k → ¬matchesAt j) :
    run i p n acc = run i k (n - (k - p)) acc := by
  by_cases endPos : p = k
  · subst p; simp
  rw [laws.skip i p n acc a ip (by omega) fuel (absent p (by omega) (by omega)),
    skipTo laws acc a (show i ≤ p + 1 by omega) (show p + 1 ≤ k by omega) fit (by omega)
      (fun j pj jk => absent j (by omega) jk), show n - 1 - (k - (p + 1)) = n - (k - p) by omega]
termination_by k - p

/-- No valid interior offset in a slice that consists of a single scalar. -/
private theorem interior {s : String} {x : Char} {p j : Nat} (start : Boundary s p)
    (stop : Boundary s (p + width x)) (one : part s p (p + width x) = String.singleton x)
    (lo : p < j) (hi : j < p + width x) : ¬Boundary s j := by
  intro bad
  have raw := bytes start stop (Nat.le_add_right ..)
  rw [one] at raw
  have middle : Boundary (String.singleton x) (j - p) := by
    apply String.Pos.Raw.isValid_iff_isValidUTF8_extract_zero.mpr
    refine ⟨show j - p ≤ width x by omega, ?_⟩
    change ((String.singleton x).toByteArray.extract 0 (j - p)).IsValidUTF8
    rw [raw, ByteArray.extract_extract, Nat.add_zero, Nat.add_sub_of_le (Nat.le_of_lt lo), Nat.min_eq_left (Nat.le_of_lt hi),
      ← bytes start bad (Nat.le_of_lt lo)]
    exact String.isValidUTF8 _
  have small := String.Pos.Raw.isValid_singleton.mp middle
  have sz : width x = x.utf8Size := by rw [width, String.size_toByteArray, String.utf8ByteSize_singleton]
  rcases small with eq | eq
  · have : j - p = 0 := congrArg String.Pos.Raw.byteIdx eq; omega
  · change j - p = x.utf8Size at eq; omega

def reads (prog : CoreProgram) (step : EvalStep) (ids : ContainerIds) (maybe : String)
    (s : String) (c : Char) (p : Nat) : Prop :=
  evalPrimCall prog step ids .strSliceCharAt [.strSlice s, .int p] (.adt maybe) =
    .ok ids (.ctor maybe 1 [.char c])

variable {prog : CoreProgram} {step : EvalStep} {ids : ContainerIds} {maybe : String}

private theorem leading {s : String} {p : Nat} {x : Char} {xs : List Char} (b : Boundary s p)
    (suffix : (part s p s.toByteArray.size).toList = x :: xs) : reads prog step ids maybe s x p := by
  have le : p ≤ s.toByteArray.size := b.le_rawEndPos
  have lt : p < s.toByteArray.size := by
    by_cases eq : p = s.toByteArray.size
    · subst p; rw [point b, String.toList_empty] at suffix; contradiction
    · omega
  have dec := StringSearch.decode (part s p s.toByteArray.size)
  rw [bytes b (endpoints s).2 le] at dec
  simp only [reads, evalPrimCall, String.toUTF8_eq_toByteArray, Int.ofNat_eq_natCast, Int.toNat_natCast,
    decide_eq_false (show ¬ (p : Int) < 0 by omega),
    decide_eq_false (show ¬ (p : Int) ≥ s.toByteArray.size by omega),
    Bool.false_or, Bool.false_eq_true, ↓reduceIte, dec, Option.bind_some, suffix]
  rfl

private theorem loopEq {s delim run result} (laws : Laws s delim (reads prog step ids maybe s delim) run result)
    (xs : List Char) (i p n : Nat) (acc : List String) (a : Boundary s i) (b : Boundary s p)
    (ip : i ≤ p) (fuel : s.toByteArray.size ≤ p + n) (suffix : (part s p s.toByteArray.size).toList = xs) :
    run i p n acc = acc ++ (List.splitOnPPrepend (· == delim) xs (part s i p).toList.reverse).map String.ofList := by
  have endOk := (endpoints s).2
  induction xs generalizing i p n acc with
  | nil =>
    have le : p ≤ s.toByteArray.size := b.le_rawEndPos
    have empty : part s p s.toByteArray.size = "" := String.toList_inj.mp suffix
    have sz := congrArg ByteArray.size (bytes b endOk le)
    rw [empty, String.toByteArray_empty, ByteArray.size_empty, ByteArray.size_extract] at sz
    have : p = s.toByteArray.size := by omega
    subst p; rw [laws.done i n acc a]; simp
  | cons x xs ih =>
    have read : reads prog step ids maybe s x p := leading b suffix
    obtain ⟨_, bound, _, stop, one⟩ := charHit prog step ids maybe (s := s) (c := x) (i := p) read
    simp only [Int.toNat_natCast] at bound stop one
    change p + width x ≤ s.toByteArray.size at bound
    change Boundary s (p + width x) at stop
    change part s p (p + width x) = String.singleton x at one
    have positive : 0 < width x := by rw [width, String.size_toByteArray, String.utf8ByteSize_singleton]; exact x.utf8Size_pos
    have tail : (part s (p + width x) s.toByteArray.size).toList = xs := by
      rw [← adjacent b stop endOk (Nat.le_add_right ..) bound, one, String.toList_append, String.toList_singleton,
        List.singleton_append, List.cons.injEq] at suffix
      exact suffix.2
    rw [List.splitOnPPrepend_cons_eq_ite]
    by_cases eq : x = delim
    · subst x
      rw [ite_eq_left (beq_self_eq_true delim), laws.hit i p n acc a ip (by omega) fuel read,
        ih _ _ _ _ stop stop (Nat.le_refl _) (by omega) tail]
      rw [point stop]; simp
    · have absent (j : Nat) (pj : p ≤ j) (jk : j < p + width x) : ¬reads prog step ids maybe s delim j := by
        intro other
        by_cases atStart : j = p
        · subst j; exact eq (by simpa using read.symm.trans other)
        have b' := (charHit prog step ids maybe (s := s) (c := delim) (i := j) other).2.2.1
        rw [Int.toNat_natCast] at b'
        exact interior b stop one (by omega) jk b'
      rw [ite_eq_right (fun h => eq (eq_of_beq h)), skipTo laws acc a ip (Nat.le_add_right ..) bound fuel absent,
        ih _ _ _ _ a stop (by omega) (by omega) tail,
        ← adjacent a b stop ip (Nat.le_add_right ..), one, String.toList_append, String.toList_singleton]
      simp

/-- Equality to the ordinary character-list specification, including leading,
    trailing and adjacent empty pieces. No limit on delimiter width. -/
theorem exactSegments {s delim run result} (laws : Laws s delim (reads prog step ids maybe s delim) run result) :
    result = (s.toList.splitOn delim).map String.ofList := by
  have a := (endpoints s).1
  rw [laws.entry, loopEq laws s.toList _ _ _ _ a a (Nat.le_refl _) (by omega) (by rw [full])]
  simp [point a, List.splitOn_eq_splitOnP]

end Xylem.Core.StringSplit
