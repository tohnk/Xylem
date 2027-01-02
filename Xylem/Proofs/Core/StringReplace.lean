import Xylem.Proofs.Core.StringRanges

/-! The meaning of the replace equations in `Std.String.hol`. The reference
    scan has no search function, accumulator or fuel. Input bytes are visited
    once as starting positions: copy one byte or consume a whole needle. -/
namespace Xylem.Core.StringReplace
open StringSearch StringRanges

def scan (h s r : ByteArray) (i : Nat) : ByteArray :=
  if i < h.size then
    if 0 < s.size ∧ i + s.size ≤ h.size ∧ h.extract i (i + s.size) = s then
      r ++ scan h s r (i + s.size)
    else
      h.extract i (i + 1) ++ scan h s r (i + 1)
  else ByteArray.empty
termination_by h.size - i
decreasing_by all_goals omega

/-- No earlier match: a single append of the gap has the same bytes as
    copying them individually. Interior scan positions need not be boundaries. -/
private theorem gap {h s : String} (r : ByteArray) {i k : Nat} (ik : i ≤ k) (fit : k ≤ h.toByteArray.size)
    (noHit : ∀ j, i ≤ j → j < k → ¬MatchAt h s j) :
    scan h.toByteArray s.toByteArray r i =
      h.toByteArray.extract i k ++ scan h.toByteArray s.toByteArray r k := by
  by_cases same : i = k
  · subst i; simp
  have miss := mt (matchAt_iff_extract h s i).mpr (noHit i (Nat.le_refl _) (by omega))
  rw [scan, ite_eq_left (show i < h.toByteArray.size by omega), ite_eq_right (fun p => miss p.2)]
  rw [gap r (show i + 1 ≤ k by omega) fit (fun j ij jk => noHit j (by omega) jk),
    ← ByteArray.append_assoc, ← ByteArray.extract_eq_extract_append_extract (i + 1) (by omega) (by omega)]
termination_by k - i

abbrev Loop := Nat → Nat → String → String

/-- Fix a haystack, needle and replacement. `find i` is the result of
    searching the full remaining window from `i`. We need just the forward
    directions of the two iff laws for `indexOfSliceFrom`. -/
structure Laws (h s r : String) (find : Nat → Option Nat) (run : Loop) (result : String) : Prop where
  none : ∀ i, 0 < s.toByteArray.size → i + s.toByteArray.size ≤ h.toByteArray.size → find i = .none →
    ∀ k, i ≤ k → k + s.toByteArray.size ≤ h.toByteArray.size → ¬MatchAt h s k
  first : ∀ i k, 0 < s.toByteArray.size → i + s.toByteArray.size ≤ h.toByteArray.size → find i = some k →
    i ≤ k ∧ MatchAt h s k ∧ ∀ j, i ≤ j → j < k → ¬MatchAt h s j
  short : ∀ i n acc, Boundary h i → h.toByteArray.size ≤ i + n → h.toByteArray.size < i + s.toByteArray.size →
    run i n acc = acc ++ part h i h.toByteArray.size
  miss : ∀ i n acc, Boundary h i → h.toByteArray.size ≤ i + n → 0 < s.toByteArray.size →
    i + s.toByteArray.size ≤ h.toByteArray.size → find i = .none →
    run i n acc = acc ++ part h i h.toByteArray.size
  step : ∀ i n acc k, Boundary h i → h.toByteArray.size ≤ i + n → 0 < s.toByteArray.size →
    i + s.toByteArray.size ≤ h.toByteArray.size → find i = some k →
    run i n acc = run (k + s.toByteArray.size) (n - 1) (acc ++ part h i k ++ r)
  entry : result = if s.toByteArray.size = 0 then h else run 0 h.toByteArray.size ""

private theorem loopEq {h s r find run result} (laws : Laws h s r find run result)
    (pos : 0 < s.toByteArray.size) (i n : Nat) (acc : String) (a : Boundary h i)
    (fuel : h.toByteArray.size ≤ i + n) :
    (run i n acc).toByteArray = acc.toByteArray ++ scan h.toByteArray s.toByteArray r.toByteArray i := by
  have le : i ≤ h.toByteArray.size := a.le_rawEndPos
  have finish (done : run i n acc = acc ++ part h i h.toByteArray.size)
      (absent : ∀ j, i ≤ j → j < h.toByteArray.size → ¬MatchAt h s j) :
      (run i n acc).toByteArray = acc.toByteArray ++ scan h.toByteArray s.toByteArray r.toByteArray i := by
    rw [done, String.toByteArray_append, bytes a (endpoints h).2 le,
      gap _ le (Nat.le_refl _) absent, scan, ite_eq_right (Nat.lt_irrefl _), ByteArray.append_empty]
  by_cases fits : i + s.toByteArray.size ≤ h.toByteArray.size
  · cases answer : find i with
    | none =>
      apply finish (laws.miss i n acc a fuel pos fits answer)
      exact fun j ij _ m => laws.none i pos fits answer j ij m.1 m
    | some k =>
      obtain ⟨ik, m, earlier⟩ := laws.first i k pos fits answer
      obtain ⟨b, c, _⟩ := hit m (.inl pos)
      have good := (matchAt_iff_extract ..).mp m
      have limit : k < h.toByteArray.size := by have := good.1; omega
      rw [laws.step i n acc k a fuel pos fits answer,
        loopEq laws pos _ _ _ c (by omega), String.toByteArray_append, String.toByteArray_append, bytes a b ik,
        gap _ ik (Nat.le_of_lt limit) earlier, scan.eq_1 _ _ _ k, ite_eq_left limit, ite_eq_left ⟨pos, good⟩,
        ByteArray.append_assoc, ByteArray.append_assoc]
  · apply finish (laws.short i n acc a fuel (by omega))
    intro j _ _ m; have := m.1; omega
termination_by n
decreasing_by omega

/-- Every solution gives exactly the left-to-right, non-overlapping scan.
    The empty needle copies the input rather than inserting between bytes. -/
theorem exactBytes {h s r find run result} (laws : Laws h s r find run result) :
    result.toByteArray = scan h.toByteArray s.toByteArray r.toByteArray 0 := by
  rw [laws.entry]
  split
  next empty =>
    let rec copy (i : Nat) (ok : i ≤ h.toByteArray.size) :
        scan h.toByteArray s.toByteArray r.toByteArray i = h.toByteArray.extract i h.toByteArray.size := by
      by_cases endPos : i = h.toByteArray.size
      · subst i; rw [scan, ite_eq_right (Nat.lt_irrefl _)]; simp
      have lt : i < h.toByteArray.size := by omega
      rw [scan, ite_eq_left lt, ite_eq_right (fun p => by have := p.1; omega), copy (i + 1) lt,
          ← ByteArray.extract_eq_extract_append_extract (i + 1) (by omega) lt]
    termination_by h.toByteArray.size - i
    decreasing_by omega
    rw [copy 0 (Nat.zero_le _), ByteArray.extract_zero_size]
  next nonempty =>
    rw [loopEq laws (by omega) _ _ _ (endpoints h).1 (by omega), String.toByteArray_empty, ByteArray.empty_append]

end Xylem.Core.StringReplace
