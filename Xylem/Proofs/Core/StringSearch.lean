import Xylem.Core.Eval

/-! Interpretation of the pointwise byte predicate used by `Std.String`.
    These are Lean theorems about the interpreter, not additional HOL axioms.
    Natural indices represent the nonnegative offsets of the search laws. -/

namespace Xylem.Core.StringSearch

/-- The HOL length operation is shared by `String.length` and `StrSlice.len`.
    As in the entry-parameter VCs, the byte count must fit in a machine Int. -/
theorem byteLength (s : String) (fit : (s.toByteArray.size : Int) ≤ i64Max) :
    evalUnary .stringLength (.string s) .int = .ok (.int s.toByteArray.size) ∧
    evalUnary .strSliceLen (.strSlice s) .int = .ok (.int s.toByteArray.size) := by
  have lo : i64Min ≤ (s.toByteArray.size : Int) := by simp [i64Min]
  have checked : checkedI64 s.toByteArray.size = .ok s.toByteArray.size :=
    ite_eq_left (decide_eq_true (And.intro lo fit))
  simp only [evalUnary, String.toUTF8_eq_toByteArray, Int.ofNat_eq_natCast, checked, liftIntResult, and_self]

/-- The decimal parser interprets the observed bytes as unsigned integers. -/
theorem byteValue (b : UInt8) :
    evalUnary .byteToInt (.byte b.toNat) .int = .ok (.int b.toNat) := rfl

/-- Both HOL encodings of `String.byteAt` (owned and borrowed) read the
    corresponding UTF-8 byte, not a Unicode scalar. -/
theorem read (s : String) (i : Nat) (hi : i < s.toByteArray.size) :
    evalBinary .stringByteAt (.string s) (.int i) = .ok (.byte s.toByteArray[i].toNat) ∧
    evalBinary .strSliceByteAt (.strSlice s) (.int i) = .ok (.byte s.toByteArray[i].toNat) := by
  have h : i < s.toByteArray.data.size := hi
  simp only [evalBinary, String.toUTF8_eq_toByteArray, Int.ofNat_eq_natCast, Int.toNat_natCast,
    Array.getElem?_eq_getElem h, decide_eq_false (show ¬ (i : Int) < 0 by omega),
    decide_eq_false (show ¬ (i : Int) ≥ s.toByteArray.size by omega), Bool.false_or, Bool.false_eq_true, ↓reduceIte]
  exact ⟨rfl, rfl⟩

def MatchAt (h s : String) (k : Nat) : Prop :=
  k + s.toByteArray.size ≤ h.toByteArray.size ∧
  ∀ j : Nat, j < s.toByteArray.size →
    evalBinary .stringByteAt (.string h) (.int (k + j : Nat)) =
      evalBinary .stringByteAt (.string s) (.int j)

/-- The bounds matter: `extract` alone clips out-of-range offsets. -/
theorem matchAt_iff_extract (h s : String) (k : Nat) :
    MatchAt h s k ↔ k + s.toByteArray.size ≤ h.toByteArray.size ∧
      h.toByteArray.extract k (k + s.toByteArray.size) = s.toByteArray := by
  unfold MatchAt
  apply and_congr_right
  intro fit
  have size : (h.toByteArray.extract k (k + s.toByteArray.size)).size = s.toByteArray.size := by
    rw [ByteArray.size_extract]; omega
  constructor
  · intro eq
    apply ByteArray.ext_getElem size
    intro j hj hj'
    rw [ByteArray.getElem_extract]
    have x := eq j hj'
    rw [(read h _ (by omega)).1, (read s _ hj').1] at x
    apply UInt8.toNat_inj.mp
    simpa using x
  · intro eq j hj
    rw [(read h _ (by omega)).1, (read s _ hj).1]
    have hread : (h.toByteArray.extract k (k + s.toByteArray.size))[j]'(by omega) = s.toByteArray[j] := by
      simp only [eq]
    rw [ByteArray.getElem_extract] at hread
    rw [hread]

/-- A bytewise hit of an empty needle need not be at a boundary. The first and
    last hit are, as are *all* hits of a nonempty UTF-8 string. -/
theorem boundaries {h s : String} {k : Nat} (hit : MatchAt h s k)
    (which : 0 < s.toByteArray.size ∨ (∀ i, i < k → ¬MatchAt h s i) ∨ (∀ i, k < i → ¬MatchAt h s i)) :
    String.Pos.Raw.IsValid h ⟨k⟩ ∧ String.Pos.Raw.IsValid h ⟨k + s.toByteArray.size⟩ := by
  obtain ⟨fit, eq⟩ := (matchAt_iff_extract ..).mp hit
  have valid := (String.Pos.Raw.isValidUTF8_extract_iff (s := h) ⟨k⟩ ⟨k + s.toByteArray.size⟩
    (by rw [String.Pos.Raw.le_iff]; exact Nat.le_add_right ..)
    (by rw [String.Pos.Raw.le_iff]; exact fit)).mp (by simpa only [eq] using s.isValidUTF8)
  rcases valid with empty | done
  · have e : s.toByteArray.size = 0 := by injection empty; omega
    have any (i : Nat) (hi : i ≤ h.toByteArray.size) : MatchAt h s i :=
      ⟨by omega, fun _ hj => by omega⟩
    rw [e, Nat.add_zero, and_self]
    rcases which with pos | first | last
    · omega
    · have : ¬ 0 < k := fun hk => first 0 hk (any 0 (by omega))
      have : k = 0 := by omega
      subst k; exact String.Pos.Raw.isValid_zero
    · have : ¬ k < h.toByteArray.size := fun hk => last _ hk (any _ (by omega))
      have : k = h.toByteArray.size := by omega
      subst k; exact String.Pos.Raw.isValid_rawEndPos
  · exact done

private theorem leadByte (b : UInt8) : b.IsUTF8FirstByte → (b &&& 0xC0 != 0x80) = true := by
  revert b
  decide

-- The interpreter checks the endpoints explicitly and tests the top two
-- bits of every interior offset. Match the actual mask, not just decoding.
private theorem validOffset {s : String} {i : Nat} (ok : String.Pos.Raw.IsValid s ⟨i⟩) :
    (if (i : Int) == 0 || (i : Int) == (s.toByteArray.size : Int) then true
     else match s.toByteArray.data[i]? with
          | some b => b &&& 0xC0 != 0x80
          | none => false) = true := by
  rcases String.Pos.Raw.isValid_iff_isUTF8FirstByte.mp ok with e | ⟨h, b⟩
  · have : i = s.toByteArray.size := congrArg String.Pos.Raw.byteIdx e
    simp [this]
  · have hi : i < s.toByteArray.data.size := h
    rw [Array.getElem?_eq_getElem hi]
    split
    · rfl
    · exact leadByte _ b

theorem decode (s : String) : String.fromUTF8? s.toByteArray = some s := by
  rw [String.fromUTF8?, dite_eq_left s.isValidUTF8]
  rfl

/-- Both slice primitives check the same UTF-8 boundary mask. A proof that
    the extract decodes is not sufficient by itself for a zero-width range. -/
theorem checkedRange (prog : CoreProgram) (step : EvalStep) (ids : ContainerIds) (maybe : String)
    {h s : String} {i j : Nat} (left : String.Pos.Raw.IsValid h ⟨i⟩)
    (right : String.Pos.Raw.IsValid h ⟨j⟩) (order : i ≤ j)
    (eq : h.toByteArray.extract i j = s.toByteArray) :
    evalPrimCall prog step ids .stringSlice [.string h, .int i, .int j] .strSlice = .ok ids (.strSlice s) ∧
    evalPrimCall prog step ids .strSliceTrySub [.strSlice h, .int i, .int j] (.adt maybe) =
      .ok ids (.ctor maybe 1 [.strSlice s]) := by
  have fit : j ≤ h.toByteArray.size := right.le_rawEndPos
  have both (a b : Bool) (ha : a = true) (hb : b = true) : (!a || !b) ≠ true := by simp [ha, hb]
  have valid := both _ _ (validOffset left) (validOffset right)
  simp only [evalPrimCall, String.toUTF8_eq_toByteArray, Int.ofNat_eq_natCast, Int.toNat_natCast,
    decide_eq_false (show ¬ (i : Int) < 0 by omega), decide_eq_false (show ¬ (j : Int) < 0 by omega),
    decide_eq_false (show ¬ (j : Int) < (i : Int) by omega),
    decide_eq_false (show ¬ (i : Int) > h.toByteArray.size by omega),
    decide_eq_false (show ¬ (j : Int) > h.toByteArray.size by omega),
    Bool.false_or, Bool.false_eq_true, ↓reduceIte, eq, decode]
  exact ⟨ite_eq_right valid, ite_eq_right valid⟩

/-- `StrSlice.trySub` accepts the interval and returns the needle itself. -/
theorem matchedSlice (prog : CoreProgram) (step : EvalStep) (ids : ContainerIds) (maybe : String)
    {h s : String} {k : Nat} (hit : MatchAt h s k)
    (which : 0 < s.toByteArray.size ∨ (∀ i, i < k → ¬MatchAt h s i) ∨ (∀ i, k < i → ¬MatchAt h s i)) :
    evalPrimCall prog step ids .strSliceTrySub
      [.strSlice h, .int k, .int (k + s.toByteArray.size : Nat)] (.adt maybe) =
      .ok ids (.ctor maybe 1 [.strSlice s]) := by
  obtain ⟨fit, eq⟩ := (matchAt_iff_extract ..).mp hit
  obtain ⟨left, right⟩ := boundaries hit which
  exact (checkedRange prog step ids maybe left right (Nat.le_add_right ..) eq).2

end Xylem.Core.StringSearch
