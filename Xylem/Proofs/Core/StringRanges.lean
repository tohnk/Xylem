import Xylem.Proofs.Core.StringSearch

/-! Interpretation of the HOL string range rules. Only valid ranges are
    observable here. A string and a view have the same sequence of bytes. -/
namespace Xylem.Core.StringRanges
open StringSearch

theorem views (s : String) :
    evalUnary .stringAsSlice (.string s) .strSlice = .ok (.strSlice s) ∧
    evalUnary .strSliceToString (.strSlice s) .string = .ok (.string s) := ⟨rfl, rfl⟩

theorem append (s t : String) :
    evalBinary .stringAppend (.string s) (.string t) = .ok (.string (s ++ t)) ∧
    evalBinary .stringAppendSlice (.string s) (.strSlice t) = .ok (.string (s ++ t)) := ⟨rfl, rfl⟩

theorem appendLaws (s t u : String) :
    "" ++ s = s ∧ s ++ "" = s ∧ s ++ (t ++ u) = (s ++ t) ++ u :=
  ⟨String.empty_append, String.append_empty, String.append_assoc.symm⟩

abbrev Boundary (s : String) (i : Nat) := String.Pos.Raw.IsValid s ⟨i⟩

theorem endpoints (s : String) : Boundary s 0 ∧ Boundary s s.toByteArray.size :=
  ⟨String.Pos.Raw.isValid_zero, String.Pos.Raw.isValid_rawEndPos⟩

/-- The default is not part of the specification: we only use `part` where
    the extract decodes and its endpoints are known to be valid. -/
def part (s : String) (i j : Nat) := (String.fromUTF8? (s.toByteArray.extract i j)).getD ""

theorem bytes {s : String} {i j : Nat} (a : Boundary s i) (b : Boundary s j) (order : i ≤ j) :
    (part s i j).toByteArray = s.toByteArray.extract i j := by
  have ok : (s.toByteArray.extract i j).IsValidUTF8 :=
    (String.Pos.Raw.isValidUTF8_extract_iff (s := s) ⟨i⟩ ⟨j⟩ order b.le_rawEndPos).mpr (.inr ⟨a, b⟩)
  rw [part, String.fromUTF8?, dite_eq_left ok]
  rfl

theorem sub (prog : CoreProgram) (step : EvalStep) (ids : ContainerIds) (maybe : String)
    {s : String} {i j : Nat} (a : Boundary s i) (b : Boundary s j) (order : i ≤ j) :
    evalPrimCall prog step ids .stringSlice [.string s, .int i, .int j] .strSlice =
      .ok ids (.strSlice (part s i j)) ∧
    evalPrimCall prog step ids .strSliceTrySub [.strSlice s, .int i, .int j] (.adt maybe) =
      .ok ids (.ctor maybe 1 [.strSlice (part s i j)]) :=
  checkedRange prog step ids maybe a b order (bytes a b order).symm

/-- `String.slice` and `StrSlice.sub` have the same interpreter semantics
    even on invalid inputs. Only the receiver representation differs. -/
theorem subView (prog : CoreProgram) (step : EvalStep) (ids : ContainerIds)
    (s : String) (i j : Int) :
    evalPrimCall prog step ids .strSliceSub [.strSlice s, .int i, .int j] .strSlice =
      evalPrimCall prog step ids .stringSlice [.string s, .int i, .int j] .strSlice := rfl

theorem partLength {s : String} {i j : Nat} (a : Boundary s i) (b : Boundary s j) (order : i ≤ j) :
    (part s i j).toByteArray.size = j - i := by
  have hj : j ≤ s.toByteArray.size := b.le_rawEndPos
  rw [bytes a b order, ByteArray.size_extract]; omega

theorem partRead {s : String} {i j k : Nat} (a : Boundary s i) (b : Boundary s j) (order : i ≤ j) (hk : k < j - i) :
    evalBinary .stringByteAt (.string (part s i j)) (.int k) =
      evalBinary .stringByteAt (.string s) (.int (i + k : Nat)) := by
  have hj : j ≤ s.toByteArray.size := b.le_rawEndPos
  rw [(read _ _ (by rw [partLength a b order]; exact hk)).1, (read _ _ (by omega)).1]
  simp only [bytes a b order, ByteArray.getElem_extract]

theorem full (s : String) : part s 0 s.toByteArray.size = s := by
  rw [part, ByteArray.extract_zero_size, decode]; rfl

theorem point {s : String} {i : Nat} (a : Boundary s i) : part s i i = "" := by
  rw [← String.toByteArray_inj, bytes a a (Nat.le_refl _), String.toByteArray_empty]
  simp

theorem adjacent {s : String} {i j k : Nat} (a : Boundary s i) (b : Boundary s j) (c : Boundary s k)
    (ij : i ≤ j) (jk : j ≤ k) : part s i j ++ part s j k = part s i k := by
  rw [← String.toByteArray_inj, String.toByteArray_append, bytes a b ij, bytes b c jk, bytes a c (Nat.le_trans ij jk)]
  exact (ByteArray.extract_eq_extract_append_extract j ij jk).symm

/-- A complete byte match at an arbitrary offset is sufficient only for a
    nonempty needle; an empty one needs the additional endpoint condition. -/
theorem hit {h s : String} {i : Nat} (m : MatchAt h s i)
    (which : 0 < s.toByteArray.size ∨ i = 0 ∨ i + s.toByteArray.size = h.toByteArray.size) :
    Boundary h i ∧ Boundary h (i + s.toByteArray.size) ∧ part h i (i + s.toByteArray.size) = s := by
  obtain ⟨a, b⟩ := boundaries m (by
    rcases which with pos | start | last
    · exact .inl pos
    · exact .inr (.inl (by intros; omega))
    · right; right; intro j hj other; have := other.1; omega)
  exact ⟨a, b, String.toByteArray_inj.mp ((bytes a b (Nat.le_add_right ..)).trans ((matchAt_iff_extract ..).mp m).2)⟩

private theorem asciiBytes (b : UInt8) : b.toNat < 128 →
    (String.singleton (Char.ofNat b.toNat)).toByteArray = ⟨#[b]⟩ := by
  revert b
  decide

/-- An in-range ASCII byte is a complete, single-byte UTF-8 match. -/
theorem ascii {s : String} {i n : Nat} (hi : i < s.toByteArray.size) (hn : n < 128)
    (observed : evalBinary .stringByteAt (.string s) (.int i) = .ok (.byte n)) :
    Boundary s i ∧ Boundary s (i + 1) := by
  rw [(read s i hi).1] at observed
  have value : s.toByteArray[i].toNat = n := by simpa using observed
  let c := String.singleton (Char.ofNat n)
  have enc : c.toByteArray = ⟨#[s.toByteArray[i]]⟩ := by
    unfold c; rw [← value]; exact asciiBytes _ (by omega)
  have one : c.toByteArray.size = 1 := by rw [enc]; rfl
  have matchAt : MatchAt s c i := by
    apply (matchAt_iff_extract ..).mpr
    rw [one, enc]
    refine ⟨hi, ByteArray.ext_getElem ?_ ?_⟩
    · rw [ByteArray.size_extract]; change min _ _ - i = 1; omega
    · intro j hj hj'
      change j < 1 at hj'; have : j = 0 := by omega
      subst j; rw [ByteArray.getElem_extract]; rfl
  have h := boundaries matchAt (.inl (by omega))
  rwa [one] at h

/-- `holAtomBounds?` may use these bounds even for an unknown character. -/
theorem codePoint (c : Char) :
    evalUnary .charToInt (.char c) .int = .ok (.int c.toNat) ∧ 0 ≤ (c.toNat : Int) ∧ (c.toNat : Int) ≤ 0x10FFFF := by
  have valid : c.toNat < 0xD800 ∨ 0xDFFF < c.toNat ∧ c.toNat < 0x110000 := c.valid
  exact ⟨rfl, by omega, by omega⟩

theorem charWidth (c : Char) :
    evalUnary .charToInt (.char c) .int = .ok (.int c.toNat) ∧
    evalBinary .stringPushChar (.string "") (.char c) = .ok (.string (String.singleton c)) ∧
    (if (c.toNat : Int) ≤ 127 then 1 else if (c.toNat : Int) ≤ 2047 then 2 else
     if (c.toNat : Int) ≤ 65535 then 3 else 4 : Nat) = (String.singleton c).toByteArray.size := by
  refine ⟨rfl, ?_, ?_⟩
  · rw [← String.empty_append (s := String.singleton c), ← String.push_eq_append]; rfl
  · simp only [UInt32.toNat_ofNatLT, String.size_toByteArray, String.utf8ByteSize_singleton,
      Char.utf8Size, Char.toNat, UInt32.le_iff_toNat_le]
    repeat' first | omega | split

private theorem charExtract {s rest : String} {i : Nat} {c : Char}
    (fit : i < s.toByteArray.size) (suffixBytes : s.toByteArray.extract i s.toByteArray.size = rest.toByteArray)
    (head : rest.toList.head? = some c) : MatchAt s (String.singleton c) i := by
  obtain ⟨cs, hcs⟩ := List.head?_eq_some_iff.mp head
  have eq : rest = String.singleton c ++ String.ofList cs := by
    rw [← String.ofList_toList (s := rest), hcs, String.ofList_cons]
  rw [eq, String.toByteArray_append] at suffixBytes
  have sz := congrArg ByteArray.size suffixBytes
  rw [ByteArray.size_append, ByteArray.size_extract] at sz
  have le : i + (String.singleton c).toByteArray.size ≤ s.toByteArray.size := by omega
  refine (matchAt_iff_extract ..).mpr ⟨le, ?_⟩
  have h := congrArg (fun b => ByteArray.extract b 0 (String.singleton c).toByteArray.size) suffixBytes
  rwa [ByteArray.extract_extract, Nat.add_zero, Nat.min_eq_left le, ByteArray.extract_append_eq_left rfl] at h

/-- Connect the interpreter's checked suffix decoder, not an idealized
    character index, to the byte interval consumed by a split delimiter. -/
theorem charHit (prog : CoreProgram) (step : EvalStep) (ids : ContainerIds) (maybe : String)
    {s : String} {i : Int} {c : Char}
    (read : evalPrimCall prog step ids .strSliceCharAt [.strSlice s, .int i] (.adt maybe) =
      .ok ids (.ctor maybe 1 [.char c])) :
    0 ≤ i ∧ i.toNat + (String.singleton c).toByteArray.size ≤ s.toByteArray.size ∧
    Boundary s i.toNat ∧ Boundary s (i.toNat + (String.singleton c).toByteArray.size) ∧
    part s i.toNat (i.toNat + (String.singleton c).toByteArray.size) = String.singleton c := by
  simp only [evalPrimCall, String.toUTF8_eq_toByteArray, Int.ofNat_eq_natCast] at read
  split at read
  · simp at read
  next valid =>
    simp [-String.size_toByteArray] at valid
    have fit : i.toNat < s.toByteArray.size := by omega
    split at read
    · next d hd =>
        obtain ⟨rest, dec, head⟩ := Option.bind_eq_some_iff.mp hd
        simp at read
        subst d
        rw [String.fromUTF8?] at dec
        split at dec
        · injection dec with eq
          subst rest
          have m := charExtract fit rfl head
          have positive : 0 < (String.singleton c).toByteArray.size := by
            rw [String.size_toByteArray, String.utf8ByteSize_singleton]; exact c.utf8Size_pos
          exact ⟨by omega, m.1, hit m (.inl positive)⟩
        · contradiction
    · simp at read

end Xylem.Core.StringRanges
