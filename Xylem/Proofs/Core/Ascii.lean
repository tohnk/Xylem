import Xylem.Core.Eval

namespace Xylem.Core.Ascii

abbrev Bytes := List UInt8

def bytes (s : String) : Bytes := s.toByteArray.data.toList

-- Checked narrowing, including the helper's fallback for a bad digit.
def byte (n : Int) : UInt8 := if 0 ≤ n ∧ n ≤ 255 then UInt8.ofNat n.toNat else 0
abbrev val (b : UInt8) : Int := b.toNat

theorem fits (i : Int) (h : 0 ≤ i ∧ i ≤ 255) :
    val (byte i) = i ∧ evalUnary .byteFromInt (.int i) (.adt "Maybe") =
      .ok (.ctor "Maybe" 1 [.byte (byte i).toNat]) := by
  have e : (byte i).toNat = i.toNat := by simp [byte, h]; omega
  simp [evalUnary, val, e, h]; omega

def render (xs : Bytes) := String.ofList (xs.map fun b => Char.ofNat b.toNat)

theorem ascii (xs : Bytes) (ok : ∀ b ∈ xs, b.toNat < 128) :
    bytes (render xs) = xs ∧ decodeUtf8Strict (xs.map UInt8.toNat) = .ok (render xs) := by
  have single : ∀ b : UInt8, b.toNat < 128 →
      (String.singleton (Char.ofNat b.toNat)).toByteArray = ⟨#[b]⟩ := by decide
  have aux (bs : Bytes) (h : ∀ b ∈ bs, b.toNat < 128) (i : Nat) (acc : List Char) :
      decodeUtf8Strict.go (bs.length+1) i (bs.map UInt8.toNat) acc =
        .ok (String.ofList (acc.reverse ++ bs.map (fun b => Char.ofNat b.toNat))) := by
    induction bs generalizing i acc with
    | nil => simp [decodeUtf8Strict.go]
    | cons b bs ih =>
      obtain ⟨hb, hbs⟩ := List.forall_mem_cons.mp h
      rw [List.length_cons, List.map_cons, decodeUtf8Strict.go.eq_def]
      simp only [show b.toNat ≤ 0x7f by omega, ↓reduceIte, ih hbs]
      simp
  constructor
  · induction xs with
    | nil => rfl
    | cons b bs ih =>
      obtain ⟨hb, hbs⟩ := List.forall_mem_cons.mp ok
      unfold bytes render
      rw [List.map_cons, String.ofList_cons, String.toByteArray_append, ByteArray.data_append,
        Array.toList_append, single b hb]
      exact congrArg (b :: ·) (ih hbs)
  · unfold decodeUtf8Strict
    rw [List.length_map, aux xs ok 0 []]; rfl

/-- ASCII array conversion using the interpreter’s actual UTF-8 primitive. -/
theorem utf8 (xs : Bytes) (h : ∀ b ∈ xs, b.toNat < 128) :
    bytes (render xs) = xs ∧
    evalUnary .stringFromUtf8 (.array (xs.map fun b => .byte b.toNat)) (.adt "Result") =
      .ok (.ctor "Result" 1 [.string (render xs)]) := by
  have val (ys : Bytes) : evalUnary.toBytes (ys.map fun b => .byte b.toNat) = some (ys.map UInt8.toNat) := by
    induction ys with
    | nil => rfl
    | cons b bs ih => rw [List.map_cons, evalUnary.toBytes, ih]; rfl
  obtain ⟨back, ok⟩ := ascii xs h
  refine ⟨back, ?_⟩
  simp only [evalUnary, val, ok]

end Xylem.Core.Ascii
