import Xylem.Core.Int64

/-! Mathematical meaning of the decimal equations in `std/Std/String.hol`.
    The HOL kernel checks them on the library code. Here we show that they
    completely determine the answer, including rejection of malformed input
    and overflow. No assumption about the size of an input numeral is needed. -/

namespace Xylem.Core.StringDecimal

/-- Ordinary decimal evaluation with an unbounded, nonnegative accumulator. -/
def magnitude : List UInt8 → Int → Option Int
  | [], m => some m
  | b :: bs, m =>
    if 48 ≤ b.toNat ∧ b.toNat ≤ 57 then magnitude bs (10 * m + (b.toNat - 48 : Nat)) else none

/-- Apply the sign and check the signed range just once, at the end. -/
def signed (neg : Bool) (m : Option Int) : Option Int := do
  let v ← m
  let z := if neg then -v else v
  if inI64Range z then some z else none

/-- One optional ASCII sign, then at least one digit. No whitespace, digit
    separators or partial parses. The input to this specification is the
    string's UTF-8 bytes (`s.toByteArray.data.toList`). -/
def decimal : List UInt8 → Option Int
  | [] => none
  | b :: bs =>
    if b.toNat = 45 ∨ b.toNat = 43 then
      if bs.isEmpty then none else signed (b.toNat == 45) (magnitude bs 0)
    else signed false (magnitude (b :: bs) 0)

abbrev Loop := Nat → Nat → Int → Bool → Option Int

/-- The HOL equations, specialized to nonnegative indices and a fixed input.
    `run i n (-m) neg` reads `n` bytes at `i`, starting at magnitude `m`.
    Byte 0 and byte i are only observed when they exist. -/
structure Laws (s : List UInt8) (run : Loop) (slice owned : Option Int) : Prop where
  done : ∀ i m neg, i ≤ s.length → 0 ≤ m → m ≤ i64Max + 1 →
    run i 0 (-m) neg = if neg then some (-m) else if m ≤ i64Max then some m else none
  step : ∀ i n m neg (b : UInt8), 0 < n → i + n ≤ s.length → s[i]? = some b →
    0 ≤ m → m ≤ i64Max + 1 →
    run i n (-m) neg =
      if 48 ≤ b.toNat ∧ b.toNat ≤ 57 ∧ 10 * m + ((b.toNat : Int) - 48) ≤ i64Max + 1 then
        run (i + 1) (n - 1) (-(10 * m + ((b.toNat : Int) - 48))) neg
      else none
  entry : slice = match s with
    | [] => none
    | b :: bs =>
      if b.toNat = 45 ∨ b.toNat = 43 then
        if 1 < (b :: bs).length then run 1 bs.length 0 (b.toNat == 45) else none
      else run 0 (b :: bs).length 0 false
  owned_eq : owned = slice

-- An oversize prefix cannot be rescued by any suffix, even a run of zeros.
private theorem tooLarge (bs : List UInt8) (neg : Bool) (m : Int) (big : i64Max + 1 < m) :
    signed neg (magnitude bs m) = none := by
  induction bs generalizing m with
  | nil =>
    have range : inI64Range (if neg then -m else m) = false := by
      cases neg <;> simp [inI64Range, i64Min, i64Max] at * <;> omega
    simp [magnitude, signed, range]
  | cons b bs ih =>
    rw [magnitude]
    split
    · apply ih; simp [i64Max] at *; omega
    · rfl

private theorem loop_eq {s run slice owned} (laws : Laws s run slice owned)
    (bs : List UInt8) (i : Nat) (m : Int) (neg : Bool)
    (suffix : s.drop i = bs) (fit : i + bs.length ≤ s.length) (lo : 0 ≤ m) (hi : m ≤ i64Max + 1) :
    run i bs.length (-m) neg = signed neg (magnitude bs m) := by
  induction bs generalizing i m with
  | nil =>
    rw [List.length_nil, laws.done i m neg (by simpa using fit) lo hi]
    have lower : i64Min ≤ m := by simp [i64Min]; omega
    cases neg
    · simp [magnitude, signed, inI64Range, lower]
    · simp [magnitude, signed, inI64Range, i64Min, i64Max] at *; omega
  | cons b bs ih =>
    have head : s[i]? = some b := by
      have h := congrArg (fun xs => xs[0]?) suffix
      simpa [List.getElem?_drop] using h
    have tail : s.drop (i + 1) = bs := by rw [← List.drop_drop, suffix]; rfl
    rw [laws.step i _ m neg b (by simp) fit head lo hi, magnitude]
    by_cases digit : 48 ≤ b.toNat ∧ b.toNat ≤ 57
    · rw [ite_eq_left digit, Int.ofNat_sub digit.1]
      simp only [digit.1, digit.2, true_and, List.length_cons, Nat.add_sub_cancel]
      split
      · apply ih _ _ tail <;> simp only [List.length_cons] at * <;> omega
      · exact (tooLarge _ _ _ (by omega)).symm
    · rw [ite_eq_right digit, ite_eq_right (by omega)]; rfl

/-- Any slice and owned parsers satisfying the four equations recognize
    precisely the signed decimal values that fit in 64 bits. -/
theorem parsers_eq_decimal {s run slice owned} (laws : Laws s run slice owned) :
    slice = decimal s ∧ owned = decimal s := by
  rw [laws.owned_eq, and_self, laws.entry]
  cases s with
  | nil => rfl
  | cons b bs =>
    have start (xs : List UInt8) (i : Nat) (neg : Bool) (rest : (b :: bs).drop i = xs)
        (fit : i + xs.length ≤ (b :: bs).length) :
        run i xs.length 0 neg = signed neg (magnitude xs 0) := by
      simpa using loop_eq laws xs i 0 neg rest fit (by decide) (by decide)
    simp only [decimal]
    split
    · cases bs with
      | nil => rfl
      | cons a as =>
        rw [ite_eq_left (by simp), ite_eq_right (by simp)]
        exact start _ _ _ rfl (by simp; omega)
    · exact start _ _ _ rfl (by simp)

end Xylem.Core.StringDecimal
