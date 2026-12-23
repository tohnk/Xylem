namespace Xylem.Core

/-!
Exact 64-bit signed integer (`i64`) trapping semantics matching SPEC.md Section 3 & 5.3,
together with kernel-checked proofs of the Euclidean division/modulo invariants and the
overflow-freedom of the LLVM `sdiv`/`srem` → Euclidean fixup.
-/

def i64Min : Int := -(2 ^ 63 : Int)
def i64Max : Int := (2 ^ 63 : Int) - 1

def inI64Range (n : Int) : Bool :=
  decide (i64Min <= n ∧ n <= i64Max)

inductive TrapReason where
  | intOverflow
  | divByZero
  | nonFiniteFloat
  | byteOverflow
  | indexOutOfBounds
  deriving Repr, BEq, DecidableEq

def TrapReason.message : TrapReason -> String
  | .intOverflow => "integer overflow"
  | .divByZero => "division by zero"
  | .nonFiniteFloat => "non-finite float"
  | .byteOverflow => "byte overflow"
  | .indexOutOfBounds => "index out of bounds"

inductive IntResult where
  | ok (val : Int)
  | trap (reason : TrapReason)
  deriving Repr, BEq, DecidableEq

def checkedI64 (n : Int) : IntResult :=
  if inI64Range n then .ok n else .trap .intOverflow

def i64Add (a b : Int) : IntResult := checkedI64 (a + b)
def i64Sub (a b : Int) : IntResult := checkedI64 (a - b)
def i64Mul (a b : Int) : IntResult := checkedI64 (a * b)
def i64Neg (a : Int) : IntResult := checkedI64 (-a)

/-- Exact Euclidean division on `i64`: traps on `b == 0` or `(i64Min, -1)`. -/
def i64EDiv (a b : Int) : IntResult :=
  if b == 0 then
    .trap .divByZero
  else if a == i64Min && b == -1 then
    .trap .intOverflow
  else
    checkedI64 (a / b)

/-- Exact Euclidean remainder on `i64`: traps on `b == 0` or `(i64Min, -1)` to preserve
    `a == (a / b) * b + (a % b)` and match LLVM `srem` trap conditions. -/
def i64EMod (a b : Int) : IntResult :=
  if b == 0 then
    .trap .divByZero
  else if a == i64Min && b == -1 then
    .trap .intOverflow
  else
    checkedI64 (a % b)

/-- Truncated-to-Euclidean fixup matching the exact instruction sequence emitted in LLVM IR
    after `q0 = sdiv a b` and `r0 = srem a b` (and after trapping on `b = 0` or `(i64Min, -1)`). -/
def llvmEuclidFixup (a b : Int) : Int × Int :=
  let q0 := Int.tdiv a b
  let r0 := Int.tmod a b
  if r0 < 0 then
    if b > 0 then (q0 - 1, r0 + b)
    else (q0 + 1, r0 - b)
  else
    (q0, r0)

theorem i64Min_lt_i64Max : i64Min < i64Max := by
  decide

theorem ediv_emod_identity (a b : Int) :
    b * (a / b) + a % b = a :=
  Int.mul_ediv_add_emod a b

theorem emod_bounds (a b : Int) (hb : b ≠ 0) :
    0 ≤ a % b ∧ a % b < (b.natAbs : Int) :=
  ⟨Int.emod_nonneg a hb, Int.emod_lt a hb⟩

private theorem tmod_lt_zero_iff (a b : Int) (hb : b ≠ 0) :
    Int.tmod a b < 0 ↔ ¬(0 ≤ a ∨ b ∣ a) := by
  rw [Int.tmod_eq_emod]
  have h0 : 0 ≤ a % b := Int.emod_nonneg a hb
  have hlt : a % b < (b.natAbs : Int) := Int.emod_lt a hb
  split
  · rename_i hcond
    constructor
    · intro h; omega
    · intro h; exact False.elim (h hcond)
  · rename_i hnot
    constructor
    · intro _; exact hnot
    · intro _; omega

private theorem sign_of_pos {b : Int} (h : 0 < b) : b.sign = 1 := by
  cases b with
  | ofNat n =>
    cases n with
    | zero => exact absurd h (by decide)
    | succ k => rfl
  | negSucc _ => exact absurd h (by simp)

private theorem sign_of_neg {b : Int} (h : b < 0) : b.sign = -1 := by
  cases b with
  | ofNat _ => exact absurd h (by simp)
  | negSucc _ => rfl

/-- The LLVM `sdiv`/`srem` + branch fixup computes the exact mathematical `(a / b, a % b)`
    (Euclidean quotient & remainder) for every non-zero divisor `b`. -/
theorem llvmEuclidFixup_eq_ediv_emod (a b : Int) (hb : b ≠ 0) :
    llvmEuclidFixup a b = (a / b, a % b) := by
  unfold llvmEuclidFixup
  dsimp only
  have hiff := tmod_lt_zero_iff a b hb
  have hd := @Int.ediv_eq_tdiv a b
  have hm := @Int.tmod_eq_emod a b
  split
  · rename_i hr_neg
    have hnot : ¬(0 ≤ a ∨ b ∣ a) := hiff.mp hr_neg
    simp only [hnot, ↓reduceIte] at hd hm
    split
    · rename_i hb_pos
      have hsign : b.sign = 1 := sign_of_pos hb_pos
      have habs : (b.natAbs : Int) = b := by omega
      rw [hsign] at hd
      rw [habs] at hm
      exact Prod.ext (by omega) (by omega)
    · rename_i hb_not_pos
      have hb_neg : b < 0 := by omega
      have hsign : b.sign = -1 := sign_of_neg hb_neg
      have habs : (b.natAbs : Int) = -b := by omega
      rw [hsign] at hd
      rw [habs] at hm
      exact Prod.ext (by omega) (by omega)
  · rename_i hr_nonneg
    have hcond : 0 ≤ a ∨ b ∣ a :=
      Decidable.byContradiction fun hnot => hr_nonneg (hiff.mpr hnot)
    simp only [hcond, ↓reduceIte] at hd hm
    exact Prod.ext (by omega) (by omega)

/-- Neither the Euclidean quotient nor remainder ever overflows `i64` when `a, b ∈ [i64Min, i64Max]`,
    `b ≠ 0`, and `¬(a = i64Min ∧ b = -1)` — including the corner case `b = i64Min`. -/
theorem ediv_emod_in_i64_range (a b : Int)
    (ha : i64Min ≤ a ∧ a ≤ i64Max)
    (hb : i64Min ≤ b ∧ b ≤ i64Max)
    (hb0 : b ≠ 0)
    (hno : ¬(a = i64Min ∧ b = -1)) :
    (i64Min ≤ a / b ∧ a / b ≤ i64Max) ∧
    (i64Min ≤ a % b ∧ a % b ≤ i64Max) := by
  have heq := Int.mul_ediv_add_emod a b
  have hrm := emod_bounds a b hb0
  have hmin : i64Min = -9223372036854775808 := by decide
  have hmax : i64Max = 9223372036854775807 := by decide
  rw [hmin] at ha hb hno ⊢
  rw [hmax] at ha hb ⊢
  have hr_upper : a % b ≤ 9223372036854775807 := by
    by_cases hbn : b = -9223372036854775808
    · subst hbn
      have hlt : a % (-9223372036854775808) < 9223372036854775808 := by
        simpa using hrm.2
      omega
    · have habs : (b.natAbs : Int) ≤ 9223372036854775807 := by omega
      omega
  refine ⟨?_, ⟨by omega, hr_upper⟩⟩
  by_cases hb1 : b = 1
  · subst hb1
    simp only [Int.ediv_one]
    omega
  · by_cases hbm1 : b = -1
    · subst hbm1
      have hdiv : a / (-1) = -a := by
        simp
      rw [hdiv]
      omega
    · by_cases hb_pos : 2 ≤ b
      · have hlo : -9223372036854775808 ≤ a / b :=
          Decidable.byContradiction fun h => by
            have hq : a / b ≤ -9223372036854775809 := by omega
            have h1 : b * (a / b) ≤ b * (-9223372036854775809) :=
              Int.mul_le_mul_of_nonneg_left hq (by omega)
            have h2 : b * (-9223372036854775809) ≤ 2 * (-9223372036854775809) :=
              Int.mul_le_mul_of_nonpos_right hb_pos (by omega)
            omega
        have hhi : a / b ≤ 9223372036854775807 :=
          Decidable.byContradiction fun h => by
            have hq : 9223372036854775808 ≤ a / b := by omega
            have h1 : 2 * 9223372036854775808 ≤ b * 9223372036854775808 :=
              Int.mul_le_mul_of_nonneg_right hb_pos (by omega)
            have h2 : b * 9223372036854775808 ≤ b * (a / b) :=
              Int.mul_le_mul_of_nonneg_left hq (by omega)
            omega
        exact ⟨hlo, hhi⟩
      · have hb_le : b ≤ -2 := by omega
        have hlo : -9223372036854775808 ≤ a / b :=
          Decidable.byContradiction fun h => by
            have hq : a / b ≤ -9223372036854775809 := by omega
            have h1 : b * (-9223372036854775809) ≤ b * (a / b) :=
              Int.mul_le_mul_of_nonpos_left (by omega) hq
            have h2 : (-2) * (-9223372036854775809) ≤ b * (-9223372036854775809) :=
              Int.mul_le_mul_of_nonpos_right hb_le (by omega)
            omega
        have hhi : a / b ≤ 9223372036854775807 :=
          Decidable.byContradiction fun h => by
            have hq : 9223372036854775808 ≤ a / b := by omega
            have h1 : b * (a / b) ≤ b * 9223372036854775808 :=
              Int.mul_le_mul_of_nonpos_left (by omega) hq
            have h2 : b * 9223372036854775808 ≤ (-2) * 9223372036854775808 :=
              Int.mul_le_mul_of_nonneg_right hb_le (by omega)
            omega
        exact ⟨hlo, hhi⟩

end Xylem.Core
