import Xylem.Core.Int64

namespace Xylem.Core

/-!
Extrinsic Layer 1 proofs for `Xylem.Core.Int64`:
  - Euclidean division/modulo algebraic invariants (`ediv_emod_identity`, `emod_bounds`)
  - Exact equivalence of the LLVM `sdiv`/`srem` + branch fixup (`llvmEuclidFixup_eq_ediv_emod`)
  - Range/overflow freedom & exact trap characterizations for `i64` and `i32` checked arithmetic,
    Euclidean `div`/`mod`, and truncating `quot`/`rem` (`Int.tdiv`/`Int.tmod`)
  - Exact bit-level & algebraic invariants for `bitCountOnes`, `bitLeadingZeros`, `bitTrailingZeros`,
    `bitRotl`/`bitRotr` (including full round-trip inverses), and `bitAshrBits` (sign-extension & `-1`)
-/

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

/-! ### Exact `i64` Checked Arithmetic & Trap Characterizations -/

theorem inI64Range_iff (n : Int) :
    inI64Range n = true ↔ i64Min ≤ n ∧ n ≤ i64Max := by
  unfold inI64Range
  simp

theorem checkedI64_ok_iff (n m : Int) :
    checkedI64 n = .ok m ↔ m = n ∧ i64Min ≤ n ∧ n ≤ i64Max := by
  unfold checkedI64
  by_cases h : inI64Range n = true
  · simp only [h, ↓reduceIte]
    have hr := (inI64Range_iff n).mp h
    constructor
    · intro heq; cases heq; exact ⟨rfl, hr⟩
    · rintro ⟨rfl, _, _⟩; rfl
  · have hf : inI64Range n = false := Bool.eq_false_iff.mpr h
    rw [hf]; simp only [Bool.false_eq_true, ↓reduceIte, reduceCtorEq, false_iff, not_and]
    intro _ h1 h2
    exact h ((inI64Range_iff n).mpr ⟨h1, h2⟩)

theorem checkedI64_trap_iff (n : Int) :
    checkedI64 n = .trap .intOverflow ↔ ¬(i64Min ≤ n ∧ n ≤ i64Max) := by
  unfold checkedI64
  by_cases h : inI64Range n = true
  · simp only [h, ↓reduceIte]
    have hr := (inI64Range_iff n).mp h
    simp [hr]
  · have hf : inI64Range n = false := Bool.eq_false_iff.mpr h
    rw [hf]
    have hnr : ¬(i64Min ≤ n ∧ n ≤ i64Max) := fun hr => h ((inI64Range_iff n).mpr hr)
    simp [hnr]

theorem i64Add_ok_iff (a b m : Int) :
    i64Add a b = .ok m ↔ m = a + b ∧ i64Min ≤ a + b ∧ a + b ≤ i64Max :=
  checkedI64_ok_iff (a + b) m

theorem i64Sub_ok_iff (a b m : Int) :
    i64Sub a b = .ok m ↔ m = a - b ∧ i64Min ≤ a - b ∧ a - b ≤ i64Max :=
  checkedI64_ok_iff (a - b) m

theorem i64Mul_ok_iff (a b m : Int) :
    i64Mul a b = .ok m ↔ m = a * b ∧ i64Min ≤ a * b ∧ a * b ≤ i64Max :=
  checkedI64_ok_iff (a * b) m

theorem i64Neg_ok_iff (a m : Int) :
    i64Neg a = .ok m ↔ m = -a ∧ i64Min ≤ -a ∧ -a ≤ i64Max :=
  checkedI64_ok_iff (-a) m

theorem i64EDiv_trap_divByZero (a : Int) :
    i64EDiv a 0 = .trap .divByZero := by
  unfold i64EDiv; simp

theorem i64EDiv_trap_min_neg1 :
    i64EDiv i64Min (-1) = .trap .intOverflow := by
  decide

theorem i64EMod_trap_divByZero (a : Int) :
    i64EMod a 0 = .trap .divByZero := by
  unfold i64EMod; simp

theorem i64EMod_trap_min_neg1 :
    i64EMod i64Min (-1) = .trap .intOverflow := by
  decide

theorem i64EDiv_ok_of_inRange (a b : Int)
    (ha : i64Min ≤ a ∧ a ≤ i64Max)
    (hb : i64Min ≤ b ∧ b ≤ i64Max)
    (hb0 : b ≠ 0)
    (hno : ¬(a = i64Min ∧ b = -1)) :
    i64EDiv a b = .ok (a / b) := by
  unfold i64EDiv
  have h1 : (b == 0) = false := beq_false_of_ne hb0
  have h2 : (a == i64Min && b == -1) = false := by
    cases haEq : (a == i64Min) <;> cases hbEq : (b == -1) <;> simp
    exact hno ⟨beq_iff_eq.mp haEq, beq_iff_eq.mp hbEq⟩
  simp only [h1, Bool.false_eq_true, ↓reduceIte, h2]
  exact (checkedI64_ok_iff (a / b) (a / b)).mpr ⟨rfl, (ediv_emod_in_i64_range a b ha hb hb0 hno).1⟩

theorem i64EMod_ok_of_inRange (a b : Int)
    (ha : i64Min ≤ a ∧ a ≤ i64Max)
    (hb : i64Min ≤ b ∧ b ≤ i64Max)
    (hb0 : b ≠ 0)
    (hno : ¬(a = i64Min ∧ b = -1)) :
    i64EMod a b = .ok (a % b) := by
  unfold i64EMod
  have h1 : (b == 0) = false := beq_false_of_ne hb0
  have h2 : (a == i64Min && b == -1) = false := by
    cases haEq : (a == i64Min) <;> cases hbEq : (b == -1) <;> simp
    exact hno ⟨beq_iff_eq.mp haEq, beq_iff_eq.mp hbEq⟩
  simp only [h1, Bool.false_eq_true, ↓reduceIte, h2]
  exact (checkedI64_ok_iff (a % b) (a % b)).mpr ⟨rfl, (ediv_emod_in_i64_range a b ha hb hb0 hno).2⟩

/-! ### Stage 2: Exact `i32` Checked Arithmetic & Euclidean Division/Modulo Safety -/

theorem i32Min_lt_i32Max : i32Min < i32Max := by
  decide

theorem inI32Range_iff (n : Int) :
    inI32Range n = true ↔ i32Min ≤ n ∧ n ≤ i32Max := by
  unfold inI32Range
  simp

theorem inI32Range_implies_inI64Range (n : Int) (h : inI32Range n = true) :
    inI64Range n = true := by
  have hr := (inI32Range_iff n).mp h
  have h1 : i32Min = -2147483648 := by decide
  have h2 : i32Max = 2147483647 := by decide
  have h3 : i64Min = -9223372036854775808 := by decide
  have h4 : i64Max = 9223372036854775807 := by decide
  apply (inI64Range_iff n).mpr
  omega

theorem checkedI32_ok_iff (n m : Int) :
    checkedI32 n = .ok m ↔ m = n ∧ i32Min ≤ n ∧ n ≤ i32Max := by
  unfold checkedI32
  by_cases h : inI32Range n = true
  · simp only [h, ↓reduceIte]
    have hr := (inI32Range_iff n).mp h
    constructor
    · intro heq; cases heq; exact ⟨rfl, hr⟩
    · rintro ⟨rfl, _, _⟩; rfl
  · have hf : inI32Range n = false := Bool.eq_false_iff.mpr h
    rw [hf]; simp only [Bool.false_eq_true, ↓reduceIte, reduceCtorEq, false_iff, not_and]
    intro _ h1 h2
    exact h ((inI32Range_iff n).mpr ⟨h1, h2⟩)

theorem checkedI32_trap_iff (n : Int) :
    checkedI32 n = .trap .intOverflow ↔ ¬(i32Min ≤ n ∧ n ≤ i32Max) := by
  unfold checkedI32
  by_cases h : inI32Range n = true
  · simp only [h, ↓reduceIte]
    have hr := (inI32Range_iff n).mp h
    simp [hr]
  · have hf : inI32Range n = false := Bool.eq_false_iff.mpr h
    rw [hf]
    have hnr : ¬(i32Min ≤ n ∧ n ≤ i32Max) := fun hr => h ((inI32Range_iff n).mpr hr)
    simp [hnr]

theorem i32Add_ok_iff (a b m : Int) :
    i32Add a b = .ok m ↔ m = a + b ∧ i32Min ≤ a + b ∧ a + b ≤ i32Max :=
  checkedI32_ok_iff (a + b) m

theorem i32Sub_ok_iff (a b m : Int) :
    i32Sub a b = .ok m ↔ m = a - b ∧ i32Min ≤ a - b ∧ a - b ≤ i32Max :=
  checkedI32_ok_iff (a - b) m

theorem i32Mul_ok_iff (a b m : Int) :
    i32Mul a b = .ok m ↔ m = a * b ∧ i32Min ≤ a * b ∧ a * b ≤ i32Max :=
  checkedI32_ok_iff (a * b) m

theorem i32Neg_ok_iff (a m : Int) :
    i32Neg a = .ok m ↔ m = -a ∧ i32Min ≤ -a ∧ -a ≤ i32Max :=
  checkedI32_ok_iff (-a) m

/-- Neither Euclidean quotient nor remainder ever overflows `i32` when `a, b ∈ [i32Min, i32Max]`,
    `b ≠ 0`, and `¬(a = i32Min ∧ b = -1)` — including the corner case `b = i32Min`. -/
theorem ediv_emod_in_i32_range (a b : Int)
    (ha : i32Min ≤ a ∧ a ≤ i32Max)
    (hb : i32Min ≤ b ∧ b ≤ i32Max)
    (hb0 : b ≠ 0)
    (hno : ¬(a = i32Min ∧ b = -1)) :
    (i32Min ≤ a / b ∧ a / b ≤ i32Max) ∧
    (i32Min ≤ a % b ∧ a % b ≤ i32Max) := by
  have heq := Int.mul_ediv_add_emod a b
  have hrm := emod_bounds a b hb0
  have hmin : i32Min = -2147483648 := by decide
  have hmax : i32Max = 2147483647 := by decide
  rw [hmin] at ha hb hno ⊢
  rw [hmax] at ha hb ⊢
  have hr_upper : a % b ≤ 2147483647 := by
    by_cases hbn : b = -2147483648
    · subst hbn
      have hlt : a % (-2147483648) < 2147483648 := by simpa using hrm.2
      omega
    · have habs : (b.natAbs : Int) ≤ 2147483647 := by omega
      omega
  refine ⟨?_, ⟨by omega, hr_upper⟩⟩
  by_cases hb1 : b = 1
  · subst hb1; simp only [Int.ediv_one]; omega
  · by_cases hbm1 : b = -1
    · subst hbm1
      have hdiv : a / (-1) = -a := by simp
      rw [hdiv]
      omega
    · by_cases hb_pos : 2 ≤ b
      · have hlo : -2147483648 ≤ a / b :=
          Decidable.byContradiction fun h => by
            have hq : a / b ≤ -2147483649 := by omega
            have h1 : b * (a / b) ≤ b * (-2147483649) :=
              Int.mul_le_mul_of_nonneg_left hq (by omega)
            have h2 : b * (-2147483649) ≤ 2 * (-2147483649) :=
              Int.mul_le_mul_of_nonpos_right hb_pos (by omega)
            omega
        have hhi : a / b ≤ 2147483647 :=
          Decidable.byContradiction fun h => by
            have hq : 2147483648 ≤ a / b := by omega
            have h1 : 2 * 2147483648 ≤ b * 2147483648 :=
              Int.mul_le_mul_of_nonneg_right hb_pos (by omega)
            have h2 : b * 2147483648 ≤ b * (a / b) :=
              Int.mul_le_mul_of_nonneg_left hq (by omega)
            omega
        exact ⟨hlo, hhi⟩
      · have hb_le : b ≤ -2 := by omega
        have hlo : -2147483648 ≤ a / b :=
          Decidable.byContradiction fun h => by
            have hq : a / b ≤ -2147483649 := by omega
            have h1 : b * (-2147483649) ≤ b * (a / b) :=
              Int.mul_le_mul_of_nonpos_left (by omega) hq
            have h2 : (-2) * (-2147483649) ≤ b * (-2147483649) :=
              Int.mul_le_mul_of_nonpos_right hb_le (by omega)
            omega
        have hhi : a / b ≤ 2147483647 :=
          Decidable.byContradiction fun h => by
            have hq : 2147483648 ≤ a / b := by omega
            have h1 : b * (a / b) ≤ b * 2147483648 :=
              Int.mul_le_mul_of_nonpos_left (by omega) hq
            have h2 : b * 2147483648 ≤ (-2) * 2147483648 :=
              Int.mul_le_mul_of_nonneg_right hb_le (by omega)
            omega
        exact ⟨hlo, hhi⟩

theorem i32EDiv_trap_divByZero (a : Int) :
    i32EDiv a 0 = .trap .divByZero := by
  unfold i32EDiv; simp

theorem i32EDiv_trap_min_neg1 :
    i32EDiv i32Min (-1) = .trap .intOverflow := by
  decide

theorem i32EMod_trap_divByZero (a : Int) :
    i32EMod a 0 = .trap .divByZero := by
  unfold i32EMod; simp

theorem i32EMod_trap_min_neg1 :
    i32EMod i32Min (-1) = .trap .intOverflow := by
  decide

theorem i32EDiv_ok_of_inRange (a b : Int)
    (ha : i32Min ≤ a ∧ a ≤ i32Max)
    (hb : i32Min ≤ b ∧ b ≤ i32Max)
    (hb0 : b ≠ 0)
    (hno : ¬(a = i32Min ∧ b = -1)) :
    i32EDiv a b = .ok (a / b) := by
  unfold i32EDiv
  have h1 : (b == 0) = false := beq_false_of_ne hb0
  have h2 : (a == i32Min && b == -1) = false := by
    cases haEq : (a == i32Min) <;> cases hbEq : (b == -1) <;> simp
    exact hno ⟨beq_iff_eq.mp haEq, beq_iff_eq.mp hbEq⟩
  simp only [h1, Bool.false_eq_true, ↓reduceIte, h2]
  exact (checkedI32_ok_iff (a / b) (a / b)).mpr ⟨rfl, (ediv_emod_in_i32_range a b ha hb hb0 hno).1⟩

theorem i32EMod_ok_of_inRange (a b : Int)
    (ha : i32Min ≤ a ∧ a ≤ i32Max)
    (hb : i32Min ≤ b ∧ b ≤ i32Max)
    (hb0 : b ≠ 0)
    (hno : ¬(a = i32Min ∧ b = -1)) :
    i32EMod a b = .ok (a % b) := by
  unfold i32EMod
  have h1 : (b == 0) = false := beq_false_of_ne hb0
  have h2 : (a == i32Min && b == -1) = false := by
    cases haEq : (a == i32Min) <;> cases hbEq : (b == -1) <;> simp
    exact hno ⟨beq_iff_eq.mp haEq, beq_iff_eq.mp hbEq⟩
  simp only [h1, Bool.false_eq_true, ↓reduceIte, h2]
  exact (checkedI32_ok_iff (a % b) (a % b)).mpr ⟨rfl, (ediv_emod_in_i32_range a b ha hb hb0 hno).2⟩

/-! ### Truncating Division/Remainder (`Int.quot`/`Int.rem` & `Int32.quot`/`Int32.rem`) -/

theorem tdiv_tmod_identity (a b : Int) :
    b * Int.tdiv a b + Int.tmod a b = a :=
  Int.mul_tdiv_add_tmod a b

/-- Truncating `Int.quot` and `Int.rem` never overflow `i64` for any non-trapping `i64` inputs. -/
theorem tdiv_tmod_in_i64_range (a b : Int)
    (ha : i64Min ≤ a ∧ a ≤ i64Max)
    (hb : i64Min ≤ b ∧ b ≤ i64Max)
    (hb0 : b ≠ 0)
    (hno : ¬(a = i64Min ∧ b = -1)) :
    (i64Min ≤ Int.tdiv a b ∧ Int.tdiv a b ≤ i64Max) ∧
    (i64Min ≤ Int.tmod a b ∧ Int.tmod a b ≤ i64Max) := by
  have he := ediv_emod_in_i64_range a b ha hb hb0 hno
  have hd := @Int.ediv_eq_tdiv a b
  have hm := @Int.tmod_eq_emod a b
  by_cases hcond : 0 ≤ a ∨ b ∣ a
  · simp only [hcond, ↓reduceIte, Int.sub_zero, Int.ofNat_zero] at hd hm
    rw [← hd, hm]; exact he
  · simp only [hcond, ↓reduceIte] at hd hm
    have haNeg : a < 0 := by
      have : ¬(0 ≤ a) := fun h => hcond (Or.inl h)
      omega
    have hndiv : ¬(b ∣ a) := fun h => hcond (Or.inr h)
    have hrm := emod_bounds a b hb0
    have hmodPos : 0 < a % b := by
      have hne : a % b ≠ 0 := fun hz => hndiv (Int.dvd_of_emod_eq_zero hz)
      omega
    have hmin : i64Min = -9223372036854775808 := by decide
    have hmax : i64Max = 9223372036854775807 := by decide
    have hbAbs : (b.natAbs : Int) ≤ 9223372036854775808 := by rw [hmin, hmax] at hb; omega
    have htmod : i64Min ≤ Int.tmod a b ∧ Int.tmod a b ≤ i64Max := by
      rw [hm, hmin, hmax]; omega
    refine ⟨?_, htmod⟩
    have heq := Int.mul_ediv_add_emod a b
    by_cases hbPos : 0 < b
    · have hsign : b.sign = 1 := sign_of_pos hbPos
      rw [hsign] at hd
      have hqNeg : a / b ≤ -1 :=
        Decidable.byContradiction fun h => by
          have h0 : 0 ≤ a / b := by omega
          have hmul : 0 ≤ b * (a / b) := Int.mul_nonneg (by omega) h0
          omega
      rw [hmin, hmax] at he ⊢
      omega
    · have hbNeg : b < 0 := by omega
      have hsign : b.sign = -1 := sign_of_neg hbNeg
      rw [hsign] at hd
      have hqPos : 1 ≤ a / b :=
        Decidable.byContradiction fun h => by
          have h0 : a / b ≤ 0 := by omega
          have hmul : 0 ≤ b * (a / b) := Int.mul_nonneg_of_nonpos_of_nonpos (by omega) h0
          omega
      rw [hmin, hmax] at he ⊢
      omega

/-- Truncating `Int32.quot` and `Int32.rem` never overflow `i32` for any non-trapping `i32` inputs. -/
theorem tdiv_tmod_in_i32_range (a b : Int)
    (ha : i32Min ≤ a ∧ a ≤ i32Max)
    (hb : i32Min ≤ b ∧ b ≤ i32Max)
    (hb0 : b ≠ 0)
    (hno : ¬(a = i32Min ∧ b = -1)) :
    (i32Min ≤ Int.tdiv a b ∧ Int.tdiv a b ≤ i32Max) ∧
    (i32Min ≤ Int.tmod a b ∧ Int.tmod a b ≤ i32Max) := by
  have he := ediv_emod_in_i32_range a b ha hb hb0 hno
  have hd := @Int.ediv_eq_tdiv a b
  have hm := @Int.tmod_eq_emod a b
  by_cases hcond : 0 ≤ a ∨ b ∣ a
  · simp only [hcond, ↓reduceIte, Int.sub_zero, Int.ofNat_zero] at hd hm
    rw [← hd, hm]; exact he
  · simp only [hcond, ↓reduceIte] at hd hm
    have haNeg : a < 0 := by
      have : ¬(0 ≤ a) := fun h => hcond (Or.inl h)
      omega
    have hndiv : ¬(b ∣ a) := fun h => hcond (Or.inr h)
    have hrm := emod_bounds a b hb0
    have hmodPos : 0 < a % b := by
      have hne : a % b ≠ 0 := fun hz => hndiv (Int.dvd_of_emod_eq_zero hz)
      omega
    have hmin : i32Min = -2147483648 := by decide
    have hmax : i32Max = 2147483647 := by decide
    have hbAbs : (b.natAbs : Int) ≤ 2147483648 := by rw [hmin, hmax] at hb; omega
    have htmod : i32Min ≤ Int.tmod a b ∧ Int.tmod a b ≤ i32Max := by
      rw [hm, hmin, hmax]; omega
    refine ⟨?_, htmod⟩
    have heq := Int.mul_ediv_add_emod a b
    by_cases hbPos : 0 < b
    · have hsign : b.sign = 1 := sign_of_pos hbPos
      rw [hsign] at hd
      have hqNeg : a / b ≤ -1 :=
        Decidable.byContradiction fun h => by
          have h0 : 0 ≤ a / b := by omega
          have hmul : 0 ≤ b * (a / b) := Int.mul_nonneg (by omega) h0
          omega
      rw [hmin, hmax] at he ⊢
      omega
    · have hbNeg : b < 0 := by omega
      have hsign : b.sign = -1 := sign_of_neg hbNeg
      rw [hsign] at hd
      have hqPos : 1 ≤ a / b :=
        Decidable.byContradiction fun h => by
          have h0 : a / b ≤ 0 := by omega
          have hmul : 0 ≤ b * (a / b) := Int.mul_nonneg_of_nonpos_of_nonpos (by omega) h0
          omega
      rw [hmin, hmax] at he ⊢
      omega

/-! ### Bitwise Count, Rotate, & Arithmetic-Shift Algebraic Invariants -/

private theorem bitCountOnes_go_le : ∀ (k v acc : Nat), bitCountOnes.go k v acc ≤ acc + k
  | 0, _, acc => by simp [bitCountOnes.go]
  | k + 1, v, acc => by
    unfold bitCountOnes.go
    have ih := bitCountOnes_go_le k (v / 2) (acc + v % 2)
    have hmod : v % 2 ≤ 1 := by omega
    omega

theorem bitCountOnes_le (width u : Nat) : bitCountOnes width u ≤ width := by
  simpa [bitCountOnes] using bitCountOnes_go_le width u 0

private theorem bitCountOnes_go_zero : ∀ (k acc : Nat), bitCountOnes.go k 0 acc = acc
  | 0, acc => rfl
  | k + 1, acc => by
    unfold bitCountOnes.go
    simpa using bitCountOnes_go_zero k acc

theorem bitCountOnes_zero (width : Nat) : bitCountOnes width 0 = 0 :=
  bitCountOnes_go_zero width 0

private theorem bitLeadingZeros_go_le : ∀ (u k acc : Nat), bitLeadingZeros.go u k acc ≤ acc + k
  | _, 0, acc => by simp [bitLeadingZeros.go]
  | u, k + 1, acc => by
    unfold bitLeadingZeros.go
    split
    · omega
    · have ih := bitLeadingZeros_go_le u k (acc + 1)
      omega

theorem bitLeadingZeros_le (width u : Nat) : bitLeadingZeros width u ≤ width := by
  simpa [bitLeadingZeros] using bitLeadingZeros_go_le u width 0

private theorem bitLeadingZeros_go_zero : ∀ (k acc : Nat), bitLeadingZeros.go 0 k acc = acc + k
  | 0, acc => by simp [bitLeadingZeros.go]
  | k + 1, acc => by
    unfold bitLeadingZeros.go
    simp only [Nat.zero_div, Nat.zero_mod, beq_iff_eq, Nat.zero_ne_one, ↓reduceIte]
    have ih := bitLeadingZeros_go_zero k (acc + 1)
    omega

theorem bitLeadingZeros_zero (width : Nat) : bitLeadingZeros width 0 = width := by
  simpa [bitLeadingZeros] using bitLeadingZeros_go_zero width 0

private theorem bitTrailingZeros_go_le : ∀ (k v acc : Nat), bitTrailingZeros.go k v acc ≤ acc + k
  | 0, _, acc => by simp [bitTrailingZeros.go]
  | k + 1, v, acc => by
    unfold bitTrailingZeros.go
    split
    · omega
    · have ih := bitTrailingZeros_go_le k (v / 2) (acc + 1)
      omega

theorem bitTrailingZeros_le (width u : Nat) : bitTrailingZeros width u ≤ width := by
  simpa [bitTrailingZeros] using bitTrailingZeros_go_le width u 0

private theorem bitTrailingZeros_go_zero : ∀ (k acc : Nat), bitTrailingZeros.go k 0 acc = acc + k
  | 0, acc => by simp [bitTrailingZeros.go]
  | k + 1, acc => by
    unfold bitTrailingZeros.go
    simp only [Nat.zero_mod, beq_iff_eq, Nat.zero_ne_one, ↓reduceIte, Nat.zero_div]
    have ih := bitTrailingZeros_go_zero k (acc + 1)
    omega

theorem bitTrailingZeros_zero (width : Nat) : bitTrailingZeros width 0 = width := by
  simpa [bitTrailingZeros] using bitTrailingZeros_go_zero width 0

theorem bitRotl_lt (width u n : Nat) : bitRotl width u n < 2 ^ width := by
  unfold bitRotl
  have hpos : 0 < 2 ^ width := Nat.two_pow_pos width
  split
  · exact Nat.mod_lt u hpos
  · exact Nat.mod_lt _ hpos

theorem bitRotr_lt (width u n : Nat) : bitRotr width u n < 2 ^ width := by
  unfold bitRotr
  have hpos : 0 < 2 ^ width := Nat.two_pow_pos width
  split
  · exact Nat.mod_lt u hpos
  · exact Nat.mod_lt _ hpos

theorem bitRotl_zero (width u : Nat) : bitRotl width u 0 = u % 2 ^ width := by
  simp [bitRotl]

theorem bitRotr_zero (width u : Nat) : bitRotr width u 0 = u % 2 ^ width := by
  simp [bitRotr]

theorem bitRotr_eq_bitRotl_compl (width u n : Nat) (h0 : 0 < n) (hn : n < width) :
    bitRotr width u n = bitRotl width u (width - n) := by
  unfold bitRotr bitRotl
  have h1 : (n == 0) = false := beq_false_of_ne (by omega)
  have h2 : (width - n == 0) = false := beq_false_of_ne (by omega)
  have h3 : width - (width - n) = n := by omega
  simp only [h1, h2, h3, Bool.false_eq_true, ↓reduceIte]
  rw [Nat.or_comm]

private theorem testBit_mul_two_pow (x n i : Nat) :
    (x * 2 ^ n).testBit i = (decide (n ≤ i) && x.testBit (i - n)) := by
  rw [← Nat.shiftLeft_eq, Nat.testBit_shiftLeft]

private theorem testBit_div_two_pow (x n i : Nat) :
    (x / 2 ^ n).testBit i = x.testBit (i + n) := by
  rw [← Nat.shiftRight_eq_div_pow]
  rw [Nat.testBit_shiftRight, Nat.add_comm]

theorem bitRotl_testBit (width u n i : Nat) (hn : n < width) :
    (bitRotl width u n).testBit i =
      (decide (i < width) &&
        if i < n then u.testBit (i + (width - n)) else u.testBit (i - n)) := by
  unfold bitRotl
  by_cases h0 : n = 0
  · subst h0
    simp only [beq_self_eq_true, ↓reduceIte, Nat.testBit_mod_two_pow, Nat.not_lt_zero, Nat.sub_zero]
  · have hne : (n == 0) = false := beq_false_of_ne h0
    simp only [hne, Bool.false_eq_true, ↓reduceIte, Nat.testBit_mod_two_pow, Nat.testBit_or,
      testBit_mul_two_pow, testBit_div_two_pow]
    by_cases hi : i < width
    · simp only [hi, decide_true, Bool.true_and]
      by_cases hin : i < n
      · have hnot : ¬(n ≤ i) := by omega
        have hsum : i + (width - n) < width := by omega
        simp [hin, hnot, hsum]
      · have hle : n ≤ i := by omega
        have hsub : i - n < width := by omega
        have hnotSum : ¬(i + (width - n) < width) := by omega
        simp [hin, hle, hsub, hnotSum]
    · simp [hi]

theorem bitRotr_testBit (width u n i : Nat) (hn : n < width) :
    (bitRotr width u n).testBit i =
      (decide (i < width) &&
        if i < width - n then u.testBit (i + n) else u.testBit (i - (width - n))) := by
  by_cases h0 : n = 0
  · subst h0
    simp only [bitRotr_zero, Nat.testBit_mod_two_pow, Nat.sub_zero, Nat.add_zero]
    by_cases hi : i < width <;> simp [hi]
  · rw [bitRotr_eq_bitRotl_compl width u n (by omega) hn]
    rw [bitRotl_testBit width u (width - n) i (by omega)]
    have hcomp : width - (width - n) = n := by omega
    rw [hcomp]

/-- Exact round-trip inverse: rotating left then right by `n < width` recovers `u % 2^width`. -/
theorem bitRotr_bitRotl_cancel (width u n : Nat) (hn : n < width) :
    bitRotr width (bitRotl width u n) n = u % 2 ^ width := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [bitRotr_testBit width (bitRotl width u n) n i hn, Nat.testBit_mod_two_pow]
  by_cases hi : i < width
  · simp only [hi, decide_true, Bool.true_and]
    split
    · rename_i hlt
      rw [bitRotl_testBit width u n (i + n) hn]
      have h1 : i + n < width := by omega
      have h2 : ¬(i + n < n) := by omega
      have h3 : i + n - n = i := by omega
      simp [h1, h2, h3]
    · rename_i hge
      rw [bitRotl_testBit width u n (i - (width - n)) hn]
      have h1 : i - (width - n) < width := by omega
      have h2 : i - (width - n) < n := by omega
      have h3 : i - (width - n) + (width - n) = i := by omega
      simp [h1, h2, h3]
  · simp [hi]

/-- Exact round-trip inverse: rotating right then left by `n < width` recovers `u % 2^width`. -/
theorem bitRotl_bitRotr_cancel (width u n : Nat) (hn : n < width) :
    bitRotl width (bitRotr width u n) n = u % 2 ^ width := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [bitRotl_testBit width (bitRotr width u n) n i hn, Nat.testBit_mod_two_pow]
  by_cases hi : i < width
  · simp only [hi, decide_true, Bool.true_and]
    split
    · rename_i hlt
      rw [bitRotr_testBit width u n (i + (width - n)) hn]
      have h1 : i + (width - n) < width := by omega
      have h2 : ¬(i + (width - n) < width - n) := by omega
      have h3 : i + (width - n) - (width - n) = i := by omega
      simp [h1, h2, h3]
    · rename_i hge
      rw [bitRotr_testBit width u n (i - n) hn]
      have h1 : i - n < width := by omega
      have h2 : i - n < width - n := by omega
      have h3 : i - n + n = i := by omega
      simp [h1, h2, h3]
  · simp [hi]

theorem bitAshrBits_lt (width : Nat) (isNeg : Bool) (u n : Nat) :
    bitAshrBits width isNeg u n < 2 ^ width := by
  unfold bitAshrBits
  have hpos : 0 < 2 ^ width := Nat.two_pow_pos width
  split
  · exact Nat.mod_lt u hpos
  · split
    · exact Nat.mod_lt _ hpos
    · exact Nat.lt_of_le_of_lt (Nat.div_le_self _ _) (Nat.mod_lt u hpos)

theorem bitAshrBits_zero (width : Nat) (isNeg : Bool) (u : Nat) :
    bitAshrBits width isNeg u 0 = u % 2 ^ width := by
  simp [bitAshrBits]

theorem bitAshrBits_nonneg_eq_div (width u n : Nat) :
    bitAshrBits width false u n = (u % 2 ^ width) / 2 ^ n := by
  unfold bitAshrBits
  split
  · rename_i h0
    have hn : n = 0 := beq_iff_eq.mp h0
    subst hn; simp
  · rfl

private theorem testBit_two_pow_sub_one (k i : Nat) :
    (2 ^ k - 1).testBit i = decide (i < k) := by
  simp

private theorem signFill_eq_xor (width n : Nat) (hn : n ≤ width) :
    (2 ^ width - 1) - (2 ^ (width - n) - 1) = (2 ^ width - 1) ^^^ (2 ^ (width - n) - 1) := by
  apply Nat.eq_of_testBit_eq
  intro i
  have hle : 2 ^ (width - n) ≤ 2 ^ width := Nat.pow_le_pow_right (by omega) (by omega)
  have hsub : (2 ^ width - 1) - (2 ^ (width - n) - 1) = (2 ^ n - 1) * 2 ^ (width - n) := by
    have hmul : (2 ^ n - 1) * 2 ^ (width - n) + 2 ^ (width - n) = 2 ^ n * 2 ^ (width - n) := by
      have hp : 1 ≤ 2 ^ n := Nat.one_le_two_pow
      rw [Nat.sub_mul, Nat.one_mul, Nat.sub_add_cancel]
      exact Nat.le_mul_of_pos_left _ (by omega)
    have hpow : 2 ^ n * 2 ^ (width - n) = 2 ^ width := by
      rw [← Nat.pow_add, Nat.add_sub_cancel' hn]
    have h1 : 1 ≤ 2 ^ (width - n) := Nat.one_le_two_pow
    omega
  rw [hsub, testBit_mul_two_pow, testBit_two_pow_sub_one, Nat.testBit_xor,
      testBit_two_pow_sub_one, testBit_two_pow_sub_one]
  by_cases hi1 : width - n ≤ i
  · by_cases hi2 : i < width
    · have hlt : i - (width - n) < n := by omega
      have hnot : ¬(i < width - n) := by omega
      simp [hi1, hi2, hlt, hnot]
    · have hnot1 : ¬(i - (width - n) < n) := by omega
      have hnot2 : ¬(i < width - n) := by omega
      simp [hi1, hi2, hnot1, hnot2]
  · have hlt1 : i < width - n := by omega
    have hlt2 : i < width := by omega
    simp [hi1, hlt1, hlt2]

/-- Exact bit-level semantics of `bitAshrBits`: for every `i < width` and `n < width`,
    bit `i` equals `u.testBit (i + n)` when `i + n < width`, and sign-fills with `isNeg` above. -/
theorem bitAshrBits_testBit (width : Nat) (isNeg : Bool) (u n i : Nat) (hn : n < width) :
    (bitAshrBits width isNeg u n).testBit i =
      (decide (i < width) &&
        if i + n < width then u.testBit (i + n) else isNeg) := by
  unfold bitAshrBits
  by_cases h0 : n = 0
  · subst h0
    simp only [beq_self_eq_true, ↓reduceIte, Nat.testBit_mod_two_pow, Nat.add_zero]
    by_cases hi : i < width <;> simp [hi]
  · have hne : (n == 0) = false := beq_false_of_ne h0
    simp only [hne, Bool.false_eq_true, ↓reduceIte]
    cases isNeg
    · simp only [Bool.false_eq_true, ↓reduceIte, testBit_div_two_pow, Nat.testBit_mod_two_pow]
      by_cases hi : i < width
      · by_cases hin : i + n < width <;> simp [hi, hin]
      · have hnot : ¬(i + n < width) := by omega
        simp [hi, hnot]
    · simp only [↓reduceIte, Nat.testBit_mod_two_pow, Nat.testBit_or, testBit_div_two_pow]
      rw [signFill_eq_xor width n (by omega), Nat.testBit_xor,
          testBit_two_pow_sub_one, testBit_two_pow_sub_one]
      by_cases hi : i < width
      · by_cases hin : i + n < width
        · have hlt : i < width - n := by omega
          simp [hi, hin, hlt]
        · have hnot : ¬(i < width - n) := by omega
          simp [hi, hin, hnot]
      · simp [hi]

/-- Signed `-1` (all ones `2^width - 1`) is invariant under arithmetic right shift for all `n < width`. -/
theorem bitAshrBits_allOnes_neg (width n : Nat) (hn : n < width) :
    bitAshrBits width true (2 ^ width - 1) n = 2 ^ width - 1 := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [bitAshrBits_testBit width true (2 ^ width - 1) n i hn, testBit_two_pow_sub_one]
  by_cases hi : i < width
  · by_cases hin : i + n < width <;> simp [hi, hin]
  · simp [hi]

end Xylem.Core
