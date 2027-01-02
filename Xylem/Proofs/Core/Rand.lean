import Std

/-! Consequences of the transition and projection laws of `Std.Rand`.
The grid arguments are integer statements about exact dyadics. They do not
claim independence, unbiased ranges or conformance of a host FPU. -/
namespace Xylem.Core.Rand

-- Same logical right shift and signed conversion as the interpreter.
def high (w : UInt64) (shift : Nat) := (w >>> UInt64.ofNat shift).toInt64.toInt

theorem high_exact (w : UInt64) {s k : Nat} (hs : 0 < s) (hk : 0 < k) (width : k + s = 64) :
    high w s = (w.toNat / 2^s : Nat) ∧ 0 ≤ high w s ∧ high w s < 2^k := by
  let v := w >>> UInt64.ofNat s
  have hv : v.toBitVec.toNat = w.toNat / 2^s := by
    change v.toNat = _
    simp only [v, UInt64.toNat_shiftRight, Nat.shiftRight_eq_div_pow]
    change w.toNat / 2^((s % 2^64) % 64) = _
    rw [Nat.mod_eq_of_lt (by omega : s < 2^64), Nat.mod_eq_of_lt (by omega : s < 64)]
  have lim : w.toNat / 2^s < 2^k := by
    rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _), ← Nat.pow_add, width]
    exact w.toNat_lt
  have top : v.toBitVec.msb = false := by
    rw [BitVec.msb_eq_false_iff_two_mul_lt, hv]
    have : 2^k ≤ (2^63 : Nat) := Nat.pow_le_pow_right (by decide) (by omega)
    omega
  change v.toBitVec.toInt = _ ∧ 0 ≤ v.toBitVec.toInt ∧ v.toBitVec.toInt < _
  rw [BitVec.toInt_eq_toNat_of_msb top, hv]
  exact ⟨rfl, Int.natCast_nonneg _, by exact_mod_cast lim⟩

-- Every high-bit numerator fits in the corresponding significand. Both
-- fractions n / 2^p lie in [0,1); their largest possible value is 1−2⁻ᵖ.
theorem grids (w : UInt64) :
    (0 ≤ high w 40 ∧ high w 40 < 16777216) ∧
    (0 ≤ high w 11 ∧ high w 11 < 9007199254740992) ∧
    (0 ≤ high w 32 ∧ high w 32 < 4294967296) ∧
    (0 ≤ high w 1 ∧ high w 1 < 9223372036854775808) :=
  ⟨(high_exact w (k := 24) (by decide) (by decide) (by decide)).2,
   (high_exact w (k := 53) (by decide) (by decide) (by decide)).2,
   (high_exact w (k := 32) (by decide) (by decide) (by decide)).2,
   (high_exact w (k := 63) (by decide) (by decide) (by decide)).2⟩

-- The k-bit bucket numbered n contains exactly the consecutive interval
-- [n·2^s,(n+1)·2^s) in the *input word*. No assumption about the seed.
theorem bucket (w : UInt64) {s k : Nat} (hs : 0 < s) (hk : 0 < k) (width : k + s = 64) (n : Nat) :
    high w s = n ↔ n * 2^s ≤ w.toNat ∧ w.toNat < (n+1) * 2^s := by
  rw [(high_exact w hs hk width).1, Int.ofNat_inj,
    ← Nat.le_div_iff_mul_le (Nat.two_pow_pos _), ← Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _)]
  omega

-- Wide ranges use the sum of floor halves, not (lo + hi) / 2. Avoid
-- assuming lo+hi is representable, or that either endpoint is positive.
theorem halves {lo hi : Int} (h : lo < hi) : lo ≤ lo/2 + hi/2 ∧ lo/2 + hi/2 ≤ hi := by omega

theorem normalSpan {lo hi : Int} (h : lo < hi) (sm : hi/2 - lo/2 < 4611686018427387900) :
    1 < hi - lo + 1 ∧ hi - lo + 1 ≤ 9223372036854775807 := by omega

theorem inclusive {lo hi : Int} (h : lo < hi) (x : Int) :
    lo ≤ lo + x % (hi-lo+1) ∧ lo + x % (hi-lo+1) ≤ hi := by
  have := Int.emod_nonneg x (show hi-lo+1 ≠ 0 by omega)
  have := Int.emod_lt_of_pos x (show 0 < hi-lo+1 by omega)
  omega

end Xylem.Core.Rand
