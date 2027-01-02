import Std

/-! Functional conformance of the padding equations in `Std.Sha256.hol`.
The reference uses unbounded positions in the concatenation of message,
marker, zero fill and a 64-bit big-endian bit count. The implementation
visits only local positions 0..63 and advances the input pointer only when
a full block of message bytes is consumed. No assumptions about the bytes
of the message or the digest function. -/
namespace Xylem.Core.Sha256

-- Least block multiple leaving room for a marker and an eight-byte count.
def size (n : Nat) := ((n + 72) / 64) * 64

theorem minimal (n : Nat) : size n % 64 = 0 ∧ n + 9 ≤ size n ∧ size n < n + 9 + 64 ∧
    ∀ k : Nat, k % 64 = 0 → n + 9 ≤ k → size n ≤ k := by
  unfold size
  refine ⟨by omega, by omega, by omega, ?_⟩
  intro k _ _
  omega

-- The reference takes bytes from the most to the least significant.
def reference (msg : Nat → Nat) (n : Nat) (bits : Nat) (j : Nat) :=
  if j < n then msg j else if j = n then 128 else if size n ≤ j + 8 then
    bits / 2^((size n - 1 - j)*8) % 256 else 0

-- The extra block has count -1; it never repeats a message byte or the marker.
def block (msg : Nat → Nat) (start : Nat) (count : Int) (bits : Nat) (i : Nat) :=
  if i < count then msg (start + i) else if i = count then 128 else
    if count < 56 ∧ 56 ≤ i then bits / 2^((63-i)*8) % 256 else 0

-- Visit the blocks in the order of blocksLoop_step. Use a list of
-- functions to avoid allocating any message or padded byte string.
def visit (msg : Nat → Nat) (start n bits : Nat) : List (Nat → Nat) :=
  block msg start n bits ::
    (if 64 ≤ n then visit msg (start + 64) (n - 64) bits
     else if 56 ≤ n then [block msg start (-1) bits] else [])
termination_by n

private theorem first (msg : Nat → Nat) (start n bits i : Nat) (hi : i < 64) :
    block msg start n bits i = reference (fun x => msg (start + x)) n bits i := by
  unfold block reference size
  (repeat' split) <;> first | rfl | omega | (repeat' first | omega | congr 1)

theorem padding (msg : Nat → Nat) (start n bits : Nat) :
    (visit msg start n bits).length * 64 = size n ∧
    ∀ (k : Nat) (hk : k < (visit msg start n bits).length) (i : Nat), i < 64 →
      (visit msg start n bits)[k] i = reference (fun x => msg (start + x)) n bits (k*64 + i) := by
  rw [visit]
  by_cases full : 64 ≤ n
  · rw [ite_eq_left full]
    obtain ⟨len, ih⟩ := padding msg (start + 64) (n - 64) bits
    constructor
    · rw [List.length_cons]; unfold size at *; omega
    intro k hk i hi
    cases k with
    | zero => simpa using first msg start n bits i hi
    | succ k =>
      rw [List.getElem_cons_succ, ih k _ i hi]
      have offset : n - 64 + 64 = n := by omega
      have sz : size n = size (n - 64) + 64 := by
        unfold size
        rw [show n + 72 = (n - 64 + 72) + 64 by omega, Nat.add_div_right _ (by decide)]
        omega
      unfold reference
      dsimp only
      (repeat' split) <;> first | rfl | omega | (repeat' first | omega | congr 1)
  · rw [ite_eq_right full]
    by_cases two : 56 ≤ n
    · rw [ite_eq_left two]
      constructor
      · change 128 = _; unfold size; omega
      intro k hk i hi
      have : k = 0 ∨ k = 1 := by simp at hk; omega
      rcases this with rfl | rfl
      · simpa using first msg start n bits i hi
      change block msg start (-1) bits i = _
      unfold block reference size
      (repeat' split) <;> first | rfl | omega | (repeat' first | omega | congr 1)
    · rw [ite_eq_right two]
      constructor
      · change 64 = _; unfold size; omega
      intro k hk i hi
      have : k = 0 := by simpa using hk
      subst k; simpa using first msg start n bits i hi
termination_by n

-- In FIPS 180-4's byte-aligned domain (fewer than 2^64 bits) no
-- information is lost by the wrapping multiply or logical shift.
theorem lengthByte (n i : Nat) (hn : n < 2^61) (lo : 56 ≤ i) (hi : i < 64) :
    ((UInt64.ofNat n * 8) >>> UInt64.ofNat ((63-i)*8)).toUInt8.toNat =
      n * 8 / 2^((63-i)*8) % 256 := by
  rw [UInt64.toNat_toUInt8, UInt64.toNat_shiftRight, UInt64.toNat_mul, Nat.shiftRight_eq_div_pow]
  change ((n % 2^64 * 8 % 2^64) / 2^(((63-i)*8 % 2^64) % 64)) % 256 = _
  rw [Nat.mod_eq_of_lt (by omega : n < 2^64), Nat.mod_eq_of_lt (by omega : n * 8 < 2^64),
      Nat.mod_eq_of_lt (by omega : (63-i)*8 < 2^64), Nat.mod_eq_of_lt (by omega : (63-i)*8 < 64)]

end Xylem.Core.Sha256
