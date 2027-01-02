import Xylem.Core.BitWires
import Xylem.Core.Eval

namespace Xylem.Core.BitWires

/-- Interpret expressions independently, by whole-word operations. -/
def eval (ρ : String → Nat) : Expr → Nat
  | .input x => ρ x
  | .lit n => n
  | .low w x => eval ρ x % 2 ^ w
  | .shl k x => eval ρ x <<< k
  | .shr k x => eval ρ x >>> k
  | .band x y => eval ρ x &&& eval ρ y
  | .bor x y => eval ρ x ||| eval ρ y

private def readWire (ρ : String → Nat) : Wire → Bool
  | .bit key i => (ρ key).testBit i
  | .val b => b
  | .gate g a b => if g then readWire ρ a && readWire ρ b else readWire ρ a || readWire ρ b

private theorem read_combine (ρ : String → Nat) (g : Bool) (x y : Wire) :
    readWire ρ (combine g x y) = if g then readWire ρ x && readWire ρ y else readWire ρ x || readWire ρ y := by
  unfold combine
  split
  · rename_i b; cases b <;> cases g <;> simp [readWire]
  · rename_i _ b _; cases b <;> cases g <;> simp [readWire]
  · rfl

private theorem wire_sound (ρ : String → Nat) (e : Expr) (i : Nat) :
    readWire ρ (wire e i) = (eval ρ e).testBit i := by
  induction e generalizing i with
  | input | lit => rfl
  | low w x ih =>
    by_cases h : i < w <;> simp [wire, h, eval, Nat.testBit_mod_two_pow, ih, readWire]
  | shl k x ih =>
    by_cases h : k ≤ i <;> simp [wire, h, eval, Nat.testBit_shiftLeft, ih, readWire]
  | shr k x ih => simp [wire, eval, Nat.testBit_shiftRight, ih]
  | band x y a b | bor x y a b => simp [wire, read_combine, eval, a, b]

/-- Successful comparisons preserve all low bits for *every* assignment,
    including arbitrary words in every uninterpreted input position. -/
theorem agree_sound (ρ : String → Nat) (w : Nat) (a b : Expr) (h : agree w a b = true) :
    eval ρ a % 2 ^ w = eval ρ b % 2 ^ w := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_mod_two_pow, Nat.testBit_mod_two_pow]
  by_cases hi : i < w
  · have eq := of_decide_eq_true (List.all_eq_true.mp h i (List.mem_range.mpr hi))
    rw [← wire_sound, ← wire_sound, eq]
  · simp [hi]

/-! Interpreter fidelity of the individual primitives used in a comparison.
    Signed inputs are represented by their two's-complement bits. -/

def operand (w : IntWidth) (n : Nat) : Val :=
  match w with
  | .u8 => .byte n
  | .u32 => .uint32 n
  | .u64 => .uint64 n
  | .i32 => .int32 (UInt32.ofNat n).toInt32.toInt
  | .i64 => .int (UInt64.ofNat n).toInt64.toInt

def bits : IntWidth → EvalResult → Option Nat
  | .u8, .ok (.byte n) | .u32, .ok (.uint32 n) | .u64, .ok (.uint64 n) => some n
  | .i32, .ok (.int32 n) => some (Int32.ofInt n).toUInt32.toNat
  | .i64, .ok (.int n) => some (Int64.ofInt n).toUInt64.toNat
  | _, _ => none

/-- The model uses natural-number AND, OR and shifts, truncating after
    left shifts. Match `evalBinary` for all five integer types. -/
theorem binary (w : IntWidth) (x y k : Nat) (hx : x < 2 ^ w.bitWidth) (hy : y < 2 ^ w.bitWidth)
    (hk : k < w.bitWidth) :
    let a := operand w x
    let b := operand w y
    bits w (evalBinary (.intBitAnd w) a b) = some (x &&& y) ∧
    bits w (evalBinary (.intBitOr w) a b) = some (x ||| y) ∧
    bits w (evalBinary (.intShl w) a (.int k)) = some ((x <<< k) % 2 ^ w.bitWidth) ∧
    bits w (evalBinary (.intLshr w) a (.int k)) = some (x >>> k) := by
  have small : k < 2 ^ w.bitWidth := by cases w <;> simp [IntWidth.bitWidth] at * <;> omega
  have valid : ¬((k : Int) < 0 ∨ (k : Int) ≥ w.bitWidth) := by omega
  cases w <;> simp only [IntWidth.bitWidth, show ((64 : Nat) : Int) = 64 by rfl,
    show ((32 : Nat) : Int) = 32 by rfl, show ((8 : Nat) : Int) = 8 by rfl] at hx hy hk small valid ⊢ <;>
    simp only [operand, evalBinary, Bool.or_eq_true, decide_eq_true_eq, valid, ↓reduceIte,
      bits, Int32.ofInt_toInt, Int64.ofInt_toInt, Int32.toUInt32_and, Int32.toUInt32_or,
      Int64.toUInt64_and, Int64.toUInt64_or, UInt32.toUInt32_toInt32, UInt64.toUInt64_toInt64,
      UInt8.toNat_and, UInt8.toNat_or, UInt32.toNat_and, UInt32.toNat_or, UInt64.toNat_and, UInt64.toNat_or,
      UInt8.toNat_shiftLeft, UInt32.toNat_shiftLeft, UInt64.toNat_shiftLeft, UInt8.toNat_shiftRight,
      UInt32.toNat_shiftRight, UInt64.toNat_shiftRight, Int.toNat_natCast, UInt8.toNat_ofNat',
      UInt32.toNat_ofNat', UInt64.toNat_ofNat', Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hy,
      Nat.mod_eq_of_lt small, Nat.mod_eq_of_lt hk, and_self]

/-- Reading the same bits back as an integer is injective on the stated
    domain. In particular one cannot drop `inI64` on a logical `Int`. -/
theorem signed64 (x : Int) (lo : i64Min ≤ x) (hi : x ≤ i64Max) :
    operand .i64 (Int64.ofInt x).toUInt64.toNat = .int x := by
  unfold i64Min at lo; unfold i64Max at hi
  rw [operand, UInt64.ofNat_toNat, Int64.toInt64_toUInt64, Int64.toInt_ofInt_of_le (by omega) (by omega)]

theorem signed32 (x : Int) (lo : i32Min ≤ x) (hi : x ≤ i32Max) :
    operand .i32 (Int32.ofInt x).toUInt32.toNat = .int32 x := by
  unfold i32Min at lo; unfold i32Max at hi
  rw [operand, UInt32.ofNat_toNat, Int32.toInt32_toUInt32, Int32.toInt_ofInt_of_le (by omega) (by omega)]

/-- The four wrapping conversions from Int retain exactly the low bits,
    even when the original integer is negative. -/
theorem wrapping (x : Int) :
    let n := (Int64.ofInt x).toUInt64.toNat
    bits .u8 (evalUnary .byteWrapFromInt (.int x) .byte) = some (n % 2^8) ∧
    bits .u32 (evalUnary .uint32WrapFromInt (.int x) .uint32) = some (n % 2^32) ∧
    bits .i32 (evalUnary .int32WrapFromInt (.int x) .int32) = some (n % 2^32) ∧
    bits .u64 (evalUnary .uint64WrapFromInt (.int x) .uint64) = some n := by
  simp only [evalUnary, bits, Int32.ofInt_toInt, ← Int8.toNat_toBitVec, ← Int32.toNat_toBitVec,
    ← Int64.toNat_toBitVec, Int8.toBitVec_ofInt, Int32.toBitVec_ofInt, Int64.toBitVec_ofInt,
    BitVec.toNat_ofInt, Option.some.injEq]
  have keep (w : Nat) (h : w ≤ 64) : (x % (↑(2^w : Nat) : Int)).toNat =
      (x % (↑(2^64 : Nat) : Int)).toNat % 2^w := by
    have low := Int.emod_emod_of_dvd x (Int.natCast_dvd_natCast.mpr (Nat.pow_dvd_pow 2 h))
    rw [← low, Int.toNat_emod (Int.emod_nonneg _ (by decide)) (Int.natCast_nonneg _), Int.toNat_natCast]
  exact ⟨keep 8 (by decide), keep 32 (by decide), keep 32 (by decide), trivial⟩

/-- The remaining casts are either zero extension or same-width bitcasts.
    Signed widening (e.g. Int32.toInt) is deliberately *not* on this list. -/
theorem casts (b : UInt8) (x : UInt32) (y : UInt64) (z : Int32) :
    bits .i64 (evalUnary .byteToInt (.byte b.toNat) .int) = some b.toNat ∧
    bits .i64 (evalUnary .uint32ToInt (.uint32 x.toNat) .int) = some x.toNat ∧
    bits .i64 (evalUnary .uint64WrapToInt (.uint64 y.toNat) .int) = some y.toNat ∧
    bits .i32 (evalUnary .int32FromUInt32 (.uint32 x.toNat) .int32) = some x.toNat ∧
    bits .u32 (evalUnary .uint32FromInt32 (.int32 z.toInt) .uint32) = some z.toUInt32.toNat := by
  have ext (n : Nat) (hn : n < 2^64) : (Int64.ofInt (Int.ofNat n)).toUInt64.toNat = n := by
    rw [← Int64.toNat_toBitVec, Int64.toBitVec_ofInt, BitVec.toNat_ofInt]
    change ((n : Int) % ↑(2^64 : Nat)).toNat = n
    rw [← Int.natCast_emod, Int.toNat_natCast, Nat.mod_eq_of_lt hn]
  simp only [evalUnary, bits, UInt32.ofNat_toNat, UInt64.ofNat_toNat, Int32.ofInt_toInt,
    Int64.ofInt_toInt, UInt32.toUInt32_toInt32, UInt64.toUInt64_toInt64,
    ext b.toNat (by have := b.toNat_lt; omega), ext x.toNat (by have := x.toNat_lt; omega), and_self]

end Xylem.Core.BitWires
