import Xylem.Proofs.Core.Ascii

/-! Interpret the `Std.Bytes.hol` hex equations on lists of bytes. Indices and
    lengths refer to the visible slice, never to Unicode scalar positions. -/
namespace Xylem.Core.BytesHex

abbrev Bytes := List UInt8

abbrev bytes := Ascii.bytes

-- `hexDigitByte_exact` and `parseHexNibble_exact`, with the same wrapping
-- conversions, logical shift and mask as in the interpreter.
def digit (x : UInt8) : UInt8 :=
  let n : Int := x.toNat
  (Int8.ofInt (if n < 10 then 48 + n else 87 + n)).toUInt8

def nibble (x : UInt8) : Int :=
  let c : Int := x.toNat
  if 48 ≤ c ∧ c ≤ 57 then c - 48
  else if 65 ≤ c ∧ c ≤ 70 then c - 55
  else if 97 ≤ c ∧ c ≤ 102 then c - 87
  else -1

def pair (x : UInt8) := [digit (x >>> 4), digit (x &&& 15)]

def encode (xs : Bytes) := xs.flatMap pair

def pack (hi lo : Int) : UInt8 :=
  let shifted := ((Int64.ofInt hi).toUInt64 <<< 4).toInt64
  (Int8.ofInt (shifted ||| Int64.ofInt lo).toInt).toUInt8

def decode : Bytes → Option Bytes
  | [] => some []
  | [_] => none
  | a :: b :: xs =>
    if nibble a < 0 ∨ nibble b < 0 then none
    else (decode xs).map (pack (nibble a) (nibble b) :: ·)

def lower (b : UInt8) := 48 ≤ b.toNat ∧ b.toNat ≤ 57 ∨ 97 ≤ b.toNat ∧ b.toNat ≤ 102

def valid (b : UInt8) := lower b ∨ 65 ≤ b.toNat ∧ b.toNat ≤ 70

private theorem nibble_valid (x : UInt8) : ¬nibble x < 0 ↔ valid x := by
  unfold valid lower nibble
  dsimp
  repeat first | split | omega

private theorem one (x : UInt8) :
    let a := digit (x >>> 4)
    let b := digit (x &&& 15)
    lower a ∧ lower b ∧ ¬(nibble a < 0 ∨ nibble b < 0) ∧ pack (nibble a) (nibble b) = x := by
  unfold lower
  revert x
  decide

theorem encoded (xs : Bytes) :
    (encode xs).length = 2 * xs.length ∧ (∀ b ∈ encode xs, lower b) ∧ decode (encode xs) = some xs := by
  induction xs with
  | nil => exact ⟨rfl, by simp [encode], rfl⟩
  | cons x xs ih =>
    obtain ⟨ha, hb, ok, eq⟩ := one x
    change (_ :: _ :: encode xs).length = _ ∧ (∀ b ∈ _ :: _ :: encode xs, lower b) ∧
      decode (_ :: _ :: encode xs) = some (x :: xs)
    rw [decode, ite_eq_right ok, eq, ih.2.2]
    exact ⟨by simp [ih.1, Nat.mul_succ], by simpa [ha, hb] using ih.2.1, rfl⟩

/-- Exact acceptance, including an invalid nibble arbitrarily far from the start. -/
theorem accepts (xs : Bytes) :
    (decode xs).isSome = true ↔ xs.length % 2 = 0 ∧ ∀ b ∈ xs, valid b := by
  match xs with
  | [] => simp [decode]
  | [_] => simp [decode]
  | a :: b :: rest =>
    rw [decode]; split
    · rename_i h
      have bad : ¬valid a ∨ ¬valid b := by simpa [← nibble_valid] using h
      simp only [Option.isSome_none, Bool.false_eq_true, List.forall_mem_cons]
      exact ⟨False.elim, fun good => bad.elim (· good.2.1) (· good.2.2.1)⟩
    · rename_i h
      have ab : valid a ∧ valid b := by simpa only [not_or, nibble_valid] using h
      simp [accepts rest, ab.1, ab.2]; intros; omega

-- Case changes can be made independently in every position, even on an
-- input that will eventually fail. Folding A..F does not turn junk into hex.
def foldCase (x : UInt8) : UInt8 := if 65 ≤ x ∧ x ≤ 70 then x + 32 else x

theorem case_insensitive (xs : Bytes) : decode (xs.map foldCase) = decode xs := by
  have eq : ∀ x, nibble (foldCase x) = nibble x := by decide
  match xs with
  | [] | [_] => rfl
  | a :: b :: rest => simp only [List.map_cons, decode, eq, case_insensitive rest]

theorem restore (a b : UInt8) (ok : ¬(nibble a < 0 ∨ nibble b < 0)) :
    pair (pack (nibble a) (nibble b)) = [foldCase a, foldCase b] := by
  -- 256 possible input bytes for a digit and 16² possible nibble pairs.
  -- There is no enumeration of longer inputs.
  have oneDigit : ∀ c : UInt8, ¬nibble c < 0 →
      nibble c < 16 ∧ digit (UInt8.ofNat (nibble c).toNat) = foldCase c := by decide
  have two : ∀ i j : Fin 16, pair (pack i.val j.val) =
      [digit (UInt8.ofNat i.val), digit (UInt8.ofNat j.val)] := by decide
  obtain ⟨ha, ea⟩ := oneDigit a (fun bad => ok (.inl bad))
  obtain ⟨hb, eb⟩ := oneDigit b (fun bad => ok (.inr bad))
  have eq := two ⟨(nibble a).toNat, by omega⟩ ⟨(nibble b).toNat, by omega⟩
  simpa only [Int.toNat_of_nonneg (show 0 ≤ nibble a by omega), Int.toNat_of_nonneg (show 0 ≤ nibble b by omega),
    ea, eb] using eq

theorem canonical (cs xs : Bytes) (ok : decode cs = some xs) : encode xs = cs.map foldCase := by
  match cs with
  | [] => cases ok; rfl
  | [_] => cases ok
  | a :: b :: rest =>
    rw [decode] at ok
    split at ok
    · contradiction
    · rename_i digits
      obtain ⟨ys, dec, rfl⟩ := Option.map_eq_some_iff.mp ok
      change pair (pack (nibble a) (nibble b)) ++ encode ys = _
      rw [restore a b digits, canonical rest ys dec]; rfl

-- Specialize the HOL equations to scans of the full remaining suffix.
-- Array.push is append of a singleton, and Maybe is interpreted by Option.
abbrev Writer := Nat → Nat → Bytes → Bytes
abbrev Reader := Nat → Nat → Bytes → Option Bytes

structure WriteLaws (xs : Bytes) (run : Writer) : Prop where
  done : ∀ acc, run xs.length 0 acc = acc
  step : ∀ i n acc (hi : i < xs.length), i + (n+1) = xs.length →
    run i (n+1) acc = run (i+1) n (acc ++ [digit (xs[i] >>> 4)] ++ [digit (xs[i] &&& 15)])

structure ReadLaws (xs : Bytes) (run : Reader) : Prop where
  done : ∀ acc, run xs.length 0 acc = some acc
  short : ∀ i acc, i + 1 = xs.length → run i 1 acc = none
  step : ∀ i n acc (ha : i < xs.length) (hb : i+1 < xs.length), i + (n+2) = xs.length →
    run i (n+2) acc = if nibble xs[i] < 0 ∨ nibble xs[i+1] < 0 then none
      else run (i+2) n (acc ++ [pack (nibble xs[i]) (nibble xs[i+1])])

private theorem writeEq {xs run} (laws : WriteLaws xs run) (i n : Nat) (acc : Bytes) (len : i+n = xs.length) :
    run i n acc = acc ++ encode (xs.drop i) := by
  induction n generalizing i acc with
  | zero => rw [Nat.add_zero] at len; subst i; rw [laws.done, List.drop_length]; simp [encode]
  | succ n ih =>
    have hi : i < xs.length := by omega
    rw [laws.step i n acc hi len, ih _ _ (by omega), List.drop_eq_getElem_cons hi]
    simp only [encode, List.flatMap_cons, pair, List.append_assoc]; rfl

private theorem readEq {xs run} (laws : ReadLaws xs run) (i n : Nat) (acc : Bytes) (len : i+n = xs.length) :
    run i n acc = (decode (xs.drop i)).map (acc ++ ·) := by
  match n with
  | 0 => rw [Nat.add_zero] at len; subst i; rw [laws.done, List.drop_length]; simp [decode]
  | 1 => rw [laws.short i acc len, List.drop_eq_getElem_cons (show i < xs.length by omega), len,
      List.drop_length]; rfl
  | n+2 =>
    have ha : i < xs.length := by omega
    have hb : i+1 < xs.length := by omega
    rw [laws.step i n acc ha hb len, List.drop_eq_getElem_cons ha, List.drop_eq_getElem_cons hb, decode]
    split
    · rfl
    · rw [readEq laws _ n _ (by omega)]
      simp [Function.comp_def]

/-- Interpret `toHex_render`, `fromHex_odd` and `fromHex_even` together with
    the private loop laws. No assumption about round trips or UTF-8 success. -/
structure Laws (toHex : Bytes → String) (fromHex : String → Option Bytes) : Prop where
  write : ∀ xs, ∃ run, WriteLaws xs run ∧ ∀ s,
    evalUnary .stringFromUtf8 (.array ((run 0 xs.length []).map fun b => .byte b.toNat)) (.adt "Result") =
      .ok (.ctor "Result" 1 [.string s]) → toHex xs = s
  odd : ∀ s, (bytes s).length % 2 ≠ 0 → fromHex s = none
  even : ∀ s, (bytes s).length % 2 = 0 → ∃ run, ReadLaws (bytes s) run ∧ fromHex s = run 0 (bytes s).length []

variable {toHex : Bytes → String} {fromHex : String → Option Bytes}

theorem Laws.output (h : Laws toHex fromHex) (xs : Bytes) : bytes (toHex xs) = encode xs := by
  obtain ⟨run, laws, finish⟩ := h.write xs
  obtain ⟨back, ok⟩ := Ascii.utf8 (encode xs) fun b hb => by
    have h := (encoded xs).2.1 b hb; unfold lower at h; omega
  rw [finish _ (by simpa [writeEq laws 0 xs.length [] (Nat.zero_add _)] using ok)]
  exact back

theorem Laws.input (h : Laws toHex fromHex) (s : String) : fromHex s = decode (bytes s) := by
  by_cases even : (bytes s).length % 2 = 0
  · obtain ⟨run, laws, eq⟩ := h.even s even
    rw [eq, readEq laws _ _ _ (Nat.zero_add _)]
    simp
  · rw [h.odd s even]
    have bad : (decode (bytes s)).isSome ≠ true := fun good => even ((accepts _).mp good).1
    cases eq : decode (bytes s) <;> simp_all

theorem Laws.roundTrip (h : Laws toHex fromHex) (xs : Bytes) :
    (bytes (toHex xs)).length = 2 * xs.length ∧ (∀ b ∈ bytes (toHex xs), lower b) ∧
    fromHex (toHex xs) = some xs := by
  rw [h.input, h.output]; exact encoded xs

theorem Laws.acceptsExactly (h : Laws toHex fromHex) (s : String) :
    (fromHex s).isSome = true ↔ (bytes s).length % 2 = 0 ∧ ∀ b ∈ bytes s, valid b := by
  rw [h.input, accepts]

theorem Laws.canonicalize (h : Laws toHex fromHex) (s : String) (xs : Bytes) (ok : fromHex s = some xs) :
    bytes (toHex xs) = (bytes s).map foldCase := by
  rw [h.input] at ok
  rw [h.output, canonical _ _ ok]

end Xylem.Core.BytesHex
