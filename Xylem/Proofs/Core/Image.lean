import Std

/-! Geometry behind `Std/Image.hol`. Interpret the checked offset, clipping
and loop equations in mathematical integers; no assumption that the public
record was made by `new`, or even that its last row is complete. -/
namespace Xylem.Core.Pixels

def limit : Int := 9223372036854775807

def inside (w h x y : Int) := 0 ≤ x ∧ x < w ∧ 0 ≤ y ∧ y < h

def present (w h len x y : Int) := inside w h x y ∧ (y*w + x)*4 + 3 < len

-- The fast path and the quotient guard implement exactly the same
-- mathematical address test, including the last complete pixel.
theorem address {w h len x y : Int} (cap : len ≤ limit) :
    (inside w h x y ∧ ((w ≤ 8192 ∧ y < 8192) ∨
      (x < limit/4 ∧ y ≤ (limit/4 - 1 - x)/w)) ∧ (y*w+x)*4+3 < len) ↔
      present w h len x y := by
  refine ⟨fun ⟨p,_,a⟩ => ⟨p,a⟩, fun ⟨p,a⟩ => ⟨p, Or.inr ?_, a⟩⟩
  unfold inside at p
  have := Int.mul_nonneg p.2.2.1 (by omega : 0 ≤ w)
  rw [Int.le_ediv_iff_mul_le (by omega : 0 < w)]
  omega

-- Two distinct on-canvas points have disjoint four-byte intervals.
theorem separate {w h x y u v : Int} (p : inside w h x y) (q : inside w h u v)
    (diff : x ≠ u ∨ y ≠ v) :
    (y*w+x)*4+3 < (v*w+u)*4 ∨ (v*w+u)*4+3 < (y*w+x)*4 := by
  unfold inside at *
  rcases Int.lt_trichotomy y v with hv|hv|hv
  · have := Int.mul_le_mul_of_nonneg_right (by omega : y+1 ≤ v) (by omega : 0 ≤ w)
    rw [Int.add_mul, Int.one_mul] at this
    omega
  · subst v; omega
  · have := Int.mul_le_mul_of_nonneg_right (by omega : v+1 ≤ y) (by omega : 0 ≤ w)
    rw [Int.add_mul, Int.one_mul] at this
    omega

def clip (x size bound cap : Int) :=
  let hi := if bound < cap then bound else cap
  let stop := if 0 ≤ x ∧ limit - x < size then limit else x + size
  if size ≤ 0 ∨ bound ≤ 0 ∨ cap ≤ 0 then 0 else
  if hi ≤ stop then hi else if stop ≤ 0 then 0 else stop

theorem clipped {p bound cap : Int} (x size : Int) (hp : 0 ≤ p) (hb : p < bound)
    (hc : p < cap) (hl : p < limit) :
    (max 0 x ≤ p ∧ p < clip x size bound cap) ↔ (x ≤ p ∧ p < x + size) := by
  unfold clip
  dsimp only
  (repeat' split) <;> omega

def rows (n w : Int) := if w ≤ 0 ∨ n ≤ 0 then 0 else (n - 1) / w + 1

theorem available {w h len x y : Int} (p : present w h len x y) :
    x < len / 4 ∧ y < rows (len / 4) w := by
  unfold present inside at p
  have := Int.mul_nonneg p.1.2.2.1 (by omega : 0 ≤ w)
  have le : y ≤ (len / 4 - 1) / w := (Int.le_ediv_iff_mul_le (by omega : 0 < w)).mpr (by omega)
  unfold rows
  split <;> omega

-- At a fixed readable pixel, read-after-write and separation reduce
-- setPixel to a conditional update. Lift it through both tail loops.
variable {S C : Type} {read : S → C} {put : S → Int → Int → S} {u v : Int} {c : C}

def row (put : S → Int → Int → S) (y : Int) : Nat → Int → S → S
  | 0, _, s => s
  | n+1, x, s => row put y n (x+1) (put s x y)

def rect (put : S → Int → Int → S) (x : Int) (width : Nat) : Nat → Int → S → S
  | 0, _, s => s
  | n+1, y, s => rect put x width n (y+1) (row put y width x s)

theorem row_read (law : ∀ s x y, read (put s x y) = if x = u ∧ y = v then c else read s)
    (n : Nat) (x y : Int) (s : S) :
    read (row put y n x s) = if x ≤ u ∧ u < x+n ∧ y = v then c else read s := by
  induction n generalizing x s with
  | zero => simp [row]; omega
  | succ n ih => rw [row, ih, law]; (repeat' split) <;> first | rfl | omega

theorem rect_read (law : ∀ s x y, read (put s x y) = if x = u ∧ y = v then c else read s)
    (w n : Nat) (x y : Int) (s : S) :
    read (rect put x w n y s) = if (x ≤ u ∧ u < x+w) ∧ (y ≤ v ∧ v < y+n) then c else read s := by
  induction n generalizing y s with
  | zero => simp [rect]; omega
  | succ n ih => rw [rect, ih, row_read law]; (repeat' split) <;> first | rfl | omega

theorem fill_read (law : ∀ s x y, read (put s x y) = if x = u ∧ y = v then c else read s)
    {width height len : Int} (p : present width height len u v) (cap : len ≤ limit)
    (x y w h : Int) (s : S) :
    let x₀ := max 0 x
    let y₀ := max 0 y
    let a := clip x w width (len/4)
    let b := clip y h height (rows (len/4) width)
    read (if a ≤ x₀ ∨ b ≤ y₀ then s else rect put x₀ (a-x₀).toNat (b-y₀).toNat y₀ s) =
      if (x ≤ u ∧ u < x+w) ∧ (y ≤ v ∧ v < y+h) then c else read s := by
  obtain ⟨hu,hv⟩ := available p
  have h₁ := clipped x w p.1.1 p.1.2.1 hu (by unfold limit at *; omega)
  have h₂ := clipped y h p.1.2.2.1 p.1.2.2.2 hv (by
    have l : rows (len/4) width ≤ len/4 := by
      have hn := p.1.1
      have l := Int.ediv_le_self width (by omega : 0 ≤ len/4 - 1)
      unfold rows; split <;> omega
    unfold limit at *; omega)
  dsimp only
  simp only [← h₁, ← h₂]
  split
  · split <;> first | rfl | omega
  · rw [rect_read law]; (repeat' split) <;> first | rfl | omega

end Xylem.Core.Pixels

/-! Consequences of the channel and row equations, not a proof that an
arbitrary byte stream is a well-formed file. In particular, no validation
of the QOI trailer or of unused BMP header fields is assumed. -/
namespace Xylem.Core.ImageCodec

theorem littleOrBig32 (x : Int) (lo : 0 ≤ x) (hi : x < 4294967296) :
    x % 256 + x / 256 % 256 * 256 + x / 65536 % 256 * 65536 +
      x / 16777216 % 256 * 16777216 = x := by omega

theorem signed32 (x : Int) (lo : -2147483648 ≤ x) (hi : x < 2147483648) :
    let u := x % 4294967296
    (if 2147483648 ≤ u then u - 4294967296 else u) = x := by
  dsimp; split <;> omega

-- The smallest multiple of four containing every 24-bit channel.
theorem stride24 (w : Nat) :
    let stride := (w*3+3)/4*4
    stride % 4 = 0 ∧ w*3 ≤ stride ∧ stride < w*3+4 := by dsimp; omega

-- Index k within a window of h full rows; top-down advances the
-- base, bottom-up leaves it fixed and takes the last remaining row.
theorem window (base stride h k : Nat) (lt : k < h) :
    (h-k)*stride - stride = (h-1-k)*stride ∧
    base + k*stride + stride ≤ base + h*stride ∧
    base + (h-1-k)*stride + stride ≤ base + h*stride := by
  have a := Nat.mul_le_mul_right stride (show k+1 ≤ h by omega)
  have b := Nat.mul_le_mul_right stride (show h-1-k+1 ≤ h by omega)
  have c := congrArg (· * stride) (show h-1-k+1 = h-k by omega)
  simp only [Nat.add_mul, Nat.one_mul] at a b c
  omega

abbrev RGBA := UInt8 × UInt8 × UInt8 × UInt8

def swap : RGBA → RGBA | (r,g,b,a) => (b,g,r,a)

def bottomUp (rows : List (List RGBA)) := rows.reverse.map (List.map swap)

-- At the level of 4-byte groups (no padding for 32-bit rows), the two
-- traversals invert each other, including alpha and row orientation.
theorem bgra32 (xs : List (List RGBA)) : bottomUp (bottomUp xs) = xs := by
  have hs : swap ∘ swap = id := by funext p; rfl
  have hr : List.map swap ∘ List.map swap = id := by funext p; simp [List.map_map, hs]
  simp [bottomUp, List.map_map, hr]

def diff (x : Int) := if x % 256 ≥ 128 then x % 256 - 256 else x % 256

theorem add_diff (pr r : Int) (lo : 0 ≤ r) (hi : r < 256) :
    (pr + diff (r-pr)) % 256 = r := by unfold diff; split <;> omega

theorem add_luma (pr r dg : Int) (lo : 0 ≤ r) (hi : r < 256) :
    (pr + dg + diff (diff (r-pr) - dg)) % 256 = r := by
  unfold diff; (repeat' split) <;> omega

-- For each applicable delta opcode, the tag and all fields round-trip.
theorem diffFields (r g b : Int) (hr : -2 ≤ r ∧ r ≤ 1)
    (hg : -2 ≤ g ∧ g ≤ 1) (hb : -2 ≤ b ∧ b ≤ 1) :
    let tag := 64 + (r+2)*16 + (g+2)*4 + (b+2)
    tag/64 = 1 ∧ tag/16%4-2 = r ∧ tag/4%4-2 = g ∧ tag%4-2 = b := by dsimp; omega

theorem lumaFields (g rg bg : Int) (hg : -32 ≤ g ∧ g ≤ 31)
    (hr : -8 ≤ rg ∧ rg ≤ 7) (hb : -8 ≤ bg ∧ bg ≤ 7) :
    let tag := 128 + (g+32)
    let payload := (rg+8)*16 + (bg+8)
    tag/64 = 2 ∧ tag%64-32 = g ∧ 0 ≤ payload ∧ payload < 256 ∧
      payload/16-8 = rg ∧ payload%16-8 = bg := by dsimp; omega

theorem runFields (n : Int) (lo : 1 ≤ n) (hi : n ≤ 62) :
    let tag := 192 + (n-1)
    192 ≤ tag ∧ tag < 254 ∧ tag%64+1 = n := by dsimp; omega

end Xylem.Core.ImageCodec
