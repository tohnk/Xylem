import Std

/-! Integer interpretation of the checked `Std.Audio` PCM and RIFF equations.
This concerns byte offsets and signed words, not a model of the FPU. -/
namespace Xylem.Core.Wav

def signed16 (lo hi : Int) : Int :=
  let w := lo + hi * 256
  if w ≥ 32768 then w - 65536 else w

theorem signed16_limits {lo hi : Int} (l : 0 ≤ lo ∧ lo < 256) (h : 0 ≤ hi ∧ hi < 256) :
    -32768 ≤ signed16 lo hi ∧ signed16 lo hi ≤ 32767 := by
  unfold signed16; dsimp; split <;> omega

-- Euclidean division, including negative PCM samples, as in pushLe16.
theorem signed16_roundtrip {x : Int} (hx : -32768 ≤ x ∧ x ≤ 32767) :
    signed16 (x % 256) (x / 256 % 256) = x := by
  unfold signed16; dsimp; split <;> omega

-- Every byte of a complete frame belongs to exactly one sample, and
-- each read of that sample stays in the selected data chunk.
theorem frame {off size ch j : Int} (channels : ch = 1 ∨ ch = 2)
    (whole : size % (ch * 2) = 0) (inData : off ≤ j ∧ j < off + size) :
    size / 2 % ch = 0 ∧ ∃ i, 0 ≤ i ∧ i < size / 2 ∧ off + 2*i ≤ j ∧ j < off + 2*i + 2 ∧
      off + 2*i + 2 ≤ off + size ∧ ∀ k, off + 2*k ≤ j → j < off + 2*k + 2 → k = i := by
  constructor
  · rcases channels with rfl | rfl <;> omega
  · refine ⟨(j-off)/2, ?_⟩
    rcases channels with rfl | rfl <;> refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> first | intro k h1 h2; omega | omega

def advance (p s n : Int) : Int := if p + s < n then p + s + s % 2 else p + s

-- The candidate is the padded endpoint, clipped only at EOF. All
-- nonterminal headers remain even-aligned, including after unknown chunks.
theorem advance_spec {i s n : Int} (aligned : i % 2 = 0) (size : 0 ≤ s)
    (fits : s ≤ n - (i+8)) :
    let j := advance (i+8) s n
    i+8 ≤ j ∧ j = min n (i+8+s+s%2) ∧ (j = n ∨ j % 2 = 0) := by
  unfold advance; dsimp; split <;> omega

-- Join the header-size and per-sample equations. Even the largest
-- admitted file fits the decoder's 32-bit unsigned size fields. Every
-- legal sample has both bytes in the payload, including the last one.
theorem encodedSize {sr ch n : Int} (rate : 1 ≤ sr ∧ sr ≤ 384000)
    (channels : ch = 1 ∨ ch = 2) (size : 0 ≤ n ∧ n ≤ 1073741800) (whole : n % ch = 0) :
    44 + n*2 = (36 + n*2) + 8 ∧ 44 + n*2 < 2^31 ∧
    0 < sr*ch*2 ∧ sr*ch*2 ≤ 1536000 ∧ (n*2) % (ch*2) = 0 ∧
    ∀ i : Int, (0 ≤ i ∧ i < n) ↔ (44 ≤ 44 + i*2 ∧ 45 + i*2 < 44 + n*2) := by
  rcases channels with rfl | rfl <;> refine ⟨?_, ?_, ?_, ?_, ?_, fun i => ?_⟩ <;> omega

end Xylem.Core.Wav

namespace Xylem.Core.Audio

-- A mixer step visits exactly the mathematical overlap. Here p + i is
-- unbounded integer arithmetic; the implementation never computes it.
-- Empty inputs and both extreme signed offsets are included.
theorem placement {m n p : Int} (dst : 0 ≤ m ∧ m < 2^63) (src : 0 ≤ n ∧ n < 2^63) :
    if m ≤ p ∨ p ≤ -n then
      ∀ i, 0 ≤ i → i < n → p + i < 0 ∨ m ≤ p + i
    else
      let first := if p < 0 then -p else 0
      let start := if p < 0 then 0 else p
      let rem := if p < 0 then n + p else n
      0 ≤ first ∧ first ≤ n ∧ 0 ≤ start ∧ start ≤ m ∧ 0 ≤ rem ∧ first + rem = n ∧
      ∀ k, (0 ≤ k ∧ k < rem ∧ start + k < m) ↔
        (0 ≤ first + k ∧ first + k < n ∧ 0 ≤ p + (first + k) ∧ p + (first + k) < m ∧
         start + k = p + (first + k) ∧ first + k + 1 < 2^63 ∧ start + k + 1 < 2^63) := by
  split
  · intros; omega
  · dsimp; split <;> refine ⟨?_, ?_, ?_, ?_, ?_, ?_, fun k => ?_⟩ <;> omega

end Xylem.Core.Audio
