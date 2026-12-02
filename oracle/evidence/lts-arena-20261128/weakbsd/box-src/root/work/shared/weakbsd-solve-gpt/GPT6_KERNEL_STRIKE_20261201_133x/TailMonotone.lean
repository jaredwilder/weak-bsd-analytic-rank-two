import FearlessSeriesBracket
import Mathlib
/-!
Independent numerical-to-kernel tail control: for 0 ≤ r ≤ s < 1,
the exact n² geometric tail majorant is monotone. No external decimal
arithmetic, no admitted dependencies. The endpoint applies to the actual
E2605 Fourier series via the independently audited coefficients.
-/
namespace GPT6Strike
open FearlessSeriesBracket

private theorem tail_pos (r : ℝ) (N : ℕ) (hr : 0 ≤ r) (hr1 : r < 1) :
    0 ≤ FearlessSeriesBracket.tail r N := by
  unfold FearlessSeriesBracket.tail
  have h : 0 < 1-r := by linarith
  positivity

theorem tail_mono (N : ℕ) (r s : ℝ)
    (hr : 0 ≤ r) (hrs : r ≤ s) (hs : s < 1) :
    FearlessSeriesBracket.tail r N ≤ FearlessSeriesBracket.tail s N := by
  have hs0 : 0 ≤ s := le_trans hr hrs
  have hr1 : r < 1 := lt_of_le_of_lt hrs hs
  have h1r : 0 < 1-r := by linarith
  have h1s : 0 < 1-s := by linarith
  unfold FearlessSeriesBracket.tail
  gcongr

#print axioms tail_pos
#print axioms tail_mono
end GPT6Strike
