import ActualEulerTail
/-! True monotonicity of the exact shifted quadratic-geometric tail.
Eliminates unverified uniform Fourier-tail assumptions from each grid cell. -/
namespace GPT6CloseActualEuler
open FearlessSeriesBracket GPT6CloseGrid

theorem quadratic_geometric_tail_mono (r s : ℝ) (N : ℕ)
    (hr : 0 ≤ r) (hrs : r ≤ s) (hs : s < 1) :
    FearlessSeriesBracket.tail r N ≤ FearlessSeriesBracket.tail s N := by
  have hr1 : r < 1 := lt_of_le_of_lt hrs hs
  have hs0 : 0 ≤ s := le_trans hr hrs
  have hd0 : 0 < 1-r := by linarith
  have hd1 : 0 < 1-s := by linarith
  unfold FearlessSeriesBracket.tail
  gcongr

#print axioms quadratic_geometric_tail_mono
end GPT6CloseActualEuler

namespace GPT6CloseActualEuler
open FearlessSeriesBracket GPT6CloseGrid

theorem q_antitone (c u t : ℝ) (hc : 0 ≤ c) (hu : u ≤ t) :
    FearlessSeriesBracket.q c t ≤ FearlessSeriesBracket.q c u := by
  unfold FearlessSeriesBracket.q
  apply Real.exp_le_exp.mpr
  have h : c*u ≤ c*t := mul_le_mul_of_nonneg_left hu hc
  linarith

#print axioms q_antitone
end GPT6CloseActualEuler

namespace GPT6CloseActualEuler
open FearlessSeriesBracket GPT6CloseGrid

theorem E2605_tail_uniform_on_right
    (K : ℕ) (u t : ℝ) (hu : 0 < u) (hut : u ≤ t) :
    |FearlessExplicit2605.F t -
      (∑ n ∈ selected K, approx a FearlessExplicit2605.C t n)| ≤
      FearlessSeriesBracket.tail (FearlessSeriesBracket.q FearlessExplicit2605.C u) (K+1) := by
  have ht : 0 < t := lt_of_lt_of_le hu hut
  have hr0 : 0 ≤ FearlessSeriesBracket.q FearlessExplicit2605.C t :=
    (Real.exp_pos _).le
  have hru : FearlessSeriesBracket.q FearlessExplicit2605.C t ≤
      FearlessSeriesBracket.q FearlessExplicit2605.C u :=
    q_antitone FearlessExplicit2605.C u t FearlessExplicit2605.Cpos.le hut
  have hsu : FearlessSeriesBracket.q FearlessExplicit2605.C u < 1 := by
    change Real.exp (-(FearlessExplicit2605.C * u)) < 1
    rw [← Real.exp_zero]
    exact Real.exp_lt_exp.mpr (neg_lt_zero.mpr
      (mul_pos FearlessExplicit2605.Cpos hu))
  exact (actual_E2605_Fourier_tail K t ht).trans
    (quadratic_geometric_tail_mono _ _ (K+1) hr0 hru hsu)

#print axioms E2605_tail_uniform_on_right
end GPT6CloseActualEuler
