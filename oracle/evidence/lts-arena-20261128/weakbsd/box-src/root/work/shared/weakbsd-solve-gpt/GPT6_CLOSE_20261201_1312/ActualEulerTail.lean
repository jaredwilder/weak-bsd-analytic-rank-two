import GridIntegral
import FearlessSeriesBracket
import FearlessExplicitClose
/-!
The REAL elliptic E2605 heat Fourier function matches the already-audited
generic signed real Euler series. Hence for any N the uniform tail bound
for its FIRST N actual coefficients is a theorem, not an assumption.
-/
namespace GPT6CloseActualEuler
open GPT6CloseGrid FearlessExplicit2605 FearlessSquarefreeAnalytic
open FearlessClose2605Final FearlessSeriesBracket Finset

noncomputable def eCoeffs (k : ℕ) : ℝ :=
  ((W 2605).LFunction (k+1) : ℝ)

noncomputable def a (n : ℕ) : ℤ :=
  (W 2605).LFunction n

noncomputable def selected (K : ℕ) : Finset ℕ :=
  (Finset.range K).image Nat.succ

theorem eCoeffs_bound (k : ℕ) :
    |eCoeffs k| ≤ ((k : ℝ)+1)^2 :=
  FearlessExplicit2605.coefficient_bound k

theorem F_eq_generic_series (t : ℝ) :
    FearlessExplicit2605.F t =
      FearlessSeriesBracket.series eCoeffs FearlessExplicit2605.C t := by
  unfold FearlessExplicit2605.F FearlessSeriesBracket.series
  apply tsum_congr
  intro k
  unfold eCoeffs FearlessSeriesBracket.q
  rw [← Real.exp_nat_mul]
  congr 1
  push_cast
  ring

theorem finite_prefix_matches
    (K : ℕ) (t : ℝ) :
    (∑ n ∈ selected K, approx a FearlessExplicit2605.C t n) =
      ∑ k ∈ Finset.range K,
        eCoeffs k * (FearlessSeriesBracket.q FearlessExplicit2605.C t)^(k+1) := by
  unfold selected
  rw [Finset.sum_image (fun _ _ _ _ h => Nat.succ_injective h)]
  apply Finset.sum_congr rfl
  intro k hk
  unfold approx a eCoeffs FearlessSeriesBracket.q
  rw [← Real.exp_nat_mul]
  congr 1
  push_cast
  ring

theorem actual_E2605_Fourier_tail
    (K : ℕ) (t : ℝ) (ht : 0 < t) :
    |FearlessExplicit2605.F t -
      (∑ n ∈ selected K, approx a FearlessExplicit2605.C t n)| ≤
      FearlessSeriesBracket.tail (FearlessSeriesBracket.q FearlessExplicit2605.C t) (K+1) := by
  let r := FearlessSeriesBracket.q FearlessExplicit2605.C t
  have hr : 0 ≤ r := (Real.exp_pos _).le
  have hr1 : r < 1 := by
    change Real.exp (-(FearlessExplicit2605.C * t)) < 1
    rw [← Real.exp_zero]
    exact Real.exp_lt_exp.mpr (neg_lt_zero.mpr (mul_pos FearlessExplicit2605.Cpos ht))
  have h := FearlessSeriesBracket.series_tail eCoeffs eCoeffs_bound hr hr1 K
  change |FearlessSeriesBracket.series eCoeffs FearlessExplicit2605.C t -
    (∑ k ∈ Finset.range K, eCoeffs k * (FearlessSeriesBracket.q FearlessExplicit2605.C t)^(k+1))| ≤ _ at h
  rw [← F_eq_generic_series t, ← finite_prefix_matches K t] at h
  exact h

#print axioms eCoeffs_bound
#print axioms F_eq_generic_series
#print axioms finite_prefix_matches
#print axioms actual_E2605_Fourier_tail
end GPT6CloseActualEuler
