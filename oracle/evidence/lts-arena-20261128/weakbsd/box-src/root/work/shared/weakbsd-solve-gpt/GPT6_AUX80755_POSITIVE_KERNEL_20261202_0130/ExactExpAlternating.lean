import PiMachinRational
import Mathlib
/-!
EXACT finite rational EXPreal bounds for the huge auxiliary twist
80755 numerical certificate. This is the finite alternating Taylor
majorant used by the independent Python interval arithmetic, with
all infinite-series error and sign handled by Mathlib kernel.
-/
namespace GPT6Aux80755Pos
set_option maxHeartbeats 100000000
set_option maxRecDepth 20000
open Real

private noncomputable def expTerm (x:ℝ) (n:ℕ) : ℝ := x^n/((n.factorial:ℕ):ℝ)

private theorem expTerm_antitone (x:ℝ) (hx0:0≤x) (hx1:x≤1) :
  Antitone (expTerm x) := by
  apply antitone_nat_of_succ_le
  intro n
  unfold expTerm
  have hpow : x^(n+1)≤x^n := by
    rw [pow_succ]
    exact mul_le_of_le_one_right (pow_nonneg hx0 n) hx1
  have hfact : ((n.factorial:ℕ):ℝ)≤(((n+1).factorial:ℕ):ℝ) := by
    exact_mod_cast Nat.factorial_le (Nat.le_succ n)
  exact (div_le_div_of_nonneg_right hpow (by positivity)).trans
    (div_le_div_of_nonneg_left (pow_nonneg hx0 _) (by positivity) hfact)

private theorem expTerm_summable (x:ℝ) :
  Summable (expTerm x) := by
  change Summable (fun n:ℕ => x^n / ((n.factorial:ℕ):ℝ))
  exact NormedSpace.expSeries_div_summable x

private theorem expTerm_alternating_sum (x:ℝ) :
   (∑' n:ℕ, (-1:ℝ)^n*expTerm x n)=Real.exp (-x) := by
  calc
   (∑' n:ℕ, (-1:ℝ)^n*expTerm x n) =
      (∑' n:ℕ, (-x)^n/((n.factorial:ℕ):ℝ)) := by
        apply tsum_congr
        intro n
        unfold expTerm
        rw [neg_pow]
        ring
   _ = Real.exp (-x) := by
      rw [Real.exp_eq_exp_ℝ]
      exact (congrFun (NormedSpace.exp_eq_tsum_div (𝔸 := ℝ)) (-x)).symm

noncomputable def expPoly (x:ℝ) (N:ℕ) : ℝ :=
  ∑ n∈Finset.range N, (-1:ℝ)^n*x^n/((n.factorial:ℕ):ℝ)

/-- EXACT alternating 10-term LOWER and 9-term UPPER exponential
bounds valid for x in [0,1]. This directly certifies the numerical
qL/qU interval logic without trusting floating-point arithmetic. -/
theorem exp_neg_poly_10_9_bounds (x:ℝ) (hx0:0≤x) (hx1:x≤1) :
    expPoly x 10 ≤ Real.exp (-x) ∧ Real.exp (-x) ≤ expPoly x 9 := by
  have hs : Summable (expTerm x) := expTerm_summable x
  have hanti : Antitone (expTerm x) := expTerm_antitone x hx0 hx1
  have hlim := hs.tendsto_alternating_series_tsum
  rw [expTerm_alternating_sum] at hlim
  constructor
  · have hh := hanti.alternating_series_le_tendsto hlim 5
    simpa only [expPoly,expTerm,mul_div_assoc,show 2*5=10 by norm_num] using hh
  · have hh := hanti.tendsto_le_alternating_series hlim 4
    simpa only [expPoly,expTerm,mul_div_assoc,show 2*4+1=9 by norm_num] using hh

#print axioms exp_neg_poly_10_9_bounds
end GPT6Aux80755Pos
