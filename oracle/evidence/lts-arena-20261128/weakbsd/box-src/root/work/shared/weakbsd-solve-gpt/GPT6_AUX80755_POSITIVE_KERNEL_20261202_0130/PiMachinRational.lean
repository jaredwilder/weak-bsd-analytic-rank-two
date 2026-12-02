import Mathlib.Analysis.Real.Pi.Leibniz
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib
/-!
CERTIFIED MACHINE-EXACT 15 digit pi bounds to anchor 80755
auxiliary-twist q=exp(-C) finite rational interval evidence.
Use mathlib's *proven* John Machin identity + rigorous alternating
arctan Maclaurin series error, not a numerically guessed pi bound.
-/
namespace GPT6Aux80755Pos
set_option maxHeartbeats 100000000
set_option maxRecDepth 20000
open Real

private noncomputable def atanPositiveTerm (x:ℝ) (n:ℕ) : ℝ := x^(2*n+1)/((2*n+1:ℕ):ℝ)

/-- The nonalternating arctan coefficient decreases and is summable
for any x between 0 and1; exact rational inequalities. -/
private theorem atanTerm_antitone {x:ℝ} (hx0:0≤x) (hx1:x≤1) :
  Antitone (atanPositiveTerm x) := by
  apply antitone_nat_of_succ_le
  intro n
  unfold atanPositiveTerm
  have hpow : x^(2*(n+1)+1) ≤ x^(2*n+1) := by
    apply pow_le_pow_of_le_one hx0 hx1
    omega
  apply (div_le_div_of_nonneg_right hpow (by positivity)).trans
  apply div_le_div_of_nonneg_left (pow_nonneg hx0 _) (by positivity)
  norm_cast
  omega

private theorem atanTerm_summable {x:ℝ} (hx0:0≤x) (hx1:x<1) :
  Summable (atanPositiveTerm x) := by
  have hq0 : 0≤x^2 := sq_nonneg x
  have hq1 : x^2<1 := by nlinarith
  have hs : Summable (fun n:ℕ => x*(x^2)^n) :=
     (summable_geometric_of_lt_one hq0 hq1).mul_left x
  apply hs.of_nonneg_of_le
  · intro n
    unfold atanPositiveTerm
    positivity
  · intro n
    unfold atanPositiveTerm
    have he : x^(2*n+1)=x*(x^2)^n := by ring
    rw [he]
    exact div_le_self (mul_nonneg hx0 (pow_nonneg hq0 n)) (by norm_cast; omega)

/-- Upper/lower rational alternating series error estimate for
arctan x (not invoking any unproved transcendence oracle). -/
theorem atan_rational_error_bound (x:ℝ) (hx0:0≤x) (hx1:x<1) (N:ℕ) :
  |Real.arctan x -
   ∑ n∈Finset.range N, (-1:ℝ)^n*x^(2*n+1)/((2*n+1:ℕ):ℝ)| ≤
     x^(2*N+1)/((2*N+1:ℕ):ℝ) := by
  have hnorm:‖x‖<1 := by rw [Real.norm_eq_abs,abs_of_nonneg hx0]; exact hx1
  have hs := Real.hasSum_arctan hnorm
  have hf := alternating_series_error_bound (atanPositiveTerm x)
    (atanTerm_antitone hx0 hx1.le)
    (atanTerm_summable hx0 hx1) N
  have he : (∑' n:ℕ, (-1:ℝ)^n * atanPositiveTerm x n) = Real.arctan x := by
    simpa only [atanPositiveTerm,mul_div_assoc] using hs.tsum_eq
  rw [he] at hf
  simpa only [atanPositiveTerm,mul_div_assoc] using hf

/-- Exactly the rational interval used by external E80755
fixedpoint proof: no unverified pi digits. -/
theorem pi_15_digits_exact :
 (314159265358979:ℝ)/100000000000000 < Real.pi ∧
 Real.pi < (314159265358980:ℝ)/100000000000000 := by
  have h5 := atan_rational_error_bound (1/5:ℝ) (by norm_num) (by norm_num) 12
  have h239 := atan_rational_error_bound (1/239:ℝ) (by norm_num) (by norm_num) 5
  have hMachin := Real.four_mul_arctan_inv_5_sub_arctan_inv_239
  norm_num [Finset.sum_range_succ, Finset.sum_range_zero] at h5 h239
  rw [show (5:ℝ)⁻¹=1/5 by norm_num,
      show (239:ℝ)⁻¹=1/239 by norm_num] at hMachin
  constructor <;> nlinarith [abs_le.mp h5,abs_le.mp h239]

#print axioms atan_rational_error_bound
#print axioms pi_15_digits_exact
end GPT6Aux80755Pos
