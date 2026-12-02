import GeometricQuadraticTail
import Mathlib
/-!
MAIN quantitative analytic verification lemma for E80755.
A kernel-backed positive central L-value proof reduces to ONE FINITE
verified inequality: an exact finite partial sum beats a precisely
known weighted geometric tail. This is general in a_n but exact,
not a hypothetical Tunnell/Waldspurger/Gross-Zagier statement.
-/
namespace GPT6Aux80755Pos
set_option maxHeartbeats 100000000
set_option maxRecDepth 20000
open Real

/-- The nonnegative majorant series really converges. -/
theorem weighted_tail_summable (q:ℝ) (hq0:0≤q) (hq1:q<1) (K:ℕ) :
  Summable (fun j:ℕ => ((j+K+1:ℕ):ℝ)*q^(j+K+1)) := by
  have hnorm : ‖q‖<1 := by rw [Real.norm_eq_abs,abs_of_nonneg hq0]; exact hq1
  have hslinear : Summable (fun j:ℕ => (j:ℝ)*q^j) :=
    by simpa using summable_pow_mul_geometric_of_norm_lt_one 1 hnorm
  have hsgeom : Summable (fun j:ℕ => q^j) :=
    summable_geometric_of_lt_one hq0 hq1
  have hs : Summable (fun j:ℕ =>
      q^(K+1)*((j:ℝ)*q^j + ((K+1:ℕ):ℝ)*q^j)) :=
      (hslinear.add (hsgeom.mul_left _)).mul_left _
  convert hs using 1
  funext j
  push_cast
  rw [pow_add]
  ring

/-- Exact absolute q-tail bound for ANY sequence with quadratic
Hasse-type growth |a(n)|≤(n+1)², including the actual CM E80755.
No approximation, no numerical cutoffs, and no abstract big-O. -/
theorem coefficient_central_series_tail_le_geometric
    (a:ℕ→ℝ) (ha:∀n, |a n|≤((n:ℝ)+1)^2)
    (q:ℝ) (hq0:0≤q) (hq1:q<1)
    (C:ℝ) (hC:0<C) (K:ℕ) :
  |∑' j:ℕ, a (j+K) * q^(j+K+1) / (C*((j+K+1:ℕ):ℝ))| ≤
     q^(K+1)/C * (((K+1:ℕ):ℝ)/(1-q)+q/(1-q)^2) := by
  let f:ℕ→ℝ := fun j =>
    a (j+K) * q^(j+K+1) / (C*((j+K+1:ℕ):ℝ))
  let g:ℕ→ℝ := fun j =>
    ((j+K+1:ℕ):ℝ)*q^(j+K+1)/C
  have hsg : Summable g := by
    have hs := (weighted_tail_summable q hq0 hq1 K).mul_right (C⁻¹)
    simpa only [g, div_eq_mul_inv] using hs
  have hfg (j:ℕ) : ‖f j‖≤g j := by
    dsimp [f,g]
    rw [abs_div,abs_mul,abs_of_nonneg (pow_nonneg hq0 _),
       abs_of_pos (mul_pos hC (by exact_mod_cast Nat.succ_pos (j+K)))]
    have hb := ha (j+K)
    have hp : (0:ℝ)<((j+K+1:ℕ):ℝ) := by positivity
    apply (div_le_div_iff₀ (mul_pos hC hp) hC).mpr
    have hq : 0≤q^(j+K+1) := pow_nonneg hq0 _
    have hm := mul_le_mul_of_nonneg_right hb hq
    have heq : (((j+K:ℕ):ℝ)+1)^2 = (((j+K+1:ℕ):ℝ))^2 := by push_cast; ring
    rw [heq] at hm
    nlinarith [mul_self_nonneg (((j+K+1:ℕ):ℝ))]
  have hsf : Summable f := hsg.of_norm_bounded hfg
  calc
   |∑' j:ℕ, a (j+K) * q^(j+K+1) / (C*((j+K+1:ℕ):ℝ))| =
      ‖∑' j:ℕ, f j‖ := by rfl
   _ ≤ ∑' j:ℕ, ‖f j‖ := norm_tsum_le_tsum_norm hsf.norm
   _ ≤ ∑' j:ℕ, g j := hsf.norm.tsum_le_tsum hfg hsg
   _ = q^(K+1)/C * (((K+1:ℕ):ℝ)/(1-q)+q/(1-q)^2) := by
       have hg := weighted_geometric_tail_exact q hq0 hq1 K
       change (∑' j:ℕ, ((j+K+1:ℕ):ℝ)*q^(j+K+1)/C)=_
       rw [tsum_div_const,hg]
       ring

#print axioms weighted_tail_summable
#print axioms coefficient_central_series_tail_le_geometric
end GPT6Aux80755Pos
