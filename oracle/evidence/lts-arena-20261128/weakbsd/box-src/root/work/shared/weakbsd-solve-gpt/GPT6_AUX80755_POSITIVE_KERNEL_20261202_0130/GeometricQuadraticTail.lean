import Mathlib
/-!
Exact deterministic analytic tail bound for auxiliary twist E80755.
This produces a *closed rational formula* for the tail of
|a_n|/n ≤ n times q^n (with n>K). For kernel certification of
E80755 central L value and eventual true GZ linkage.
-/
namespace GPT6Aux80755Pos
set_option maxHeartbeats 100000000
set_option maxRecDepth 20000
open Real

/-- The nonnegative weighted geometric tail is EXACTLY expressible
in a rational function of q. This is not a floating-point estimate. -/
theorem weighted_geometric_tail_exact
    (q:ℝ) (hq0:0≤q) (hq1:q<1) (K:ℕ) :
  (∑' j:ℕ, ((j+K+1:ℕ):ℝ)*q^(j+K+1)) =
   q^(K+1)*(((K+1:ℕ):ℝ)/(1-q)+q/(1-q)^2) := by
  have hnorm : ‖q‖<1 := by rw [Real.norm_eq_abs,abs_of_nonneg hq0]; exact hq1
  have hslinear : Summable (fun j:ℕ => (j:ℝ)*q^j) :=
    by simpa using summable_pow_mul_geometric_of_norm_lt_one 1 hnorm
  have hsgeom : Summable (fun j:ℕ => q^j) :=
    summable_geometric_of_lt_one hq0 hq1
  have hn : (1-q)≠0 := sub_ne_zero.mpr (ne_of_gt hq1)
  calc
   (∑' j:ℕ, ((j+K+1:ℕ):ℝ)*q^(j+K+1)) =
      q^(K+1) * (∑' j:ℕ, ((j:ℝ)*q^j + ((K+1:ℕ):ℝ)*q^j)) := by
        rw [← tsum_mul_left]
        apply tsum_congr
        intro j
        push_cast
        rw [pow_add]
        ring
   _ = q^(K+1)*((∑' j:ℕ, (j:ℝ)*q^j) +
                   ((K+1:ℕ):ℝ)*(∑' j:ℕ, q^j)) := by
        rw [hslinear.tsum_add (hsgeom.mul_left _),tsum_mul_left]
   _ = q^(K+1)*(((K+1:ℕ):ℝ)/(1-q)+q/(1-q)^2) := by
       rw [tsum_coe_mul_geometric_of_norm_lt_one hnorm,
           tsum_geometric_of_lt_one hq0 hq1]
       field_simp
       ring

#print axioms weighted_geometric_tail_exact
end GPT6Aux80755Pos
