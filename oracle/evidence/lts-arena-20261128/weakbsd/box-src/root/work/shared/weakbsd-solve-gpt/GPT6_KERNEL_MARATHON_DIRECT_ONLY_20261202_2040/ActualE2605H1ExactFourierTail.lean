import H1TrueOneTermTailBound
import FearlessExplicit2605
import Mathlib
/-! ON THE ORIGINAL E2605 CENTRAL DERIVATIVE, not an arbitrary
surrogate: a rigorous bound on the ENTIRE infinite tail of the genuine
n-th Fourier coefficient's integrated logarithmic heat moment.
This closes the analytic infinite-tail part of a prospective finite
exact interval certificate. NOT the H1=0 theorem itself. -/
namespace ExactE2605H1Tail
open Real Set MeasureTheory FearlessSquarefreeAnalytic
set_option maxHeartbeats 15000000
set_option maxRecDepth 20000
noncomputable def coefficientIntegral (k:ℕ):ℝ :=
    ∫ t in Ioi (1:ℝ), Real.log t * Real.exp (-(FearlessExplicit2605.C*((k+1:ℕ):ℝ)*t))

theorem coefficientIntegral_nonneg (k:ℕ):0≤coefficientIntegral k := by
  unfold coefficientIntegral
  apply setIntegral_nonneg measurableSet_Ioi
  intro t ht
  exact mul_nonneg (Real.log_nonneg ht.le) (Real.exp_pos _).le

theorem coefficientIntegral_bound (k:ℕ):
  coefficientIntegral k ≤
    100 * Real.exp (-(9*FearlessExplicit2605.C/10))^(k+1)/
      (FearlessExplicit2605.C*((k+1:ℕ):ℝ))^2 := by
  unfold coefficientIntegral
  have hC:=FearlessExplicit2605.Cpos
  have hcn : 0 < FearlessExplicit2605.C*((k+1:ℕ):ℝ) :=
      mul_pos hC (by positivity)
  have h := true_log_weighted_exp_single_term_upper hcn
  convert h using 1
  rw [←Real.exp_nat_mul]
  congr 1
  push_cast
  ring

noncomputable def geometricRatio:ℝ := Real.exp (-(9*FearlessExplicit2605.C/10))

theorem geometricRatio_nonneg:0≤geometricRatio := by unfold geometricRatio; positivity
theorem geometricRatio_lt_one:geometricRatio<1 := by
  unfold geometricRatio
  rw [Real.exp_lt_one_iff]
  have hC:=FearlessExplicit2605.Cpos
  linarith

/-- True untruncated infinite tail of the original E2605 H1 Fourier
term integrals with all coefficients from the native Hasse-Weil Lseries. -/
theorem true_E2605_untruncated_first_moment_integrated_tail_bound (K:ℕ):
  |∑' j:ℕ, ((FearlessSquarefreeAnalytic.W 2605).LFunction (j+K+1):ℝ) *
     coefficientIntegral (j+K)| ≤
     100 * geometricRatio^(K+1)/
       (FearlessExplicit2605.C^2*(1-geometricRatio)) := by
  let C := FearlessExplicit2605.C
  let q := geometricRatio
  have hC:0<C:=FearlessExplicit2605.Cpos
  have hq0:0≤q:=geometricRatio_nonneg
  have hq1:q<1:=geometricRatio_lt_one
  let f:ℕ→ℝ := fun j =>
    ((FearlessSquarefreeAnalytic.W 2605).LFunction (j+K+1):ℝ)*coefficientIntegral (j+K)
  let g:ℕ→ℝ := fun j => (100/C^2)*q^(j+K+1)
  have hsq:Summable (fun j:ℕ => q^j):=summable_geometric_of_lt_one hq0 hq1
  have hsg:Summable g := by
    have hs := hsq.mul_left ((100/C^2)*q^(K+1))
    apply hs.congr
    intro j
    dsimp [g]
    rw [show j+K+1=K+1+j by omega, pow_add]
    ring
  have hfg (j:ℕ):‖f j‖≤g j := by
    let n:ℕ:=j+K+1
    have hn0:(0:ℝ)<(n:ℝ):=by positivity
    have hb := FearlessExplicit2605.coefficient_bound (j+K)
    have heq : (((j+K+1:ℕ):ℝ))=(((j+K:ℕ):ℝ)+1) := by push_cast; ring
    have ha: |((FearlessSquarefreeAnalytic.W 2605).LFunction (j+K+1):ℝ)| ≤ (n:ℝ)^2 := by
      change |((FearlessSquarefreeAnalytic.W 2605).LFunction (j+K+1):ℝ)| ≤ (((j+K+1:ℕ):ℝ))^2
      rw [heq]
      exact hb
    have hpi := coefficientIntegral_nonneg (j+K)
    have hpb := coefficientIntegral_bound (j+K)
    have hcne:C≠0:=ne_of_gt hC
    have hnne:(n:ℝ)≠0:=ne_of_gt hn0
    dsimp [f,g]
    rw [abs_mul,abs_of_nonneg hpi]
    calc
      |((FearlessSquarefreeAnalytic.W 2605).LFunction (j+K+1):ℝ)| * coefficientIntegral (j+K) ≤
         (n:ℝ)^2 * (100 * q^n/(C*(n:ℝ))^2) := by
           apply mul_le_mul ha
           · simpa only [q,C,n,geometricRatio] using hpb
           · exact hpi
           · positivity
      _ = (100/C^2)*q^(j+K+1) := by
         dsimp [n]
         field_simp
  have hsf:Summable f:=hsg.of_norm_bounded hfg
  calc
   |∑' j:ℕ, ((FearlessSquarefreeAnalytic.W 2605).LFunction (j+K+1):ℝ) *
     coefficientIntegral (j+K)| = ‖∑' j:ℕ,f j‖ := by rfl
   _ ≤ ∑'j:ℕ, ‖f j‖ := norm_tsum_le_tsum_norm hsf.norm
   _ ≤ ∑'j:ℕ,g j := hsf.norm.tsum_le_tsum hfg hsg
   _ = 100*q^(K+1)/(C^2*(1-q)) := by
       change (∑'j:ℕ,(100/C^2)*q^(j+K+1))=_
       have he (j:ℕ):(100/C^2)*q^(j+K+1)=((100/C^2)*q^(K+1))*q^j := by
         rw [show j+K+1=K+1+j by omega,pow_add]
         ring
       simp_rw [he]
       rw [tsum_mul_left,tsum_geometric_of_lt_one hq0 hq1]
       have hcne:C≠0:=ne_of_gt hC
       have hqne:1-q≠0:=sub_ne_zero.mpr (ne_of_gt hq1)
       field_simp [hcne,hqne]
   _ = _ := rfl

#print axioms true_E2605_untruncated_first_moment_integrated_tail_bound
end ExactE2605H1Tail
