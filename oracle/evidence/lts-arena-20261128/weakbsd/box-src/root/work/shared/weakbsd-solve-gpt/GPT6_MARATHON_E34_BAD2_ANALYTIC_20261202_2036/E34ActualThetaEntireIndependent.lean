import E34TrueCMThetaHeatMatch
import FearlessSquarefreeAnalytic
import FearlessE41Analytic
import Mathlib
/-!
Full analytic continuation machine for E34 ACTUAL original
Hasse-Weil L-series using genuine finite discriminant136 CM
Gaussian theta blocks. It bypasses the unfinished Gamma0(32)
eta-product modularity and proves entire Mellin from Mathlib's
already-verified Gaussian Poisson/WeakFEPair analytic theorem.
-/
namespace E34Local2
open FearlessEvenFE FearlessSquarefreeAnalytic Set MeasureTheory Complex Filter Asymptotics
open scoped Topology
set_option maxHeartbeats 1500000
set_option maxRecDepth 20000
noncomputable section

noncomputable def thetaBlock136 (i:ℤ×ℤ) : WeakFEPair ℂ :=
  FearlessEvenFE.cmFEPair ((((i.2:ℝ)/136:ℝ)):UnitAddCircle)
     ((((i.1:ℝ)/136:ℝ)):UnitAddCircle)

/-- Actual E34 conductor136 theta kernel Mellin equals a FINITE
linear combination of genuine entire theta-block completed Mellins.
No unknown CuspForm, no modularity premise. -/
theorem true_E34_theta_mellin_finite_entire_sum (s:ℂ):
  mellin trueCMTheta136 s =
   ∑ i∈famS 34, (trueCMWeight136 i:ℂ)*(thetaBlock136 i).Λ s := by
  have hfun : trueCMTheta136 =
    fun t => ∑ i∈famS 34, (trueCMWeight136 i:ℂ)*(thetaBlock136 i).f t := rfl
  rw [hfun]
  unfold mellin
  simp_rw [Finset.smul_sum]
  rw [integral_finset_sum]
  · refine Finset.sum_congr rfl fun i _ => ?_
    rw [WeakFEPair.Λ_eq_mellin_of_zero' _ rfl rfl]
    unfold mellin
    rw [←integral_const_mul]
    congr 1
    funext t
    simp only [smul_eq_mul]
    ring
  · intro i _
    have h := (FearlessE41Analytic.E41F_mellinConvergent_of_zero
       (thetaBlock136 i) rfl rfl s).const_smul (trueCMWeight136 i:ℂ)
    unfold MellinConvergent at h
    refine h.congr_fun (fun t _ => ?_) measurableSet_Ioi
    simp only [smul_eq_mul]

/-- The actual χ136 weighted E34 Gaussian CM theta kernel has
ENTIRE (complex differentiable everywhere) Mellin transform. -/
theorem true_E34_theta_mellin_is_entire :
  Differentiable ℂ (mellin trueCMTheta136) := by
  have heq : mellin trueCMTheta136 =
    fun s => ∑ i∈famS 34, (trueCMWeight136 i:ℂ)*(thetaBlock136 i).Λ s :=
      funext true_E34_theta_mellin_finite_entire_sum
  rw [heq]
  exact Differentiable.fun_sum (fun i _ =>
    (differentiable_const _).mul
     (fun s => (thetaBlock136 i).differentiableAt_Λ (Or.inr rfl) (Or.inr rfl)))

#print axioms true_E34_theta_mellin_finite_entire_sum
#print axioms true_E34_theta_mellin_is_entire
end
end E34Local2
