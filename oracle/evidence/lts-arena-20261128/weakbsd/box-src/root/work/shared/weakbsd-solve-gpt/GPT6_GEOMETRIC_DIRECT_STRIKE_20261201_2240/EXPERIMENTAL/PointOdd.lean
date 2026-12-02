import ActualPointMap
import Mathlib
/-!
Direct geometric hard-wall strike.  Verify that the genuine analytic
complex-torus map into the actual congruent-number elliptic curve
intertwines z ↦ -z with elliptic negation, with no arbitrary
CM descent or fake modular-parametrization assumptions.
-/
namespace GPT6GeometricDirect
open FearlessGeometry WeierstrassCurve WeierstrassCurve.Affine
set_option maxHeartbeats 10000000

theorem X_neg (n : ℕ) (hn : 0 < n) (z : ℂ) :
  X n hn (-z) = X n hn z := by
  simp [X, PeriodPair.weierstrassP_neg]

theorem Y_neg (n : ℕ) (hn : 0 < n) (z : ℂ) :
  Y n hn (-z) = -Y n hn z := by
  simp [Y, PeriodPair.derivWeierstrassP_neg]

theorem point_neg (n : ℕ) (hn : 0 < n) (z : ℂ) :
  point n hn (-z) = -point n hn z := by
  by_cases hz : z ∈ square.lattice
  · have hneg : -z ∈ square.lattice := neg_mem hz
    simp [point, hz, hneg]
  · have hneg : -z ∉ square.lattice := by simpa using hz
    simp only [point, dif_neg hz, dif_neg hneg]
    rw [Point.neg_some]
    simp [X_neg, Y_neg, EC_eq, WeierstrassCurve.negY]

#print axioms X_neg
#print axioms Y_neg
#print axioms point_neg
end GPT6GeometricDirect
