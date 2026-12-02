import TrueCM31CompletionResidueInjection
import Mathlib
/-!
First original step toward actual COMPLETED residue field SURJECTIVITY.
Prove density of K31 within the real p-adic completion yields a
field element y approximating any local integer x to valuation <1;
and that the approximate y itself is integral at the actual number
field height-one prime, without assuming complete ring residue finite.
-/
namespace GPT6CM31TrueMaximalOrderBridge
open IsDedekindDomain
set_option maxHeartbeats 100000000
set_option maxRecDepth 20000
local instance : Fact (∀ r:ℚ,r^2 ≠ (-31:ℚ)+0*r) :=
  ⟨fun r h => by nlinarith [sq_nonneg r]⟩

variable (v:HeightOneSpectrum OK)

/-- True norm <1 in the actual K31 p-adic completion implies
Valued.v x<1 using exact norm_def and WithZeroMulInt.toNNReal map,
not informal appeal to ultrametric topology. -/
theorem true_CM31_completed_norm_lt_one_iff_valuation_lt_one
    (z:Fv v) : ‖z‖<1 ↔ Valued.v z<1 := by
  rw [NumberField.FinitePlace.norm_def v z]
  exact WithZeroMulInt.toNNReal_lt_one_iff
     (NumberField.HeightOneSpectrum.one_lt_absNorm_nnreal v)

/-- For EVERY native completed valuation ring element x, some
actual number-field element y approximates x with error valuation <1,
by proven denseness of the genuine fraction field K in F_v. -/
theorem true_CM31_numberfield_dense_integral_residue_approximation
    (x:Rv v) :
  ∃ y:K,
    Valued.v ((x:Fv v) - algebraMap K (Fv v) y)<1 := by
  obtain ⟨y,hy⟩ := (Metric.denseRange_iff.mp
    (v.denseRange_algebraMap K)) (x:Fv v) 1 (by norm_num)
  refine ⟨y,?_⟩
  apply (true_CM31_completed_norm_lt_one_iff_valuation_lt_one v _).mp
  simpa only [dist_eq_norm] using hy

/-- The approximation y stays INTEGRAL at the actual numberfield
height-one prime v because the ultrametric difference has
valuation <1 and x has valuation≤1. This is the exact arithmetic
premise for Mathlib's localization denominator theorem. -/
theorem true_CM31_integral_local_approximation
    (x:Rv v) :
  ∃ y:K,
    Valued.v ((x:Fv v) - algebraMap K (Fv v) y)<1 ∧
    (v.valuation K y)≤1 := by
  obtain ⟨y,hy⟩ := true_CM31_numberfield_dense_integral_residue_approximation v x
  refine ⟨y,hy,?_⟩
  have he : Valued.v (algebraMap K (Fv v) y) = v.valuation K y := by
    exact v.valuedAdicCompletion_eq_valuation' y
  rw [←he]
  have hx : Valued.v (x:Fv v)≤1 := x.property
  have hyneg : Valued.v (algebraMap K (Fv v) y - (x:Fv v))<1 := by
    have heq : (algebraMap K (Fv v)) y - (x:Fv v) =
        -((x:Fv v) - (algebraMap K (Fv v)) y) := by ring
    rw [heq,Valuation.map_neg]
    exact hy
  have hsum : (x:Fv v) + (algebraMap K (Fv v) y-(x:Fv v)) =
        algebraMap K (Fv v) y := by ring
  rw [←hsum]
  calc
   Valued.v ((x:Fv v) + (algebraMap K (Fv v) y-(x:Fv v))) ≤
     max (Valued.v (x:Fv v))
       (Valued.v (algebraMap K (Fv v) y-(x:Fv v))) := by
        exact Valuation.map_add_le_max' _ _ _
   _ ≤ 1 := max_le hx (le_of_lt hyneg)

#print axioms true_CM31_completed_norm_lt_one_iff_valuation_lt_one
#print axioms true_CM31_numberfield_dense_integral_residue_approximation
#print axioms true_CM31_integral_local_approximation
end GPT6CM31TrueMaximalOrderBridge
