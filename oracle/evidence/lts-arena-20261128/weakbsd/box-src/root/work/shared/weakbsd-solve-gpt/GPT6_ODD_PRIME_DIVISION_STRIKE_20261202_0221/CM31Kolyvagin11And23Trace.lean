import KolyvaginPoint11And23
import HeegnerPointTrace
import Mathlib
/-!
This combines the ACTUAL 3 conductor-N level E2605 Heegner CM
quadratic forms discriminant -31 (not a synthetic class orbit) with
the genuine ℓ=11 and ℓ=23 Kolyvagin-prime point-group Hecke norm.

The result is a certified 3x11/3x23 elliptic-point Euler trace relation.
It is NOT a global ring-class-field norm relation: Galois reciprocity,
normalization to a modular parametrization (m), and derived Euler classes
are still open and explicitly not claimed here.
-/
namespace GPT6OddPrimeDivision
open Complex GPT6HardGZK GPT6HardTrace
open WeierstrassCurve FearlessGeometry FearlessSquarefreeAnalytic
open scoped BigOperators
set_option maxHeartbeats 100000000
set_option maxRecDepth 20000

noncomputable def actual_CM31_heegner_11_vertical_point_trace (m:ℂ) :
  (EC 2605).toAffine.Point :=
    ∑ i:Fin 3, phi 2605 (by decide) m (11*GPT6HardTrace.tau i)

noncomputable def actual_CM31_heegner_23_vertical_point_trace (m:ℂ) :
  (EC 2605).toAffine.Point :=
    ∑ i:Fin 3, phi 2605 (by decide) m (23*GPT6HardTrace.tau i)

/-- The actual THREE discriminant -31 conductor-N CM classes obey
the complete Hecke11 norm in the genuine elliptic POINT GROUP. -/
theorem actual_CM31_three_Heegner_Kolyvagin11_point_trace (m:ℂ) :
  (∑ i:Fin 3, ∑ b:ZMod 11,
      phi 2605 (by decide) m
        ((GPT6HardTrace.tau i+((b.val:ℝ):ℂ))/11))+
      actual_CM31_heegner_11_vertical_point_trace m=0 := by
  unfold actual_CM31_heegner_11_vertical_point_trace
  rw [←Finset.sum_add_distrib]
  apply Finset.sum_eq_zero
  intro i hi
  exact actual_E2605_Kolyvagin11_point_group m (GPT6HardTrace.tau i)
     (GPT6HardTrace.true_CM31_tau_in_upper_half_plane i)

/-- The actual THREE discriminant -31 conductor-N CM classes obey
the complete Hecke23 norm in the genuine elliptic POINT GROUP. -/
theorem actual_CM31_three_Heegner_Kolyvagin23_point_trace (m:ℂ) :
  (∑ i:Fin 3, ∑ b:ZMod 23,
      phi 2605 (by decide) m
        ((GPT6HardTrace.tau i+((b.val:ℝ):ℂ))/23))+
      actual_CM31_heegner_23_vertical_point_trace m=0 := by
  unfold actual_CM31_heegner_23_vertical_point_trace
  rw [←Finset.sum_add_distrib]
  apply Finset.sum_eq_zero
  intro i hi
  exact actual_E2605_Kolyvagin23_point_group m (GPT6HardTrace.tau i)
     (GPT6HardTrace.true_CM31_tau_in_upper_half_plane i)

/-- The 3-class Galois-orbit analog of 11/23 Hecke eigenvalue-zero
identities; algebraically exact but NOT by itself the ring class field
Euler-system trace or any rational-point/torsion statement. -/
theorem actual_CM31_two_Kolyvagin_group_norms_equal (m:ℂ) :
  (∑ i:Fin 3, ∑ b:ZMod 11,
      phi 2605 (by decide) m
        ((GPT6HardTrace.tau i+((b.val:ℝ):ℂ))/11))+
      actual_CM31_heegner_11_vertical_point_trace m =
  (∑ i:Fin 3, ∑ b:ZMod 23,
      phi 2605 (by decide) m
        ((GPT6HardTrace.tau i+((b.val:ℝ):ℂ))/23))+
      actual_CM31_heegner_23_vertical_point_trace m := by
  rw [actual_CM31_three_Heegner_Kolyvagin11_point_trace,
      actual_CM31_three_Heegner_Kolyvagin23_point_trace]

#print axioms actual_CM31_three_Heegner_Kolyvagin11_point_trace
#print axioms actual_CM31_three_Heegner_Kolyvagin23_point_trace
#print axioms actual_CM31_two_Kolyvagin_group_norms_equal
end GPT6OddPrimeDivision
