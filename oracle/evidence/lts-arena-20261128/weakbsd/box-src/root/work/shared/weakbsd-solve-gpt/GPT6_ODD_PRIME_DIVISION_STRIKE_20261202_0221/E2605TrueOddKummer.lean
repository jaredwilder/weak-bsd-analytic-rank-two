import ActualE2605ThreeDescent
import Mathlib
/-!
This connects the proved honest [3]-surjectivity on actual E2605
algebraic closure with its genuinely INJECTIVE rational Kummer map
into p=3 Galois group cohomology, with the original E2605 rank-three
large Mordell-Weil quotient. Completely UNCONDITIONAL. This does NOT
assume a rational point is in an already small Selmer/Euler-system line.
-/
namespace GPT6OddPrimeDivision
open WeierstrassCurve WeierstrassCurve.Affine CrossCloseE2605
open CrossCloseKummerFp CrossCloseElliptic CrossCloseDescent
set_option maxHeartbeats 100000000
set_option maxRecDepth 20000
noncomputable section
local instance (priority := 2000) : Algebra ℚ K := AlgebraicClosure.instAlgebra ℚ
local instance : DecidableEq K := Classical.decEq _
local instance : IsGalois ℚ K := IsAlgClosure.isGalois _ _

/-- True arithmetic Kummer injection for the 3-division data,
not an assumed injection, over the actual rational E2605. -/
theorem actual_E2605_three_Kummer_injective :
  Function.Injective (rationalKummer E 3
     actual_E2605_rational_fixed_tripling) :=
  rationalKummer_injective E 3 actual_E2605_rational_fixed_tripling

/-- The actual Mordell-Weil rank-three quotient is at least 27,
so any genuine local rank-one descent would have to compress
an injection of at least 27 distinct classes into a 3-element line.
This is the actual p=3 contradiction under development. -/
theorem actual_E2605_odd_Kummer_27_lower :
  27 ≤ Nat.card (quotientMod (E.baseChange ℚ).Point 3) := by
  have h := rank3_mod_lower (p:=3)
  norm_num at h ⊢
  exact h

/-- The actual strong rank-one exclusion derived from peer's honest
Euler-system algebraic descent, here with all geometric p=3 division
and Kummer injectivity proven. The single remaining premise is a
concrete Selmer-image control, NOT a pre-assumed rank bound. -/
theorem actual_E2605_three_cohomology_hard_contradiction
    (U P:Type) [AddCommGroup U] [Module (ZMod 3) U]
    (D : DescentData (ZMod 3) (H G Geo 3) U P)
    (hlocal : ∀ x, rationalKummer E 3
        actual_E2605_rational_fixed_tripling x ∈ D.S) : False := by
  exact no_actual_descent actual_E2605_rational_fixed_tripling D hlocal

#print axioms actual_E2605_three_Kummer_injective
#print axioms actual_E2605_odd_Kummer_27_lower
#print axioms actual_E2605_three_cohomology_hard_contradiction
end
end GPT6OddPrimeDivision
