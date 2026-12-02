import GoodReductionUnitCriterion
import Mathlib
/-!
Direct FULL native p-adic local HasGoodReduction proof for actual
E2605 at every inert p≡11[MOD372] in K=Q(sqrt(-31)).
The genuine completed field F_v and its actual discrete valuation
ring R_v, not just quotient residue models, are used.
-/
namespace GPT6CM31TrueMaximalOrderBridge
open IsDedekindDomain GPT6CM31AllInert
set_option maxHeartbeats 100000000
set_option maxRecDepth 20000
local instance : Fact (∀ r:ℚ,r^2 ≠ (-31:ℚ)+0*r) :=
  ⟨fun r h => by nlinarith [sq_nonneg r]⟩

variable (v:HeightOneSpectrum OK)

abbrev Fv := v.adicCompletion K
noncomputable abbrev Rv := v.adicCompletionIntegers K

/-- Genuine integral model for actual E2605 over completed DVR R_v. -/
noncomputable def E2605_complete_model : WeierstrassCurve (Fv v) :=
  GPT6CM31TrueF121.E2605Integral.map (Int.castRingHom (Fv v))

noncomputable instance actual_E2605_complete_model_is_integral :
  WeierstrassCurve.IsIntegral (Rv v) (E2605_complete_model v) := by
  refine ⟨⟨GPT6CM31TrueF121.E2605Integral.map
      (Int.castRingHom (Rv v)),?_⟩⟩
  unfold E2605_complete_model
  rw [WeierstrassCurve.baseChange,WeierstrassCurve.map_map]
  have he :
    (algebraMap (Rv v) (Fv v)).comp (Int.castRingHom (Rv v)) =
    Int.castRingHom (Fv v) := by
    apply RingHom.ext_int
  rw [he]

/-- Unconditional local DVR abstract bridge: the v-adic field
valuation group value1 implies the actual maximal-ideal valuation
used by Mathlib minimal Weierstrass models also equals1. -/
theorem true_CM31_completed_dvr_valuation_eq_one_of_valued_one
    (x:Fv v) (hx:Valued.v x=1) (r:Rv v)
    (hr:(r:Fv v)=x) :
  ((IsDiscreteValuationRing.maximalIdeal (Rv v)).valuation (Fv v)) x=1 := by
  rw [←hr]
  apply (HeightOneSpectrum.valuation_eq_one_iff_notMem
    (K:=Fv v) (IsDiscreteValuationRing.maximalIdeal (Rv v))).mpr
  intro hmem
  have hbad : Valued.v (r:Fv v)<1 := by
    have hMax : r∈IsLocalRing.maximalIdeal (Rv v) := hmem
    exact (Valuation.mem_maximalIdeal_iff (v:=Valued.v)).mp hMax
  rw [←hr] at hx
  rw [hx] at hbad
  exact (lt_irrefl _) hbad

/-- Original curve discriminant in the ACTUAL p-adic completion is
exactly the field embedding of the integer discriminant. -/
theorem true_CM31_completed_original_delta_eq_embedded (p:ℕ)
    (hp:p.Prime)(hm:p≡11[MOD372]) :
  let v := true_E2605_Kolyvagin_height_one_prime p hp hm
  (E2605_complete_model v).Δ =
    (NumberField.FinitePlace.embedding v)
       (algebraMap OK K E2605DeltaOK) := by
  dsimp [E2605_complete_model]
  rw [WeierstrassCurve.map_Δ]
  simp [E2605DeltaOK]

/-- At every good p3 Kolyvagin prime, the discriminant of original
E2605 has valuation exactly one in the true completed DVR sense. -/
theorem true_CM31_E2605_completed_valuation_of_delta_one
   (p:ℕ)(hp:p.Prime)(hm:p≡11[MOD372]) :
  let v := true_E2605_Kolyvagin_height_one_prime p hp hm
  ((IsDiscreteValuationRing.maximalIdeal (Rv v)).valuation (Fv v))
    (E2605_complete_model v).Δ=1 := by
  dsimp
  let v := true_E2605_Kolyvagin_height_one_prime p hp hm
  have hval := true_CM31_E2605_delta_TRUE_COMPLETED_VALUATION_ONE p hp hm
  have hdelta := true_CM31_completed_original_delta_eq_embedded p hp hm
  let x : Fv v := (E2605_complete_model v).Δ
  let r : Rv v := (GPT6CM31TrueF121.E2605Integral.Δ:Rv v)
  have hr : (r:Fv v)=x := by
    dsimp [r,x,E2605_complete_model]
    rw [WeierstrassCurve.map_Δ]
    rfl
  have hx : Valued.v x=1 := by
    dsimp [x,v] at *
    rw [hdelta]
    exact hval
  exact true_CM31_completed_dvr_valuation_eq_one_of_valued_one v x hx r hr

/-- THE REQUIRED NATIVE HAS-GOOD-REDUCTION CLASS USED BY ACTUAL
WEIERSTRASS LOCAL POLYNOMIAL for all true p3 primes over K31.
This includes minimality, not just unit discriminant or smoothness. -/
theorem true_CM31_E2605_ACTUAL_COMPLETED_HAS_GOOD_REDUCTION
  (p:ℕ)(hp:p.Prime)(hm:p≡11[MOD372]) :
  let v := true_E2605_Kolyvagin_height_one_prime p hp hm
  WeierstrassCurve.HasGoodReduction (Rv v) (E2605_complete_model v) := by
  dsimp
  let v := true_E2605_Kolyvagin_height_one_prime p hp hm
  have hv := true_CM31_E2605_completed_valuation_of_delta_one p hp hm
  letI : WeierstrassCurve.IsIntegral (Rv v) (E2605_complete_model v) :=
    actual_E2605_complete_model_is_integral v
  exact true_integral_model_unit_discriminant_HAS_GOOD_REDUCTION
    (E2605_complete_model v) hv

#print axioms true_CM31_completed_dvr_valuation_eq_one_of_valued_one
#print axioms true_CM31_completed_original_delta_eq_embedded
#print axioms true_CM31_E2605_completed_valuation_of_delta_one
#print axioms true_CM31_E2605_ACTUAL_COMPLETED_HAS_GOOD_REDUCTION
end GPT6CM31TrueMaximalOrderBridge
