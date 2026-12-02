import TrueCM31GlobalLFunctionNativeLocalFactor
import Mathlib
/-!
Direct genuine native-local-field residue injection: the explicit
finite quadratic field F_(p²) embeds as a field into the ACTUAL
p-adic completed integer valuation-ring residue field. This bridges
O_K/(p) and completed residues WITHOUT assuming surjectivity or that
the target is finite. We do NOT assert q_v=p² until surjectivity.
-/
namespace GPT6CM31TrueMaximalOrderBridge
open IsDedekindDomain GPT6CM31AllInert
set_option maxHeartbeats 100000000
set_option maxRecDepth 20000
local instance : Fact (∀ r:ℚ,r^2 ≠ (-31:ℚ)+0*r) :=
  ⟨fun r h => by nlinarith [sq_nonneg r]⟩

variable (p:ℕ)(hp:p.Prime)(hm:p≡11[MOD372])

private noncomputable abbrev v := true_E2605_Kolyvagin_height_one_prime p hp hm

/-- Actual ring-of-integers → local-completion residue, along the
true global embedding OK→Rv and true local residue map. -/
noncomputable def globalIntegersToCompletedResidue :
  OK →+* IsLocalRing.ResidueField (Rv (v p hp hm)) :=
  (IsLocalRing.residue (Rv (v p hp hm))).comp (algebraMap OK (Rv (v p hp hm)))

/-- The kernel includes the honest principal inert global prime ideal
(p), via actual AdicValuation.valuedAdicCompletion_eq_valuation
and the exact local-completion valuation-subring maximal ideal. -/
theorem globalIntegersToCompletedResidue_kernel_contains_p :
  ∀ a∈IK p, globalIntegersToCompletedResidue p hp hm a=0 := by
  intro a ha
  have hh : (algebraMap OK (Rv (v p hp hm))) a ∈
      IsLocalRing.maximalIdeal (Rv (v p hp hm)) := by
    apply (Valuation.mem_maximalIdeal_iff (v:=Valued.v)).mpr
    change Valued.v
      ((algebraMap OK (Rv (v p hp hm)) a) : Fv (v p hp hm))<1
    change Valued.v ((algebraMap OK (Fv (v p hp hm))) a)<1
    exact ((v p hp hm).valuedAdicCompletion_eq_valuation (K:=K) a).trans_lt
      (((v p hp hm).valuation_lt_one_iff_mem (K:=K) a).mpr ha)
  exact (IsLocalRing.residue_eq_zero_iff
     ((algebraMap OK (Rv (v p hp hm))) a)).mpr hh

/-- The true global finite Fp² field canonically maps into the native
residue field of the completed LOCAL DVR. No arbitrary field model. -/
noncomputable def true_global_residue_into_completed_residue :
 (OK ⧸ IK p) →+* IsLocalRing.ResidueField (Rv (v p hp hm)) :=
  Ideal.Quotient.lift (IK p) (globalIntegersToCompletedResidue p hp hm)
    (globalIntegersToCompletedResidue_kernel_contains_p p hp hm)

/-- The field mapping is injective: a real field cannot map
non-injectively into another field via a unital ring homomorphism. -/
theorem true_global_residue_into_completed_residue_INJECTIVE :
  Function.Injective (true_global_residue_into_completed_residue p hp hm) := by
  letI : Field (OK ⧸ IK p) := IsField.toField
    ((Ideal.Quotient.maximal_ideal_iff_isField_quotient (IK p)).mp
      (true_CM31_actual_inert_prime_ideal_maximal p hp hm))
  exact RingHom.injective _

/-- Genuine finite quadratic Fp² is INJECTED into the actual
completed local residue field. The harder surjectivity is not asserted
without a dense approximation argument. -/
noncomputable def true_CM31_Fp2_into_actual_completed_residue :
 CM31modp p →+* IsLocalRing.ResidueField (Rv (v p hp hm)) :=
  (true_global_residue_into_completed_residue p hp hm).comp
    (true_CM31_actual_ringOfIntegers_modp_ring_equiv p).symm.toRingHom

theorem true_CM31_Fp2_into_actual_completed_residue_INJECTIVE :
  Function.Injective (true_CM31_Fp2_into_actual_completed_residue p hp hm) :=
  (true_global_residue_into_completed_residue_INJECTIVE p hp hm).comp
    (true_CM31_actual_ringOfIntegers_modp_ring_equiv p).symm.injective

#print axioms globalIntegersToCompletedResidue_kernel_contains_p
#print axioms true_global_residue_into_completed_residue_INJECTIVE
#print axioms true_CM31_Fp2_into_actual_completed_residue_INJECTIVE
end GPT6CM31TrueMaximalOrderBridge
