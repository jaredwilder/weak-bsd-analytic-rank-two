import TrueCM31HeightOneResidueField
import Mathlib
/-!
Direct p-adic COMPLETION strike for the ORIGINAL E2605 discriminant.
The true number-field integer ring O_K=O_{Q(sqrt(-31))}, the genuine
unique inert prime v over p≡11[MOD372], its actual p-adic completion,
and its authentic normed absolute value are all used here, not a
finite-residue surrogate. Proves original integral model Δ has p-adic
NORM EXACTLY ONE in the completed field, showing a unit discriminant.
This is the essential arithmetic condition for good reduction of
an elliptic curve in the completed local field. Minimal-model
compatibility is still a separate theorem and not assumed.
-/
namespace GPT6CM31TrueMaximalOrderBridge
open IsDedekindDomain GPT6CM31AllInert
set_option maxHeartbeats 100000000
set_option maxRecDepth 20000
local instance : Fact (∀ r:ℚ,r^2 ≠ (-31:ℚ)+0*r) :=
  ⟨fun r h => by nlinarith [sq_nonneg r]⟩

abbrev E2605DeltaOK : OK :=
  (GPT6CM31TrueF121.E2605Integral.Δ:OK)

/-- The TRUE discriminant of original E2605 is not divisible by
this actual prime ideal of the maximal integer ring of K31. -/
theorem true_CM31_E2605_actual_global_discriminant_not_inert_prime
  (p:ℕ)(hp:p.Prime)(hm:p≡11[MOD372]) :
  E2605DeltaOK ∉ IK p := by
  intro hmem
  have hzero : (Ideal.Quotient.mk (IK p)) E2605DeltaOK=0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr hmem
  have hreduce:
     (E2605_native_numberfield_ideal_reduction p).Δ =
       (Ideal.Quotient.mk (IK p)) E2605DeltaOK := by
    change (GPT6CM31TrueF121.E2605Integral.map
      (Int.castRingHom (OK ⧸ IK p))).Δ = _
    rw [WeierstrassCurve.map_Δ]
    rfl
  exact true_E2605_native_numberfield_discriminant_nonzero_all_inert
    p hp hm (hreduce.trans hzero)

/-- In the actual completion K_v at the unique p3 Kolyvagin place,
the true E2605 integral discriminant has p-adic absolute norm 1.
This is ACTUAL completed-valuation geometry, not merely a formal
residue quotient or nonzero coefficient at a rational prime. -/
theorem true_CM31_E2605_original_delta_adic_norm_ONE
    (p:ℕ)(hp:p.Prime)(hm:p≡11[MOD372]) :
    let v := true_E2605_Kolyvagin_height_one_prime p hp hm
    ‖(NumberField.FinitePlace.embedding v)
       (algebraMap OK K E2605DeltaOK)‖ = 1 := by
  dsimp
  exact (NumberField.FinitePlace.norm_eq_one_iff_notMem K
    (true_E2605_Kolyvagin_height_one_prime p hp hm) E2605DeltaOK).mpr
    (true_CM31_E2605_actual_global_discriminant_not_inert_prime p hp hm)

/-- Package of legitimate completed-local-field norm and global
local prime geometry uniformly in all true Kolyvagin p3 primes. -/
theorem true_CM31_E2605_actual_Kolyvagin_place_COMPLETION_UNIT_DELTA
    (p:ℕ)(hp:p.Prime)(hm:p≡11[MOD372]) :
  let v := true_E2605_Kolyvagin_height_one_prime p hp hm
  Ideal.absNorm v.asIdeal = p*p ∧
  ‖(NumberField.FinitePlace.embedding v)
       (algebraMap OK K E2605DeltaOK)‖ = 1 := by
  dsimp
  exact ⟨true_E2605_Kolyvagin_height_one_ideal_absNorm p hp hm,
    true_CM31_E2605_original_delta_adic_norm_ONE p hp hm⟩

#print axioms true_CM31_E2605_actual_global_discriminant_not_inert_prime
#print axioms true_CM31_E2605_original_delta_adic_norm_ONE
#print axioms true_CM31_E2605_actual_Kolyvagin_place_COMPLETION_UNIT_DELTA
end GPT6CM31TrueMaximalOrderBridge
