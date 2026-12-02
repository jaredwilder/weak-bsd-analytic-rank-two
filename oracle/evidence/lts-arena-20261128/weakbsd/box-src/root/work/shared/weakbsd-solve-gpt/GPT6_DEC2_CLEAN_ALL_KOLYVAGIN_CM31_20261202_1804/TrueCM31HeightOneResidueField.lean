import TrueCM31ActualPrimePlace
import Mathlib
/-!
The genuine LOCAL residue field of the actual HeightOneSpectrum prime
in the number field K31. Goes beyond ring quotient: identifies the
localisation-at-prime residue field `Ideal.ResidueField (p)` with the
same finite quadratic F_(p²), using Mathlib's native local-ring API.
This is the actual p-adic-place residue field *before* completion,
not falsely claiming a completed field model equivalence.
-/
namespace GPT6CM31TrueMaximalOrderBridge
open IsDedekindDomain GPT6CM31AllInert GPT6GZKFullStrike
set_option maxHeartbeats 100000000
set_option maxRecDepth 20000
local instance : Fact (∀ r:ℚ,r^2 ≠ (-31:ℚ)+0*r) :=
  ⟨fun r h => by nlinarith [sq_nonneg r]⟩

noncomputable abbrev v31 (p:ℕ) (hp:p.Prime) (hm:p≡11[MOD372]) :
  IsDedekindDomain.HeightOneSpectrum OK :=
    true_E2605_Kolyvagin_height_one_prime p hp hm

/-- The actual prime above p is maximal, so its native local residue
field is the quotient of O_K by that ideal. NO completion assumption. -/
noncomputable def true_CM31_actual_local_prime_residueField_equiv (p:ℕ)
   (hp:p.Prime)(hm:p≡11[MOD372]) :
  ((v31 p hp hm).asIdeal).ResidueField ≃+* CM31modp p := by
  letI : ((v31 p hp hm).asIdeal).IsMaximal :=
    true_CM31_actual_inert_prime_ideal_maximal p hp hm
  let e : (OK ⧸ ((v31 p hp hm).asIdeal)) ≃+*
     ((v31 p hp hm).asIdeal).ResidueField :=
    RingEquiv.ofBijective
      (algebraMap (OK ⧸ ((v31 p hp hm).asIdeal))
        ((v31 p hp hm).asIdeal).ResidueField)
      ((v31 p hp hm).asIdeal).bijective_algebraMap_quotient_residueField
  exact e.symm.trans (true_CM31_actual_ringOfIntegers_modp_ring_equiv p)

/-- The true LOCAL residue field of the actual height-one prime in K31
has exact cardinal p² for every genuine p3 Kolyvagin prime. -/
theorem true_CM31_actual_local_prime_residueField_card (p:ℕ)
    (hp:p.Prime)(hm:p≡11[MOD372]) :
   Nat.card ((v31 p hp hm).asIdeal).ResidueField = p*p := by
  calc
   Nat.card ((v31 p hp hm).asIdeal).ResidueField=Nat.card (CM31modp p) :=
     Nat.card_congr (true_CM31_actual_local_prime_residueField_equiv p hp hm)
   _ = p*p := true_CM31_all_moduli_quadratic_algebra_card p

/-- The integral native E2605 elliptic curve over the actual local
residue field of O_K at p is the SAME equation over F_p² as previously
constructed and certified. -/
theorem true_E2605_native_LOCAL_residueField_model_agrees (p:ℕ)
    (hp:p.Prime)(hm:p≡11[MOD372]) :
  (GPT6CM31TrueF121.E2605Integral.map
     (Int.castRingHom ((v31 p hp hm).asIdeal).ResidueField)).map
      (true_CM31_actual_local_prime_residueField_equiv p hp hm).toRingHom =
  GPT6CM31TrueF121.E2605Integral.map (Int.castRingHom (CM31modp p)) := by
  rw [WeierstrassCurve.map_map]
  have he:
    (true_CM31_actual_local_prime_residueField_equiv p hp hm).toRingHom.comp
       (Int.castRingHom ((v31 p hp hm).asIdeal).ResidueField) =
    (Int.castRingHom (CM31modp p)) := by
      apply RingHom.ext_int
  rw [he]

/-- At every true Kolyvagin prime p, the original E2605 is ACTUALLY
smooth at the local prime residue field of O_K, not just its global
quotient, with native field point count p². -/
theorem true_E2605_actual_local_prime_residueField_smooth
    (p:ℕ)(hp:p.Prime)(hm:p≡11[MOD372]) :
  Nat.card ((v31 p hp hm).asIdeal).ResidueField=p*p ∧
  (GPT6CM31TrueF121.E2605Integral.map
     (Int.castRingHom ((v31 p hp hm).asIdeal).ResidueField)).Δ≠0 := by
  refine ⟨true_CM31_actual_local_prime_residueField_card p hp hm,?_⟩
  intro hzero
  have he := congrArg (true_CM31_actual_local_prime_residueField_equiv p hp hm).toRingHom hzero
  rw [←WeierstrassCurve.map_Δ,
      true_E2605_native_LOCAL_residueField_model_agrees p hp hm,
      map_zero] at he
  exact true_E2605_original_discriminant_nonzero_all_inert_fields p hp hm he

#print axioms true_CM31_actual_local_prime_residueField_card
#print axioms true_E2605_native_LOCAL_residueField_model_agrees
#print axioms true_E2605_actual_local_prime_residueField_smooth
end GPT6CM31TrueMaximalOrderBridge
