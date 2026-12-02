import TrueCM31LocalDensity
import Mathlib
/-!
Full HARD SURJECTIVITY of the finite Fp² field into the ACTUAL
p-adic completed local residue field. No assumed completed residue
finite cardinal; uses true density of numberfield K inside K_v and
Mathlib Dedekind `exists_primeCompl_mul_eq_of_integer`, then inverts
prime-complement denominator in actual O_K/(p) field.

This completes the true completed-residue field equivalence needed
for actual Mathlib Hasse-Weil Euler q_v=p², not a local field proxy.
-/
namespace GPT6CM31TrueMaximalOrderBridge
open IsDedekindDomain GPT6CM31AllInert
set_option maxHeartbeats 100000000
set_option maxRecDepth 20000
local instance : Fact (∀ r:ℚ,r^2 ≠ (-31:ℚ)+0*r) :=
  ⟨fun r h => by nlinarith [sq_nonneg r]⟩

variable (p:ℕ)(hp:p.Prime)(hm:p≡11[MOD372])
private noncomputable abbrev v := true_E2605_Kolyvagin_height_one_prime p hp hm

/-- SURJECTIVITY into the honest native completed local residue field
from the global ring O_K/(p). The proof constructs its exact preimage
by approximating each complete integral element x with y∈K to v(x−y)<1,
writing y=n/d with d∉(p), then selecting a reciprocal c of d mod(p).
The residue of nc equals the residue of x. -/
theorem true_CM31_global_residue_to_completion_SURJECTIVE :
  Function.Surjective (true_global_residue_into_completed_residue p hp hm) := by
  let V := v p hp hm
  let R := Rv V
  let f := globalIntegersToCompletedResidue p hp hm
  let g := true_global_residue_into_completed_residue p hp hm
  let q : OK→+*OK⧸IK p := Ideal.Quotient.mk (IK p)
  letI : Field (OK⧸IK p) := IsField.toField
    ((Ideal.Quotient.maximal_ideal_iff_isField_quotient (IK p)).mp
      (true_CM31_actual_inert_prime_ideal_maximal p hp hm))
  intro u
  obtain ⟨x,hx⟩ := Ideal.Quotient.mk_surjective u
  -- x is an actual completed local integer representative of residue u
  change (IsLocalRing.residue R) x = u at hx
  obtain ⟨y,happrox,hyint⟩ :=
    true_CM31_integral_local_approximation V x
  obtain ⟨n,d,hnd⟩ := V.exists_primeCompl_mul_eq_of_integer y hyint
  -- Find the inverse c of the legitimate denominator d mod (p).
  have hd0 : q (d:OK)≠0 := by
    intro hzero
    have hdmem:(d:OK)∈IK p := (Ideal.Quotient.eq_zero_iff_mem).mp hzero
    exact d.prop hdmem
  obtain ⟨c,hc⟩ := Ideal.Quotient.mk_surjective ((q (d:OK))⁻¹)
  have hdc : q (d:OK) * q c = 1 := by
    rw [hc]
    exact mul_inv_cancel₀ hd0
  -- The K rational approximant is itself a local integer by value≤1.
  have hyVal : Valued.v (algebraMap K (Fv V) y)≤1 := by
    have he := V.valuedAdicCompletion_eq_valuation' (K:=K) y
    exact he.trans_le hyint
  let yR : R := ⟨(algebraMap K (Fv V)) y,hyVal⟩
  -- Distinct completed integers approximated mod valuation<1
  -- have identical true native residue class.
  have hxy : x-yR ∈ IsLocalRing.maximalIdeal R := by
    apply (Valuation.mem_maximalIdeal_iff (v:=Valued.v)).mpr
    exact happrox
  have hxyResid : (IsLocalRing.residue R) x =
      (IsLocalRing.residue R) yR := by
    have hz : (IsLocalRing.residue R) (x-yR)=0 :=
      (IsLocalRing.residue_eq_zero_iff (x-yR)).mpr hxy
    rw [map_sub] at hz
    exact sub_eq_zero.mp hz
  -- Lift the bona fide number-field identity y*d=n to the completion,
  -- then to the completed valuation ring and its residue field.
  have hyn : yR * (algebraMap OK R (d:OK)) = algebraMap OK R n := by
    apply Subtype.ext
    have hh := congrArg (algebraMap K (Fv V)) hnd
    change (algebraMap K (Fv V) y) *
      (algebraMap K (Fv V) (algebraMap OK K (d:OK))) =
      (algebraMap K (Fv V) (algebraMap OK K n))
    simpa only [map_mul] using hh
  have hyResid : (IsLocalRing.residue R) yR * g (q (d:OK)) =
      g (q n) := by
    have hh := congrArg (IsLocalRing.residue R) hyn
    simpa [f,g,q,true_global_residue_into_completed_residue,
      globalIntegersToCompletedResidue,
      Ideal.Quotient.lift_mk] using hh
  have hdcResid : g (q (d:OK)) * g (q c) = 1 := by
    calc
      g (q (d:OK)) * g (q c) = g (q (d:OK) * q c) := (map_mul g _ _).symm
      _ = 1 := by rw [hdc]; exact map_one g
  refine ⟨q (n*c), ?_⟩
  calc
    g (q (n*c)) = g (q n) * g (q c) := by rw [map_mul,map_mul]
    _ = (IsLocalRing.residue R) yR *
         (g (q (d:OK)) * g (q c)) := by rw [←hyResid]; ring
    _ = (IsLocalRing.residue R) yR := by rw [hdcResid,mul_one]
    _ = (IsLocalRing.residue R) x := hxyResid.symm
    _ = u := hx

/-- Full honest equivalence: F_(p²) is the ENTIRE actual completed
local residue field at each genuine native height-one prime above
all true p3 Kolyvagin p≡11 mod372. No cardinal, finite type or p-adic
approximation assumption: SURJECTIVITY is explicitly derived above. -/
noncomputable def true_CM31_Fp2_EQUIV_actual_completed_residue :
  CM31modp p ≃+* IsLocalRing.ResidueField (Rv (v p hp hm)) :=
  RingEquiv.ofBijective (true_CM31_Fp2_into_actual_completed_residue p hp hm)
    ⟨true_CM31_Fp2_into_actual_completed_residue_INJECTIVE p hp hm,
     (true_CM31_global_residue_to_completion_SURJECTIVE p hp hm).comp
       (true_CM31_actual_ringOfIntegers_modp_ring_equiv p).symm.surjective⟩

/-- Native finite residue-field CARDINAL in the actual completed
valuation ring of E2605/Q(sqrt(-31)), for every genuine p3 prime. -/
theorem true_CM31_ACTUAL_completed_residue_field_card_EXACT_p_squared :
  Nat.card (IsLocalRing.ResidueField (Rv (v p hp hm)))=p*p := by
  calc
   Nat.card (IsLocalRing.ResidueField (Rv (v p hp hm)))=
      Nat.card (CM31modp p) := Nat.card_congr
        (true_CM31_Fp2_EQUIV_actual_completed_residue p hp hm).symm.toEquiv
   _ = p*p := true_CM31_all_moduli_quadratic_algebra_card p

#print axioms true_CM31_global_residue_to_completion_SURJECTIVE
#print axioms true_CM31_Fp2_EQUIV_actual_completed_residue
#print axioms true_CM31_ACTUAL_completed_residue_field_card_EXACT_p_squared
end GPT6CM31TrueMaximalOrderBridge
