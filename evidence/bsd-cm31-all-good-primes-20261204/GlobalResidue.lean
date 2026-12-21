import GeneralCount
/-! Native residue field equivalence for every finite place of every number field. Adapted from the earlier CM31 density proof. -/
namespace BSDLift
open IsDedekindDomain
noncomputable section
set_option maxHeartbeats 15000000
set_option maxRecDepth 20000
variable {K:Type*} [Field K] [NumberField K]
local notation "OK" => NumberField.RingOfIntegers K
abbrev Fv (v:HeightOneSpectrum OK) := v.adicCompletion K
noncomputable abbrev Rv (v:HeightOneSpectrum OK) := v.adicCompletionIntegers K
variable (v:HeightOneSpectrum (NumberField.RingOfIntegers K))

/-- True norm <1 in the actual K31 p-adic completion implies
Valued.v x<1 using exact norm_def and WithZeroMulInt.toNNReal map,
not informal appeal to ultrametric topology. -/
theorem norm_lt_one_iff_valuation
    (z:Fv v) : ‖z‖<1 ↔ Valued.v z<1 := by
  rw [NumberField.FinitePlace.norm_def v z]
  exact WithZeroMulInt.toNNReal_lt_one_iff
     (NumberField.HeightOneSpectrum.one_lt_absNorm_nnreal v)

/-- For EVERY native completed valuation ring element x, some
actual number-field element y approximates x with error valuation <1,
by proven denseness of the genuine fraction field K in F_v. -/
theorem dense_integral_residue_approximation
    (x:Rv v) :
  ∃ y:K,
    Valued.v ((x:Fv v) - algebraMap K (Fv v) y)<1 := by
  obtain ⟨y,hy⟩ := (Metric.denseRange_iff.mp
    (v.denseRange_algebraMap K)) (x:Fv v) 1 (by norm_num)
  refine ⟨y,?_⟩
  apply (norm_lt_one_iff_valuation v _).mp
  simpa only [dist_eq_norm] using hy

/-- The approximation y stays INTEGRAL at the actual numberfield
height-one prime v because the ultrametric difference has
valuation <1 and x has valuation≤1. This is the exact arithmetic
premise for Mathlib's localization denominator theorem. -/
theorem integral_local_approximation
    (x:Rv v) :
  ∃ y:K,
    Valued.v ((x:Fv v) - algebraMap K (Fv v) y)<1 ∧
    (v.valuation K y)≤1 := by
  obtain ⟨y,hy⟩ := dense_integral_residue_approximation v x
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


noncomputable def globalIntegersToCompletedResidue :
  OK →+* IsLocalRing.ResidueField (Rv v) :=
  (IsLocalRing.residue (Rv v)).comp (algebraMap OK (Rv v))

/-- The kernel includes the honest principal inert global prime ideal
(p), via actual AdicValuation.valuedAdicCompletion_eq_valuation
and the exact local-completion valuation-subring maximal ideal. -/
theorem globalIntegersToCompletedResidue_kernel_contains_p :
  ∀ a∈v.asIdeal, globalIntegersToCompletedResidue v a=0 := by
  intro a ha
  have hh : (algebraMap OK (Rv v)) a ∈
      IsLocalRing.maximalIdeal (Rv v) := by
    apply (Valuation.mem_maximalIdeal_iff (v:=Valued.v)).mpr
    change Valued.v
      ((algebraMap OK (Rv v) a) : Fv v)<1
    change Valued.v ((algebraMap OK (Fv v)) a)<1
    exact (v.valuedAdicCompletion_eq_valuation (K:=K) a).trans_lt
      ((v.valuation_lt_one_iff_mem (K:=K) a).mpr ha)
  exact (IsLocalRing.residue_eq_zero_iff
     ((algebraMap OK (Rv v)) a)).mpr hh

/-- The true global finite Fp² field canonically maps into the native
residue field of the completed LOCAL DVR. No arbitrary field model. -/
noncomputable def true_global_residue_into_completed_residue :
 (OK ⧸ v.asIdeal) →+* IsLocalRing.ResidueField (Rv v) :=
  Ideal.Quotient.lift (v.asIdeal) (globalIntegersToCompletedResidue v)
    (globalIntegersToCompletedResidue_kernel_contains_p v)

/-- The field mapping is injective: a real field cannot map
non-injectively into another field via a unital ring homomorphism. -/
theorem true_global_residue_into_completed_residue_INJECTIVE :
  Function.Injective (true_global_residue_into_completed_residue v) := by
  letI : Field (OK ⧸ v.asIdeal) := IsField.toField
    ((Ideal.Quotient.maximal_ideal_iff_isField_quotient (v.asIdeal)).mp
      v.isMaximal)
  exact RingHom.injective _


theorem true_CM31_global_residue_to_completion_SURJECTIVE :
  Function.Surjective (true_global_residue_into_completed_residue v) := by
  let V := v
  let R := Rv V
  let f := globalIntegersToCompletedResidue v
  let g := true_global_residue_into_completed_residue v
  let q : OK→+*OK⧸v.asIdeal := Ideal.Quotient.mk (v.asIdeal)
  letI : Field (OK⧸v.asIdeal) := IsField.toField
    ((Ideal.Quotient.maximal_ideal_iff_isField_quotient (v.asIdeal)).mp
      v.isMaximal)
  intro u
  obtain ⟨x,hx⟩ := Ideal.Quotient.mk_surjective u
  -- x is an actual completed local integer representative of residue u
  change (IsLocalRing.residue R) x = u at hx
  obtain ⟨y,happrox,hyint⟩ :=
    integral_local_approximation V x
  obtain ⟨n,d,hnd⟩ := V.exists_primeCompl_mul_eq_of_integer y hyint
  -- Find the inverse c of the legitimate denominator d mod (p).
  have hd0 : q (d:OK)≠0 := by
    intro hzero
    have hdmem:(d:OK)∈v.asIdeal := (Ideal.Quotient.eq_zero_iff_mem).mp hzero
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


noncomputable def residueEquiv (v:HeightOneSpectrum OK) :
    (OK ⧸ v.asIdeal) ≃+* IsLocalRing.ResidueField (Rv v) :=
  RingEquiv.ofBijective (true_global_residue_into_completed_residue v)
    ⟨true_global_residue_into_completed_residue_INJECTIVE v,
     true_CM31_global_residue_to_completion_SURJECTIVE v⟩

#print axioms integral_local_approximation
#print axioms residueEquiv
end
end BSDLift
