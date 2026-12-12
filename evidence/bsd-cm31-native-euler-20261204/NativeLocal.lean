import CM31Count
/-! Close the actual chosen-minimal Euler denominator at every genuine
CM31 auxiliary prime, not just a finite field count. -/
namespace BSDPure
open WeierstrassCurve IsDedekindDomain IsDiscreteValuationRing Polynomial
open GPT6CM31AllInert GPT6CM31TrueMaximalOrderBridge GPT6CM31TrueF121
noncomputable section
set_option maxHeartbeats 15000000
set_option maxRecDepth 20000
local instance : Fact (∀ r:ℚ,r^2 ≠ (-31:ℚ)+0*r) :=
  ⟨fun r h=>by nlinarith [sq_nonneg r]⟩
variable (p:ℕ) (hp:p.Prime) (hm:p≡11[MOD372])
private noncomputable abbrev v := true_E2605_Kolyvagin_height_one_prime p hp hm

theorem small_unit_valuation (n:ℕ) (hn:0<n) (hlt:n<p) :
    (HeightOneSpectrum.valuation (Fv (v p hp hm)) (maximalIdeal (Rv (v p hp hm)))) (n:Fv (v p hp hm))=1 := by
  let V:=v p hp hm
  let R:=Rv V
  let L:=Fv V
  let e:=true_CM31_Fp2_EQUIV_actual_completed_residue p hp hm
  have hn0:(n:CM31modp p)≠0 := by
    intro he
    have hh := congrArg QuadraticAlgebra.re he
    rw [QuadraticAlgebra.re_natCast,QuadraticAlgebra.re_zero] at hh
    exact (not_le_of_gt hlt) (Nat.le_of_dvd hn ((ZMod.natCast_eq_zero_iff n p).mp hh))
  have hres : (IsLocalRing.residue R) (n:R)≠0 := by
    intro he
    have hh : e (n:CM31modp p)=0 := by simpa only [map_natCast] using he
    exact hn0 (e.injective (hh.trans e.map_zero.symm))
  rw [←map_natCast (algebraMap R L)]
  apply (HeightOneSpectrum.valuation_eq_one_iff_notMem (K:=L) (maximalIdeal R)).mpr
  intro h
  exact hres ((IsLocalRing.residue_eq_zero_iff _).mpr h)

theorem native_minimal_count :
    let V:=v p hp hm
    Nat.card ((E2605_K31_GLOBAL.baseChange (Fv V)).minimal (Rv V) |>.reduction (Rv V)).toAffine.Point =
      (p+1)^2 := by
  classical
  dsimp
  let V:=v p hp hm
  let R:=Rv V
  let L:=Fv V
  let W' := E2605Integral.map (Int.castRingHom R)
  let W := W'.baseChange L
  let e:=true_CM31_Fp2_EQUIV_actual_completed_residue p hp hm
  letI : Fact p.Prime := ⟨hp⟩
  letI : Fact (∀ r:ZMod p,r^2 ≠ (-8:ZMod p)+1*r) :=
    ⟨true_CM31_inert_no_polynomial_root p (BSDInfiniteKolyvagin.true_inert31_for_progression p hm)⟩
  letI : Fintype (CM31modp p) := Fintype.ofEquiv (ZMod p × ZMod p) (QuadraticAlgebra.equivProd (-8:ZMod p) 1).symm
  letI : Fintype (IsLocalRing.ResidueField R) := Fintype.ofEquiv (CM31modp p) e.toEquiv
  have hW : W=E2605_complete_model V := by
    dsimp [W,W',E2605_complete_model]
    rw [WeierstrassCurve.baseChange,WeierstrassCurve.map_map]
    congr 1 <;> exact RingHom.ext_int _ _
  have hg : W.HasGoodReduction R := hW ▸ true_CM31_E2605_ACTUAL_COMPLETED_HAS_GOOD_REDUCTION p hp hm
  letI : W.HasGoodReduction R := hg
  have hgmin : (W.minimal R).HasGoodReduction R :=
    true_good_reduction_of_mathlib_chosen_minimal_model W
  letI : ((W.minimal R).reduction R).IsElliptic :=
    (hasGoodReduction_iff_isElliptic_reduction R).mp hgmin
  have hr : W'.map (IsLocalRing.residue R) =
      (E2605Integral.map (Int.castRingHom (CM31modp p))).map e.toRingHom := by
    dsimp [W']
    rw [WeierstrassCurve.map_map,WeierstrassCurve.map_map]
    congr 1 <;> exact RingHom.ext_int _ _
  have hd := true_E2605_original_discriminant_nonzero_all_inert_fields p hp hm
  letI : (W'.map (IsLocalRing.residue R)).IsElliptic := ⟨by
    rw [hr,map_Δ]
    exact isUnit_iff_ne_zero.mpr ((map_ne_zero e.toRingHom).mpr hd)⟩
  have hh := bsdCJ_card_point_minimal_reduction R W'
    (HasGoodReduction.goodReduction (R:=R) (W:=W))
    (small_unit_valuation p hp hm 2 (by decide) (by have := progression_ge11 p hp hm; omega))
    (small_unit_valuation p hp hm 3 (by decide) (by have := progression_ge11 p hp hm; omega))
  change Nat.card ((W.minimal R).reduction R).toAffine.Point = _ at hh
  rw [hr,point_count_map_equiv e _ hd,progression_count p hp hm] at hh
  rw [true_CM31_GLOBAL_E2605_native_completion_exactly_same_model V,←hW]
  exact hh

theorem native_E2605_K31_auxiliary_euler (p:ℕ) (hp:p.Prime) (hm:p≡11[MOD372]) :
    let V:=v p hp hm
    (E2605_K31_GLOBAL.baseChange (Fv V)).localPolynomial (Rv V) =
      (1+C (p:ℤ)*X)^2 := by
  have hh := true_CM31_GLOBAL_E2605_ACTUAL_LOCAL_EULER_Q_IS_p_SQUARED p hp hm
  dsimp at hh ⊢
  rw [native_minimal_count p hp hm] at hh
  rw [hh]
  push_cast
  rw [show (p:ℤ)*(p:ℤ)+1-((p:ℤ)+1)^2=-(2*(p:ℤ)) by ring, map_neg, map_mul]
  simp
  ring

#print axioms small_unit_valuation
#print axioms native_minimal_count
#print axioms native_E2605_K31_auxiliary_euler
end
end BSDPure
