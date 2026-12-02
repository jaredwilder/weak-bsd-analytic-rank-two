
/- /solve#2 step 16 (/thinkbigger): THE FAMILY. The minimal-model count bridge for EVERY congruent curve
E_n : y² = x³ - n²x at every place where 64n⁶ is a unit (p = 3 included), one theorem for all n. -/
def EnQ (n : ℤ) : WeierstrassCurve ℚ := ⟨0, 0, 0, ((-(n ^ 2) : ℤ) : ℚ), 0⟩

theorem EnQ_Δ (n : ℤ) : (EnQ n).Δ = ((64 * n ^ 6 : ℤ) : ℚ) := by
  simp [EnQ, WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
    WeierstrassCurve.b₆, WeierstrassCurve.b₈]; ring

section EnRed
open IsDedekindDomain NumberField WeierstrassCurve IsLocalRing

theorem En_red_count (n : ℤ) (p : ℕ) [hpF : Fact p.Prime] (hp2 : p ≠ 2)
    (w : HeightOneSpectrum (NumberField.RingOfIntegers ℚ))
    (hw : w = (Rat.HeightOneSpectrum.primesEquiv (R := NumberField.RingOfIntegers ℚ)).symm ⟨p, hpF.out⟩)
    [IsIntegral (w.adicCompletionIntegers ℚ) ((EnQ n).baseChange (w.adicCompletion ℚ))]
    (hgood : (((EnQ n).baseChange (w.adicCompletion ℚ)).minimal (w.adicCompletionIntegers ℚ)).HasGoodReduction
      (w.adicCompletionIntegers ℚ))
    (hD : ((64 * n ^ 6 : ℤ) : NumberField.RingOfIntegers ℚ) ∉ w.asIdeal) :
    Nat.card ((((EnQ n).baseChange (w.adicCompletion ℚ)).minimal (w.adicCompletionIntegers ℚ)).reduction
        (w.adicCompletionIntegers ℚ)).toAffine.Point =
      (Finset.univ.filter fun xy : ZMod p × ZMod p =>
        xy.2 ^ 2 = xy.1 ^ 3 + ((-(n ^ 2) : ℤ) : ZMod p) * xy.1).card + 1 := by
  have hpv : (Rat.HeightOneSpectrum.primesEquiv w : ℕ) = p := by
    subst hw; exact congrArg Subtype.val (Equiv.apply_symm_apply _ _)
  have h2n : ((2 : ℤ) : NumberField.RingOfIntegers ℚ) ∉ w.asIdeal := by
    intro hd
    rw [int_mem_place_iff, hpv] at hd
    exact hp2 ((Nat.prime_dvd_prime_iff_eq hpF.out Nat.prime_two).1 (by exact_mod_cast hd))
  let R := w.adicCompletionIntegers ℚ
  let K := w.adicCompletion ℚ
  let W' : WeierstrassCurve R := ⟨0, 0, 0, ((-(n ^ 2) : ℤ) : R), 0⟩
  have hEq : W'.baseChange K = (EnQ n).baseChange K := by
    ext <;> simp only [W', EnQ, WeierstrassCurve.baseChange, WeierstrassCurve.map, map_zero, map_intCast] <;> simp
  have hcardR : Nat.card (IsLocalRing.ResidueField R) = p := by
    rw [card_residueField_adicCompletionIntegers_rat, hpv]
  haveI : Finite (IsLocalRing.ResidueField R) := Nat.finite_of_card_ne_zero (by rw [hcardR]; exact hpF.out.ne_zero)
  letI : Fintype (IsLocalRing.ResidueField R) := Fintype.ofFinite _
  classical
  have hK : Fintype.card (IsLocalRing.ResidueField R) = p := by rw [← Nat.card_eq_fintype_card, hcardR]
  let iso := ringEquivZModOfCard hK
  let E : WeierstrassCurve (ZMod p) := ⟨0, 0, 0, ((-(n ^ 2) : ℤ) : ZMod p), 0⟩
  have hmapE : (W'.map (IsLocalRing.residue R)).map (iso : IsLocalRing.ResidueField R →+* ZMod p) = E := by
    ext <;> simp only [W', E, WeierstrassCurve.map, map_zero, map_intCast]
  haveI : (((EnQ n).baseChange K).minimal R).reduction R |>.IsElliptic :=
    (hasGoodReduction_iff_isElliptic_reduction R).1 hgood
  haveI : IsIntegral R (W'.baseChange K) := by rw [hEq]; infer_instance
  haveI : (((W'.baseChange K).minimal R).reduction R).IsElliptic := by
    have := hgood; rw [← hEq] at this; exact (hasGoodReduction_iff_isElliptic_reduction R).1 this
  have hW : HeightOneSpectrum.valuation K (IsDiscreteValuationRing.maximalIdeal R) (W'.baseChange K).Δ = 1 := by
    rw [hEq]
    simp only [WeierstrassCurve.baseChange, WeierstrassCurve.map_Δ, EnQ_Δ, map_intCast]
    exact dvr_val_unit w hD
  -- residue curve elliptic: its Δ maps to the image of 64n⁶, a unit
  haveI hW'ell : (W'.map (IsLocalRing.residue R)).IsElliptic := by
    have hΔR : W'.Δ = ((64 * n ^ 6 : ℤ) : R) := by
      simp [W', WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
        WeierstrassCurve.b₆, WeierstrassCurve.b₈]; ring
    have hu : IsUnit W'.Δ := by
      have h1 : HeightOneSpectrum.valuation K (IsDiscreteValuationRing.maximalIdeal R)
          (algebraMap R K W'.Δ) = 1 := by
        rw [← WeierstrassCurve.map_Δ]; exact hW
      obtain ⟨u, hu⟩ := exists_unit_lift_of_valuation_eq_one R _ h1
      rw [← IsFractionRing.injective R K hu]; exact u.isUnit
    refine ((W'.map (IsLocalRing.residue R)).isElliptic_iff).2 ?_
    rw [WeierstrassCurve.map_Δ]; exact hu.map _
  have hv2 : HeightOneSpectrum.valuation K (IsDiscreteValuationRing.maximalIdeal R) (2 : K) = 1 := by
    simpa using dvr_val_unit w h2n
  have hc1 : (W'.baseChange K).a₁ = 0 := by simp [W', WeierstrassCurve.baseChange, WeierstrassCurve.map]
  have hc2 : (W'.baseChange K).a₂ = 0 := by simp [W', WeierstrassCurve.baseChange, WeierstrassCurve.map]
  have hc3 : (W'.baseChange K).a₃ = 0 := by simp [W', WeierstrassCurve.baseChange, WeierstrassCurve.map]
  have hc6 : (W'.baseChange K).a₆ = 0 := by simp [W', WeierstrassCurve.baseChange, WeierstrassCurve.map]
  have J := card_point_minimal_reduction_A4 R W' hc1 hc2 hc3 hc6 hW hv2
  haveI hmapell : ((W'.map (IsLocalRing.residue R)).map (iso : IsLocalRing.ResidueField R →+* ZMod p)).IsElliptic :=
    inferInstance
  haveI hEell : E.IsElliptic := by rw [← hmapE]; exact hmapell
  have T := card_point_eq_zmod hK (W'.map (IsLocalRing.residue R))
  have L : Nat.card ((((EnQ n).baseChange K).minimal R).reduction R).toAffine.Point =
      Nat.card (((W'.baseChange K).minimal R).reduction R).toAffine.Point := by rw [hEq]
  have M : Nat.card ((W'.map (IsLocalRing.residue R)).map
      (iso : IsLocalRing.ResidueField R →+* ZMod p)).toAffine.Point = Nat.card E.toAffine.Point := by
    rw [hmapE]
  refine L.trans ((J.trans T).trans (M.trans ?_))
  rw [card_point_eq_equation_succ E, Nat.card_eq_fintype_card, Fintype.card_subtype]
  congr 2
  apply Finset.filter_congr
  intro xy _
  simp [E, WeierstrassCurve.Affine.equation_iff]
  all_goals (constructor <;> intro h <;> linear_combination h)
end EnRed

#print axioms En_red_count
