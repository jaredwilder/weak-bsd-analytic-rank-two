
/-! (4) good at odd p and the reduction count. -/
section G6odd
open IsDedekindDomain IsDiscreteValuationRing
variable (v : HeightOneSpectrum (NumberField.RingOfIntegers ℚ))

instance G6_isIntegral :
    WeierstrassCurve.IsIntegral (v.adicCompletionIntegers ℚ) (G6Q.baseChange (v.adicCompletion ℚ)) :=
  ⟨⟨⟨0, 6, 0, 1, 0⟩, by
    ext <;> simp [G6Q, WeierstrassCurve.baseChange, WeierstrassCurve.map] <;> first | rfl | (congr 1; norm_num) | norm_cast⟩⟩

theorem G6_good_at_odd (hv : ((2 : ℤ) : NumberField.RingOfIntegers ℚ) ∉ v.asIdeal) :
    ((G6Q.baseChange (v.adicCompletion ℚ)).minimal (v.adicCompletionIntegers ℚ)).HasGoodReduction
      (v.adicCompletionIntegers ℚ) := by
  have h9 := not_mem_pow_two v hv 9
  have hΔ : HeightOneSpectrum.valuation (v.adicCompletion ℚ)
      (maximalIdeal (v.adicCompletionIntegers ℚ)) (G6Q.baseChange (v.adicCompletion ℚ)).Δ = 1 := by
    simp only [WeierstrassCurve.baseChange, WeierstrassCurve.map_Δ, G6Q_Δ, map_ofNat]
    have := dvr_val_unit v h9
    simpa using this
  have hm := WeierstrassCurve.valuation_Δ_minimal_eq_one _ _ hΔ
  exact WeierstrassCurve.hasGoodReduction_of_valuation_Δ_eq_one _ _ hm

open WeierstrassCurve in
theorem G6_red_count_odd (p : ℕ) [hpF : Fact p.Prime] (hp2 : p ≠ 2) :
    let w := (Rat.HeightOneSpectrum.primesEquiv (R := NumberField.RingOfIntegers ℚ)).symm ⟨p, hpF.out⟩
    Nat.card (((G6Q.baseChange (w.adicCompletion ℚ)).minimal (w.adicCompletionIntegers ℚ)).reduction
        (w.adicCompletionIntegers ℚ)).toAffine.Point =
      (Finset.univ.filter fun xy : ZMod p × ZMod p => xy.2 ^ 2 = xy.1 ^ 3 + 6 * xy.1 ^ 2 + xy.1).card + 1 := by
  intro w
  have hpv : (Rat.HeightOneSpectrum.primesEquiv w : ℕ) = p :=
    congrArg Subtype.val (Equiv.apply_symm_apply _ _)
  have hnot : ∀ q : ℕ, q.Prime → q ≠ p → ((q : ℤ) : NumberField.RingOfIntegers ℚ) ∉ w.asIdeal := by
    intro q hq hqp hd
    rw [int_mem_place_iff, hpv] at hd
    exact hqp ((Nat.prime_dvd_prime_iff_eq hpF.out hq).1 (by exact_mod_cast hd)).symm
  have hodd := hnot 2 Nat.prime_two (Ne.symm hp2)
  have hgood := G6_good_at_odd w hodd
  have h9 := not_mem_pow_two w hodd 9
  let R := w.adicCompletionIntegers ℚ
  let K := w.adicCompletion ℚ
  let W' : WeierstrassCurve R := ⟨0, 6, 0, 1, 0⟩
  have hEq : W'.baseChange K = G6Q.baseChange K := by
    ext <;> simp [W', G6Q, WeierstrassCurve.baseChange, WeierstrassCurve.map, map_ofNat]
  have hcardR : Nat.card (IsLocalRing.ResidueField R) = p := by
    rw [card_residueField_adicCompletionIntegers_rat, hpv]
  haveI : Finite (IsLocalRing.ResidueField R) := Nat.finite_of_card_ne_zero (by rw [hcardR]; exact hpF.out.ne_zero)
  letI : Fintype (IsLocalRing.ResidueField R) := Fintype.ofFinite _
  classical
  have hK : Fintype.card (IsLocalRing.ResidueField R) = p := by rw [← Nat.card_eq_fintype_card, hcardR]
  let iso := ringEquivZModOfCard hK
  let E : WeierstrassCurve (ZMod p) := ⟨0, 6, 0, 1, 0⟩
  have hmapE : (W'.map (IsLocalRing.residue R)).map (iso : IsLocalRing.ResidueField R →+* ZMod p) = E := by
    ext <;> simp [W', E, WeierstrassCurve.map, map_ofNat]
  have hΔp : (512 : ZMod p) ≠ 0 := by
    intro h
    have : ((2 ^ 9 : ℕ) : ZMod p) = 0 := by push_cast; norm_num; exact h
    rw [ZMod.natCast_eq_zero_iff] at this
    exact hp2 ((Nat.prime_dvd_prime_iff_eq hpF.out Nat.prime_two).1 (hpF.out.dvd_of_dvd_pow this))
  have hEΔ : E.Δ = 512 := by simp [E, WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
    WeierstrassCurve.b₆, WeierstrassCurve.b₈]; norm_num
  haveI hEell : E.IsElliptic := (E.isElliptic_iff).2 (by rw [hEΔ]; exact Ne.isUnit hΔp)
  haveI hW'ell : (W'.map (IsLocalRing.residue R)).IsElliptic := by
    refine ((W'.map (IsLocalRing.residue R)).isElliptic_iff).2 (Ne.isUnit ?_)
    intro h0
    have := congrArg (iso : IsLocalRing.ResidueField R →+* ZMod p) h0
    rw [map_zero, ← WeierstrassCurve.map_Δ, hmapE, hEΔ] at this
    exact hΔp this
  haveI hmapell : ((W'.map (IsLocalRing.residue R)).map (iso : IsLocalRing.ResidueField R →+* ZMod p)).IsElliptic := by
    rw [hmapE]; exact hEell
  haveI : IsIntegral R (W'.baseChange K) := by rw [hEq]; infer_instance
  haveI : (((W'.baseChange K).minimal R).reduction R).IsElliptic := by
    have := hgood; rw [← hEq] at this; exact (hasGoodReduction_iff_isElliptic_reduction R).1 this
  have hW : HeightOneSpectrum.valuation K (maximalIdeal R) (W'.baseChange K).Δ = 1 := by
    rw [hEq]
    simp only [WeierstrassCurve.baseChange, WeierstrassCurve.map_Δ, G6Q_Δ, map_ofNat]
    simpa using dvr_val_unit w h9
  have hv2 : HeightOneSpectrum.valuation K (maximalIdeal R) (2 : K) = 1 := by
    simpa using dvr_val_unit w hodd
  have hc1 : (W'.baseChange K).a₁ = 0 := by simp [W', WeierstrassCurve.baseChange, WeierstrassCurve.map]
  have hc3 : (W'.baseChange K).a₃ = 0 := by simp [W', WeierstrassCurve.baseChange, WeierstrassCurve.map]
  have hc6 : (W'.baseChange K).a₆ = 0 := by simp [W', WeierstrassCurve.baseChange, WeierstrassCurve.map]
  have hA2 : HeightOneSpectrum.valuation K (maximalIdeal R) (W'.baseChange K).a₂ ≤ 1 := by
    have : (W'.baseChange K).a₂ = algebraMap R K 6 := by
      simp [W', WeierstrassCurve.baseChange, WeierstrassCurve.map]
    rw [this]; exact HeightOneSpectrum.valuation_le_one _ _
  have hA : HeightOneSpectrum.valuation K (maximalIdeal R) (W'.baseChange K).a₄ ≤ 1 := by
    have : (W'.baseChange K).a₄ = algebraMap R K 1 := by
      simp [W', WeierstrassCurve.baseChange, WeierstrassCurve.map]
    rw [this]; exact HeightOneSpectrum.valuation_le_one _ _
  have J := card_point_minimal_reduction_B R W' hc1 hc3 hc6 hA2 hA hW hv2
  have T := card_point_eq_zmod hK (W'.map (IsLocalRing.residue R))
  have L : Nat.card (((G6Q.baseChange K).minimal R).reduction R).toAffine.Point =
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
  try (constructor <;> intro h <;> linear_combination h)
end G6odd

/-! (5) at 2: v(Δ) = exp(-9) (12 ∤ 9): not good; v(c₄) = exp(-4): not multiplicative. -/
section G6two
open IsDedekindDomain IsDiscreteValuationRing WithZero
variable (v : HeightOneSpectrum (NumberField.RingOfIntegers ℚ))

