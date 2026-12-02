

/-! /solve#5 TWISTS: THE D = -4 TWIST y^2 = x^3 + 4x (Cremona 32a1, NOT isomorphic to y^2 = x^3 - x)
satisfies weak BSD, unconditionally. -/

/-! (1) z39/z40 generalized: a₁ = a₂ = a₃ = a₆ = 0 and ANY integral a₄. -/
theorem val_le_one_of_cube_add {K Γ₀ : Type*} [Field K] [LinearOrderedCommGroupWithZero Γ₀]
    (v : Valuation K Γ₀) {x A : K} (hA : v A ≤ 1) (h : v (x ^ 3 + A * x) ≤ 1) : v x ≤ 1 := by
  by_contra hx
  push_neg at hx
  have h13 : v x ^ 1 < v x ^ 3 := pow_lt_pow_right₀ hx (by norm_num)
  rw [pow_one] at h13
  have hAx : v (A * x) ≤ v x := by
    rw [map_mul]; calc v A * v x ≤ 1 * v x := by gcongr
      _ = v x := one_mul _
  have hlt : v (A * x) < v (x ^ 3) := by rw [map_pow]; exact hAx.trans_lt h13
  have heq : v (x ^ 3 + A * x) = v (x ^ 3) := Valuation.map_add_eq_of_lt_left v hlt
  rw [heq, map_pow] at h
  exact absurd (lt_of_lt_of_le (lt_trans hx h13) h) (lt_irrefl 1)

namespace WeierstrassCurve
section GenA
variable (R : Type*) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
variable {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K]
open IsDiscreteValuationRing IsDedekindDomain.HeightOneSpectrum

local notation "vv" => valuation K (maximalIdeal R)

theorem valuation_r_le_one_A (W : WeierstrassCurve K) (C : VariableChange K)
    [IsIntegral R W] [IsIntegral R (C • W)] (ha1 : W.a₁ = 0) (ha2 : W.a₂ = 0) (ha3 : W.a₃ = 0)
    (ha6 : W.a₆ = 0) (hA : vv W.a₄ ≤ 1)
    (hu : vv (C.u : K) = 1) (h2 : vv (2 : K) = 1) : vv C.r ≤ 1 := by
  have ht := valuation_t_le_one_E32 R W C ha1 ha3 hu h2
  have key : C.r ^ 3 + W.a₄ * C.r = (C.u : K) ^ 6 * (C • W).a₆ + C.t ^ 2 := by
    rw [variableChange_a₆, ha1, ha2, ha3, ha6]
    have : (C.u : K) * ((C.u⁻¹ : Kˣ) : K) = 1 := by simp
    have h6 : ((C.u : K) * ((C.u⁻¹ : Kˣ) : K)) ^ 6 = 1 := by rw [this, one_pow]
    linear_combination (-(C.r ^ 3 + W.a₄ * C.r - C.t ^ 2)) * h6
  apply val_le_one_of_cube_add vv hA
  rw [key]
  refine (Valuation.map_add _ _ _).trans (max_le ?_ ?_)
  · rw [map_mul, map_pow, hu, one_pow, one_mul]
    rw [← integralModel_a₆_eq R (C • W)]; exact valuation_le_one _ _
  · rw [map_pow]; exact pow_le_one₀ zero_le' ht

theorem exists_integral_variableChange_A (W : WeierstrassCurve K) [IsIntegral R W] (C : VariableChange K)
    [IsIntegral R (C • W)] (ha1 : W.a₁ = 0) (ha2 : W.a₂ = 0) (ha3 : W.a₃ = 0) (ha6 : W.a₆ = 0)
    (hA : vv W.a₄ ≤ 1)
    (hW : vv W.Δ = 1) (hCW : vv (C • W).Δ = 1) (h2 : vv (2 : K) = 1) :
    ∃ C' : VariableChange R, C'.map (algebraMap R K) = C := by
  have hu := valuation_u_eq_one_of_both_unit_disc R W C hW hCW
  obtain ⟨u', hu'⟩ := exists_unit_lift_of_valuation_eq_one R (C.u : K) hu
  obtain ⟨r', hr'⟩ := exists_lift_of_valuation_le_one R C.r
    (valuation_r_le_one_A R W C ha1 ha2 ha3 ha6 hA hu h2)
  obtain ⟨s', hs'⟩ := exists_lift_of_valuation_le_one R C.s (valuation_s_le_one R W C hu h2)
  obtain ⟨t', ht'⟩ := exists_lift_of_valuation_le_one R C.t (valuation_t_le_one_E32 R W C ha1 ha3 hu h2)
  refine ⟨⟨u', r', s', t'⟩, ?_⟩
  ext
  · simp [VariableChange.map, hu']
  · simp [VariableChange.map, hr']
  · simp [VariableChange.map, hs']
  · simp [VariableChange.map, ht']

theorem card_point_reduction_minimal_eq_A (W' : WeierstrassCurve R) [IsIntegral R (W'⁄K)]
    (C : VariableChange K) [IsIntegral R (C • (W'⁄K))] [IsMinimal R (C • (W'⁄K))]
    [Fintype (IsLocalRing.ResidueField R)] [DecidableEq (IsLocalRing.ResidueField R)]
    [((C • (W'⁄K)).reduction R).IsElliptic] [(W'.map (IsLocalRing.residue R)).IsElliptic]
    (ha1 : (W'⁄K).a₁ = 0) (ha2 : (W'⁄K).a₂ = 0) (ha3 : (W'⁄K).a₃ = 0) (ha6 : (W'⁄K).a₆ = 0)
    (hA : vv (W'⁄K).a₄ ≤ 1)
    (hW : vv (W'⁄K).Δ = 1) (hCW : vv (C • (W'⁄K)).Δ = 1) (h2 : vv (2 : K) = 1) :
    Nat.card ((C • (W'⁄K)).reduction R).toAffine.Point =
      Nat.card (W'.map (IsLocalRing.residue R)).toAffine.Point := by
  obtain ⟨C', rfl⟩ := exists_integral_variableChange_A R (W'⁄K) C ha1 ha2 ha3 ha6 hA hW hCW h2
  rw [WeierstrassCurve.Affine.card_point_eq_card_equation_add_one,
    WeierstrassCurve.Affine.card_point_eq_card_equation_add_one,
    reduction_variableChange_eq R W' C']
  rw [card_solutions_variableChange _ _]

theorem card_point_minimal_reduction_A (W' : WeierstrassCurve R) [IsIntegral R (W'⁄K)]
    [IsIntegral R ((W'⁄K).minimal R)]
    [Fintype (IsLocalRing.ResidueField R)] [DecidableEq (IsLocalRing.ResidueField R)]
    [(((W'⁄K).minimal R).reduction R).IsElliptic] [(W'.map (IsLocalRing.residue R)).IsElliptic]
    (ha1 : (W'⁄K).a₁ = 0) (ha2 : (W'⁄K).a₂ = 0) (ha3 : (W'⁄K).a₃ = 0) (ha6 : (W'⁄K).a₆ = 0)
    (hA : vv (W'⁄K).a₄ ≤ 1)
    (hW : vv (W'⁄K).Δ = 1) (h2 : vv (2 : K) = 1) :
    Nat.card (((W'⁄K).minimal R).reduction R).toAffine.Point =
      Nat.card (W'.map (IsLocalRing.residue R)).toAffine.Point := by
  haveI hI : IsIntegral R ((exists_isMinimal R (W'⁄K)).choose • (W'⁄K)) :=
    ‹IsIntegral R ((W'⁄K).minimal R)›
  haveI hM : IsMinimal R ((exists_isMinimal R (W'⁄K)).choose • (W'⁄K)) :=
    (exists_isMinimal R (W'⁄K)).choose_spec
  haveI hE : (((exists_isMinimal R (W'⁄K)).choose • (W'⁄K)).reduction R).IsElliptic :=
    ‹(((W'⁄K).minimal R).reduction R).IsElliptic›
  exact card_point_reduction_minimal_eq_A R W' (exists_isMinimal R (W'⁄K)).choose ha1 ha2 ha3 ha6
    hA hW (valuation_Δ_minimal_eq_one R (W'⁄K) hW) h2
end GenA
end WeierstrassCurve

/-! (2)-(4) the curve, good reduction and the reduction count at odd p. -/
def Em4Q : WeierstrassCurve ℚ := ⟨0, 0, 0, 4, 0⟩

theorem Em4Q_Δ : Em4Q.Δ = -4096 := by
  simp [Em4Q, WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄, WeierstrassCurve.b₆,
    WeierstrassCurve.b₈]; norm_num

theorem Em4Q_c₄ : Em4Q.c₄ = -192 := by
  simp [Em4Q, WeierstrassCurve.c₄, WeierstrassCurve.b₂, WeierstrassCurve.b₄]; norm_num

section Em4odd
open IsDedekindDomain IsDiscreteValuationRing
variable (v : HeightOneSpectrum (NumberField.RingOfIntegers ℚ))

instance Em4_isIntegral :
    WeierstrassCurve.IsIntegral (v.adicCompletionIntegers ℚ) (Em4Q.baseChange (v.adicCompletion ℚ)) :=
  ⟨⟨⟨0, 0, 0, 4, 0⟩, by
    ext <;> simp [Em4Q, WeierstrassCurve.baseChange, WeierstrassCurve.map, map_ofNat]⟩⟩

theorem not_mem_pow_two (hv : ((2 : ℤ) : NumberField.RingOfIntegers ℚ) ∉ v.asIdeal) (k : ℕ) :
    (((2 ^ k : ℤ)) : NumberField.RingOfIntegers ℚ) ∉ v.asIdeal := by
  intro h; apply hv
  have : ((2 : ℤ) : NumberField.RingOfIntegers ℚ) ^ k ∈ v.asIdeal := by push_cast at h ⊢; exact h
  exact v.isPrime.mem_of_pow_mem k this

theorem Em4_good_at_odd (hv : ((2 : ℤ) : NumberField.RingOfIntegers ℚ) ∉ v.asIdeal) :
    ((Em4Q.baseChange (v.adicCompletion ℚ)).minimal (v.adicCompletionIntegers ℚ)).HasGoodReduction
      (v.adicCompletionIntegers ℚ) := by
  have h12 := not_mem_pow_two v hv 12
  have hΔ : HeightOneSpectrum.valuation (v.adicCompletion ℚ)
      (maximalIdeal (v.adicCompletionIntegers ℚ)) (Em4Q.baseChange (v.adicCompletion ℚ)).Δ = 1 := by
    simp only [WeierstrassCurve.baseChange, WeierstrassCurve.map_Δ, Em4Q_Δ, map_neg, map_ofNat,
      Valuation.map_neg]
    have := dvr_val_unit v h12
    simpa using this
  have hm := WeierstrassCurve.valuation_Δ_minimal_eq_one _ _ hΔ
  exact WeierstrassCurve.hasGoodReduction_of_valuation_Δ_eq_one _ _ hm

open WeierstrassCurve in
theorem Em4_red_count_odd (p : ℕ) [hpF : Fact p.Prime] (hp2 : p ≠ 2) :
    let w := (Rat.HeightOneSpectrum.primesEquiv (R := NumberField.RingOfIntegers ℚ)).symm ⟨p, hpF.out⟩
    Nat.card (((Em4Q.baseChange (w.adicCompletion ℚ)).minimal (w.adicCompletionIntegers ℚ)).reduction
        (w.adicCompletionIntegers ℚ)).toAffine.Point =
      (Finset.univ.filter fun xy : ZMod p × ZMod p => xy.2 ^ 2 = xy.1 ^ 3 + 4 * xy.1).card + 1 := by
  intro w
  have hpv : (Rat.HeightOneSpectrum.primesEquiv w : ℕ) = p :=
    congrArg Subtype.val (Equiv.apply_symm_apply _ _)
  have hnot : ∀ q : ℕ, q.Prime → q ≠ p → ((q : ℤ) : NumberField.RingOfIntegers ℚ) ∉ w.asIdeal := by
    intro q hq hqp hd
    rw [int_mem_place_iff, hpv] at hd
    exact hqp ((Nat.prime_dvd_prime_iff_eq hpF.out hq).1 (by exact_mod_cast hd)).symm
  have hodd := hnot 2 Nat.prime_two (Ne.symm hp2)
  have hgood := Em4_good_at_odd w hodd
  have h12 := not_mem_pow_two w hodd 12
  let R := w.adicCompletionIntegers ℚ
  let K := w.adicCompletion ℚ
  let W' : WeierstrassCurve R := ⟨0, 0, 0, 4, 0⟩
  have hEq : W'.baseChange K = Em4Q.baseChange K := by
    ext <;> simp [W', Em4Q, WeierstrassCurve.baseChange, WeierstrassCurve.map, map_ofNat]
  have hcardR : Nat.card (IsLocalRing.ResidueField R) = p := by
    rw [card_residueField_adicCompletionIntegers_rat, hpv]
  haveI : Finite (IsLocalRing.ResidueField R) := Nat.finite_of_card_ne_zero (by rw [hcardR]; exact hpF.out.ne_zero)
  letI : Fintype (IsLocalRing.ResidueField R) := Fintype.ofFinite _
  classical
  have hK : Fintype.card (IsLocalRing.ResidueField R) = p := by rw [← Nat.card_eq_fintype_card, hcardR]
  let iso := ringEquivZModOfCard hK
  let E : WeierstrassCurve (ZMod p) := ⟨0, 0, 0, 4, 0⟩
  have hmapE : (W'.map (IsLocalRing.residue R)).map (iso : IsLocalRing.ResidueField R →+* ZMod p) = E := by
    ext <;> simp [W', E, WeierstrassCurve.map, map_ofNat]
  have hΔp : (4096 : ZMod p) ≠ 0 := by
    intro h
    have : ((2 ^ 12 : ℕ) : ZMod p) = 0 := by push_cast; norm_num; exact h
    rw [ZMod.natCast_eq_zero_iff] at this
    exact hp2 ((Nat.prime_dvd_prime_iff_eq hpF.out Nat.prime_two).1 (hpF.out.dvd_of_dvd_pow this))
  have hEΔ : E.Δ = -4096 := by simp [E, WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
    WeierstrassCurve.b₆, WeierstrassCurve.b₈]; norm_num
  have hEΔne : E.Δ ≠ 0 := by rw [hEΔ]; exact neg_ne_zero.mpr hΔp
  haveI hEell : E.IsElliptic := (E.isElliptic_iff).2 (Ne.isUnit hEΔne)
  haveI hW'ell : (W'.map (IsLocalRing.residue R)).IsElliptic := by
    refine ((W'.map (IsLocalRing.residue R)).isElliptic_iff).2 (Ne.isUnit ?_)
    intro h0
    have := congrArg (iso : IsLocalRing.ResidueField R →+* ZMod p) h0
    rw [map_zero, ← WeierstrassCurve.map_Δ, hmapE] at this
    exact hEΔne this
  haveI hmapell : ((W'.map (IsLocalRing.residue R)).map (iso : IsLocalRing.ResidueField R →+* ZMod p)).IsElliptic := by
    rw [hmapE]; exact hEell
  haveI : (((Em4Q.baseChange K).minimal R).reduction R).IsElliptic :=
    (hasGoodReduction_iff_isElliptic_reduction R).1 hgood
  haveI : IsIntegral R (W'.baseChange K) := by rw [hEq]; infer_instance
  haveI : (((W'.baseChange K).minimal R).reduction R).IsElliptic := by
    have := hgood; rw [← hEq] at this; exact (hasGoodReduction_iff_isElliptic_reduction R).1 this
  have hW : HeightOneSpectrum.valuation K (maximalIdeal R) (W'.baseChange K).Δ = 1 := by
    rw [hEq]
    simp only [WeierstrassCurve.baseChange, WeierstrassCurve.map_Δ, Em4Q_Δ, map_neg, map_ofNat,
      Valuation.map_neg]
    simpa using dvr_val_unit w h12
  have hv2 : HeightOneSpectrum.valuation K (maximalIdeal R) (2 : K) = 1 := by
    simpa using dvr_val_unit w hodd
  have hc1 : (W'.baseChange K).a₁ = 0 := by simp [W', WeierstrassCurve.baseChange, WeierstrassCurve.map]
  have hc2 : (W'.baseChange K).a₂ = 0 := by simp [W', WeierstrassCurve.baseChange, WeierstrassCurve.map]
  have hc3 : (W'.baseChange K).a₃ = 0 := by simp [W', WeierstrassCurve.baseChange, WeierstrassCurve.map]
  have hc6 : (W'.baseChange K).a₆ = 0 := by simp [W', WeierstrassCurve.baseChange, WeierstrassCurve.map]
  have hA : HeightOneSpectrum.valuation K (maximalIdeal R) (W'.baseChange K).a₄ ≤ 1 := by
    have : (W'.baseChange K).a₄ = algebraMap R K 4 := by
      simp [W', WeierstrassCurve.baseChange, WeierstrassCurve.map]
    rw [this]; exact HeightOneSpectrum.valuation_le_one _ _
  have J := card_point_minimal_reduction_A R W' hc1 hc2 hc3 hc6 hA hW hv2
  have T := card_point_eq_zmod hK (W'.map (IsLocalRing.residue R))
  have L : Nat.card (((Em4Q.baseChange K).minimal R).reduction R).toAffine.Point =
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
end Em4odd

/-! (5) at 2: not good (Em4_no_good_model), not multiplicative (v(c₄) = exp(-6), 4 ∤ 6). -/
theorem zm_pow4_ne (x : ℤᵐ⁰) : x ^ 4 ≠ WithZero.exp (6 : ℤ) := by
  rcases eq_or_ne x 0 with rfl | hx
  · simpa using (WithZero.exp_ne_zero (a := (6 : ℤ))).symm
  · rw [← WithZero.exp_log hx, ← WithZero.exp_nsmul]
    intro h
    have := WithZero.exp_injective h
    simp at this
    omega

section Em4two
open IsDedekindDomain IsDiscreteValuationRing WithZero
variable (v : HeightOneSpectrum (NumberField.RingOfIntegers ℚ))

theorem Em4_vals_at_two (hv : v.asIdeal = Ideal.span {((2 : ℤ) : NumberField.RingOfIntegers ℚ)}) :
    HeightOneSpectrum.valuation (v.adicCompletion ℚ) (maximalIdeal (v.adicCompletionIntegers ℚ)) 2
      = exp (-1 : ℤ) ∧
    HeightOneSpectrum.valuation (v.adicCompletion ℚ) (maximalIdeal (v.adicCompletionIntegers ℚ)) 3
      = 1 := by
  refine ⟨dvr_val_two v hv, ?_⟩
  have := dvr_val_unit v (s := 3) (by rw [hv, Ideal.mem_span_singleton]; rintro ⟨c, hc⟩; have := congrArg Rat.ringOfIntegersEquiv hc; simp only [map_mul, map_ofNat, map_intCast, Int.cast_ofNat] at this; omega)
  simpa using this

theorem Em4_not_good_at_two (hv : v.asIdeal = Ideal.span {((2 : ℤ) : NumberField.RingOfIntegers ℚ)}) :
    ¬ ((Em4Q.baseChange (v.adicCompletion ℚ)).minimal (v.adicCompletionIntegers ℚ)).HasGoodReduction
      (v.adicCompletionIntegers ℚ) := by
  intro h
  obtain ⟨h2, h3⟩ := Em4_vals_at_two v hv
  set R := v.adicCompletionIntegers ℚ
  set K := v.adicCompletion ℚ
  set W := Em4Q.baseChange K
  have hΔ : HeightOneSpectrum.valuation K (maximalIdeal R) W.Δ = exp (-12 : ℤ) := by
    simp only [W, WeierstrassCurve.baseChange, WeierstrassCurve.map_Δ, Em4Q_Δ, map_neg, map_ofNat,
      Valuation.map_neg]
    rw [show (4096 : K) = 2 ^ 12 by norm_num, map_pow, h2, ← exp_nsmul]; norm_num
  haveI : WeierstrassCurve.IsIntegral R ((W.exists_isMinimal R).choose • W) :=
    inferInstanceAs (WeierstrassCurve.IsIntegral R (W.minimal R))
  exact Em4_no_good_model R W (by simp [W, Em4Q, WeierstrassCurve.baseChange, WeierstrassCurve.map])
    (by simp [W, Em4Q, WeierstrassCurve.baseChange, WeierstrassCurve.map])
    (by simp [W, Em4Q, WeierstrassCurve.baseChange, WeierstrassCurve.map])
    (by simp [W, Em4Q, WeierstrassCurve.baseChange, WeierstrassCurve.map]) hΔ h2 h3 _ h.goodReduction

theorem Em4_not_mult_at_two (hv : v.asIdeal = Ideal.span {((2 : ℤ) : NumberField.RingOfIntegers ℚ)}) :
    ¬ ((Em4Q.baseChange (v.adicCompletion ℚ)).minimal (v.adicCompletionIntegers ℚ)).HasMultiplicativeReduction
      (v.adicCompletionIntegers ℚ) := by
  intro h
  obtain ⟨h2, h3⟩ := Em4_vals_at_two v hv
  set R := v.adicCompletionIntegers ℚ
  set K := v.adicCompletion ℚ
  set W := Em4Q.baseChange K
  have hc : HeightOneSpectrum.valuation K (maximalIdeal R) W.c₄ = exp (-6 : ℤ) := by
    simp only [W, WeierstrassCurve.baseChange, WeierstrassCurve.map_c₄, Em4Q_c₄, map_neg, map_ofNat,
      Valuation.map_neg]
    rw [show (192 : K) = 2 ^ 6 * 3 by norm_num, map_mul, map_pow, h2, h3, mul_one, ← exp_nsmul]; norm_num
  have hm := h.multiplicativeReduction
  change HeightOneSpectrum.valuation K (maximalIdeal R) ((W.exists_isMinimal R).choose • W).c₄ = 1 at hm
  rw [WeierstrassCurve.variableChange_c₄, map_mul, map_pow, hc] at hm
  set x := HeightOneSpectrum.valuation K (maximalIdeal R) (((W.exists_isMinimal R).choose.u⁻¹ : Kˣ) : K)
  apply zm_pow4_ne x
  have e : exp (-6 : ℤ) * exp (6 : ℤ) = (1 : ℤᵐ⁰) := by rw [← exp_add]; simp
  calc x ^ 4 = x ^ 4 * (exp (-6 : ℤ) * exp (6 : ℤ)) := by rw [e, mul_one]
    _ = (x ^ 4 * exp (-6 : ℤ)) * exp (6 : ℤ) := by rw [mul_assoc]
    _ = exp (6 : ℤ) := by rw [hm, one_mul]
end Em4two

/-! (6) the L-function of y^2 = x^3 + 4x IS the L-function of y^2 = x^3 - x. -/
open WeierstrassCurve IsDedekindDomain in
theorem localPolynomial_eq_one_of_bad (R : Type*) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K] (A : WeierstrassCurve K)
    (hg : ¬ HasGoodReduction R (minimal R A)) (hm : ¬ HasMultiplicativeReduction R (minimal R A)) :
    localPolynomial R A = 1 := by
  unfold localPolynomial
  rw [if_neg hg, if_neg (fun h => hm h.toHasMultiplicativeReduction), if_neg hm]

open WeierstrassCurve IsDedekindDomain in
theorem Em4_card_eq (v : HeightOneSpectrum (NumberField.RingOfIntegers ℚ))
    (hodd : ((2 : ℤ) : NumberField.RingOfIntegers ℚ) ∉ v.asIdeal) :
    Nat.card ((minimal (v.adicCompletionIntegers ℚ) (Em4Q.baseChange (v.adicCompletion ℚ))).reduction
        (v.adicCompletionIntegers ℚ)).toAffine.Point =
      Nat.card ((minimal (v.adicCompletionIntegers ℚ) (E32Q.baseChange (v.adicCompletion ℚ))).reduction
        (v.adicCompletionIntegers ℚ)).toAffine.Point := by
  set p := (Rat.HeightOneSpectrum.primesEquiv v : ℕ)
  haveI hpF : Fact p.Prime := ⟨(Rat.HeightOneSpectrum.primesEquiv v).2⟩
  have hp2 : p ≠ 2 := by
    intro h; apply hodd
    rw [int_mem_place_iff]; rw [show ((Rat.HeightOneSpectrum.primesEquiv v : ℕ) : ℤ) = 2 by exact_mod_cast h]
  have hvv : v = (Rat.HeightOneSpectrum.primesEquiv (R := NumberField.RingOfIntegers ℚ)).symm ⟨p, hpF.out⟩ :=
    ((Equiv.symm_apply_apply _ v).symm)
  have A := Em4_red_count_odd p hp2
  have B := E32_red_count_odd p hp2
  simp only at A B
  rw [← hvv] at A B
  rw [A, B]
  have hch : ringChar (ZMod p) ≠ 2 := by rw [ZMod.ringChar_zmod_n]; exact hp2
  have C := count_minus4_eq (F := ZMod p) hch
  have C' : (Finset.univ.filter fun xy : ZMod p × ZMod p => xy.2 ^ 2 = xy.1 ^ 3 + 4 * xy.1).card =
      (Finset.univ.filter fun xy : ZMod p × ZMod p => xy.2 ^ 2 = xy.1 ^ 3 - xy.1).card := by
    have e1 : (Finset.univ.filter fun xy : ZMod p × ZMod p => xy.2 ^ 2 = xy.1 ^ 3 + 4 * xy.1) =
        (Finset.univ.filter fun xy : ZMod p × ZMod p => xy.2 ^ 2 = xy.1 ^ 3 - (-4) * xy.1) := by
      apply Finset.filter_congr; intro xy _; constructor <;> intro h <;> linear_combination h
    have e2 : (Finset.univ.filter fun xy : ZMod p × ZMod p => xy.2 ^ 2 = xy.1 ^ 3 - xy.1) =
        (Finset.univ.filter fun xy : ZMod p × ZMod p => xy.2 ^ 2 = xy.1 ^ 3 - 1 * xy.1) := by
      apply Finset.filter_congr; intro xy _; constructor <;> intro h <;> linear_combination h
    rw [e1, e2]; exact_mod_cast C
  rw [C']

open WeierstrassCurve IsDedekindDomain in
theorem Em4_LFunction : Em4Q.LFunction = E32Q.LFunction := by
  unfold WeierstrassCurve.LFunction
  congr 1
  funext p
  unfold localEulerFactor localPowerSeries
  congr 2
  by_cases h2 : ((2 : ℤ) : NumberField.RingOfIntegers ℚ) ∈ p.asIdeal
  · have hv := two_place p h2
    rw [localPolynomial_eq_one_of_bad _ _ (Em4_not_good_at_two p hv) (Em4_not_mult_at_two p hv),
      localPolynomial_eq_one_of_bad _ _ (E32_not_good_at_two p hv) (E32_not_mult_at_two p hv)]
  · unfold localPolynomial
    rw [if_pos (Em4_good_at_odd p h2), if_pos (E32_good_at_odd p h2), Em4_card_eq p h2]

/-! (7) WEAK BSD FOR THE TWIST. -/
theorem Em4_weakBSD : WeierstrassCurve.Affine.NumberField.WeakBSD Em4R.E := by
  apply weakBSD_E32_of_coeff
  · show (⟨0, 0, 0, -1, 0⟩ : WeierstrassCurve ℚ).LFunction = Em4Q.LFunction
    exact Em4_LFunction.symm
  · rw [E32R.rank_zero, Em4R.rank_zero]

#print axioms Em4_weakBSD
