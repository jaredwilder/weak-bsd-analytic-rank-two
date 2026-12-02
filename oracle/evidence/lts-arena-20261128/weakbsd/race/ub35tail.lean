

/-! /solve#5: THE NEXT CURVE. y^2 = x^3 - 6x^2 + x (2-isogenous to y^2 = x^3 - x through (-1,0);
not isomorphic to any curve closed so far) satisfies weak BSD, unconditionally. -/

/-! (1) integrality with a₂ ≠ 0: a₁ = a₃ = a₆ = 0, a₂ and a₄ integral. -/
theorem val_le_one_of_cubic {K Γ₀ : Type*} [Field K] [LinearOrderedCommGroupWithZero Γ₀]
    (v : Valuation K Γ₀) {x A B : K} (hA : v A ≤ 1) (hB : v B ≤ 1)
    (h : v (x ^ 3 + A * x ^ 2 + B * x) ≤ 1) : v x ≤ 1 := by
  by_contra hx
  push_neg at hx
  have h12 : v x ^ 1 < v x ^ 2 := pow_lt_pow_right₀ hx (by norm_num)
  have h23 : v x ^ 2 < v x ^ 3 := pow_lt_pow_right₀ hx (by norm_num)
  rw [pow_one] at h12
  have hAx : v (A * x ^ 2) < v (x ^ 3) := by
    rw [map_mul, map_pow, map_pow]
    calc v A * v x ^ 2 ≤ 1 * v x ^ 2 := by gcongr
      _ = v x ^ 2 := one_mul _
      _ < v x ^ 3 := h23
  have hBx : v (B * x) < v (x ^ 3) := by
    rw [map_mul, map_pow]
    calc v B * v x ≤ 1 * v x := by gcongr
      _ = v x := one_mul _
      _ < v x ^ 3 := h12.trans h23
  have hsum : v (A * x ^ 2 + B * x) < v (x ^ 3) :=
    lt_of_le_of_lt (Valuation.map_add _ _ _) (max_lt hAx hBx)
  have heq : v (x ^ 3 + (A * x ^ 2 + B * x)) = v (x ^ 3) := Valuation.map_add_eq_of_lt_left v hsum
  rw [← add_assoc, map_pow] at heq
  rw [heq] at h
  exact absurd (lt_of_lt_of_le (lt_trans hx (h12.trans h23)) h) (lt_irrefl 1)

namespace WeierstrassCurve
section GenB
variable (R : Type*) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
variable {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K]
open IsDiscreteValuationRing IsDedekindDomain.HeightOneSpectrum

local notation "vv" => valuation K (maximalIdeal R)

theorem valuation_r_le_one_B (W : WeierstrassCurve K) (C : VariableChange K)
    [IsIntegral R W] [IsIntegral R (C • W)] (ha1 : W.a₁ = 0) (ha3 : W.a₃ = 0)
    (ha6 : W.a₆ = 0) (hA2 : vv W.a₂ ≤ 1) (hA : vv W.a₄ ≤ 1)
    (hu : vv (C.u : K) = 1) (h2 : vv (2 : K) = 1) : vv C.r ≤ 1 := by
  have ht := valuation_t_le_one_E32 R W C ha1 ha3 hu h2
  have key : C.r ^ 3 + W.a₂ * C.r ^ 2 + W.a₄ * C.r = (C.u : K) ^ 6 * (C • W).a₆ + C.t ^ 2 := by
    rw [variableChange_a₆, ha1, ha3, ha6]
    have : (C.u : K) * ((C.u⁻¹ : Kˣ) : K) = 1 := by simp
    have h6 : ((C.u : K) * ((C.u⁻¹ : Kˣ) : K)) ^ 6 = 1 := by rw [this, one_pow]
    linear_combination (-(C.r ^ 3 + W.a₂ * C.r ^ 2 + W.a₄ * C.r - C.t ^ 2)) * h6
  apply val_le_one_of_cubic vv hA2 hA
  rw [key]
  refine (Valuation.map_add _ _ _).trans (max_le ?_ ?_)
  · rw [map_mul, map_pow, hu, one_pow, one_mul]
    rw [← integralModel_a₆_eq R (C • W)]; exact valuation_le_one _ _
  · rw [map_pow]; exact pow_le_one₀ zero_le' ht

theorem exists_integral_variableChange_B (W : WeierstrassCurve K) [IsIntegral R W] (C : VariableChange K)
    [IsIntegral R (C • W)] (ha1 : W.a₁ = 0) (ha3 : W.a₃ = 0) (ha6 : W.a₆ = 0)
    (hA2 : vv W.a₂ ≤ 1) (hA : vv W.a₄ ≤ 1)
    (hW : vv W.Δ = 1) (hCW : vv (C • W).Δ = 1) (h2 : vv (2 : K) = 1) :
    ∃ C' : VariableChange R, C'.map (algebraMap R K) = C := by
  have hu := valuation_u_eq_one_of_both_unit_disc R W C hW hCW
  obtain ⟨u', hu'⟩ := exists_unit_lift_of_valuation_eq_one R (C.u : K) hu
  obtain ⟨r', hr'⟩ := exists_lift_of_valuation_le_one R C.r
    (valuation_r_le_one_B R W C ha1 ha3 ha6 hA2 hA hu h2)
  obtain ⟨s', hs'⟩ := exists_lift_of_valuation_le_one R C.s (valuation_s_le_one R W C hu h2)
  obtain ⟨t', ht'⟩ := exists_lift_of_valuation_le_one R C.t (valuation_t_le_one_E32 R W C ha1 ha3 hu h2)
  refine ⟨⟨u', r', s', t'⟩, ?_⟩
  ext
  · simp [VariableChange.map, hu']
  · simp [VariableChange.map, hr']
  · simp [VariableChange.map, hs']
  · simp [VariableChange.map, ht']

theorem card_point_reduction_minimal_eq_B (W' : WeierstrassCurve R) [IsIntegral R (W'⁄K)]
    (C : VariableChange K) [IsIntegral R (C • (W'⁄K))] [IsMinimal R (C • (W'⁄K))]
    [Fintype (IsLocalRing.ResidueField R)] [DecidableEq (IsLocalRing.ResidueField R)]
    [((C • (W'⁄K)).reduction R).IsElliptic] [(W'.map (IsLocalRing.residue R)).IsElliptic]
    (ha1 : (W'⁄K).a₁ = 0) (ha3 : (W'⁄K).a₃ = 0) (ha6 : (W'⁄K).a₆ = 0)
    (hA2 : vv (W'⁄K).a₂ ≤ 1) (hA : vv (W'⁄K).a₄ ≤ 1)
    (hW : vv (W'⁄K).Δ = 1) (hCW : vv (C • (W'⁄K)).Δ = 1) (h2 : vv (2 : K) = 1) :
    Nat.card ((C • (W'⁄K)).reduction R).toAffine.Point =
      Nat.card (W'.map (IsLocalRing.residue R)).toAffine.Point := by
  obtain ⟨C', rfl⟩ := exists_integral_variableChange_B R (W'⁄K) C ha1 ha3 ha6 hA2 hA hW hCW h2
  rw [WeierstrassCurve.Affine.card_point_eq_card_equation_add_one,
    WeierstrassCurve.Affine.card_point_eq_card_equation_add_one,
    reduction_variableChange_eq R W' C']
  rw [card_solutions_variableChange _ _]

theorem card_point_minimal_reduction_B (W' : WeierstrassCurve R) [IsIntegral R (W'⁄K)]
    [IsIntegral R ((W'⁄K).minimal R)]
    [Fintype (IsLocalRing.ResidueField R)] [DecidableEq (IsLocalRing.ResidueField R)]
    [(((W'⁄K).minimal R).reduction R).IsElliptic] [(W'.map (IsLocalRing.residue R)).IsElliptic]
    (ha1 : (W'⁄K).a₁ = 0) (ha3 : (W'⁄K).a₃ = 0) (ha6 : (W'⁄K).a₆ = 0)
    (hA2 : vv (W'⁄K).a₂ ≤ 1) (hA : vv (W'⁄K).a₄ ≤ 1)
    (hW : vv (W'⁄K).Δ = 1) (h2 : vv (2 : K) = 1) :
    Nat.card (((W'⁄K).minimal R).reduction R).toAffine.Point =
      Nat.card (W'.map (IsLocalRing.residue R)).toAffine.Point := by
  haveI hI : IsIntegral R ((exists_isMinimal R (W'⁄K)).choose • (W'⁄K)) :=
    ‹IsIntegral R ((W'⁄K).minimal R)›
  haveI hM : IsMinimal R ((exists_isMinimal R (W'⁄K)).choose • (W'⁄K)) :=
    (exists_isMinimal R (W'⁄K)).choose_spec
  haveI hE : (((exists_isMinimal R (W'⁄K)).choose • (W'⁄K)).reduction R).IsElliptic :=
    ‹(((W'⁄K).minimal R).reduction R).IsElliptic›
  exact card_point_reduction_minimal_eq_B R W' (exists_isMinimal R (W'⁄K)).choose ha1 ha3 ha6
    hA2 hA hW (valuation_Δ_minimal_eq_one R (W'⁄K) hW) h2
end GenB
end WeierstrassCurve

/-! (2) the curve. -/
def F6Q : WeierstrassCurve ℚ := ⟨0, -6, 0, 1, 0⟩

theorem F6Q_Δ : F6Q.Δ = 512 := by
  simp [F6Q, WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄, WeierstrassCurve.b₆,
    WeierstrassCurve.b₈]; norm_num

theorem F6Q_c₄ : F6Q.c₄ = 528 := by
  simp [F6Q, WeierstrassCurve.c₄, WeierstrassCurve.b₂, WeierstrassCurve.b₄]; norm_num

/-! (3) counts over F_p: #{y² = x³ − 6x² + x} = #{y² = x³ − x}, via the isogeny law. -/
section F6count
open Finset
variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

theorem count_eq_sum_chi_gen (hF : ringChar F ≠ 2) (f : F → F) :
    ((univ.filter fun xy : F × F => xy.2 ^ 2 = f xy.1).card : ℤ) =
      ∑ x : F, (quadraticChar F (f x) + 1) := by
  rw [card_filter, Fintype.sum_prod_type]
  push_cast
  refine sum_congr rfl fun x _ => ?_
  rw [← quadraticChar_card_sqrts hF (f x), Set.toFinset_setOf]
  push_cast [card_filter]
  rfl

theorem count_F6_eq (hF : ringChar F ≠ 2) :
    (univ.filter fun xy : F × F => xy.2 ^ 2 = xy.1 ^ 3 - 6 * xy.1 ^ 2 + xy.1).card =
      (univ.filter fun xy : F × F => xy.2 ^ 2 = xy.1 ^ 3 - xy.1).card := by
  have h2 : (2 : F) ≠ 0 := Ring.two_ne_zero hF
  have hS : ∑ x : F, quadraticChar F (x ^ 3 - 6 * x ^ 2 + x) =
      ∑ x : F, quadraticChar F (x ^ 3 - x) := by
    have iso := sum_chi_isog hF 3 2 h2
    have l : ∑ x : F, quadraticChar F (x ^ 3 - 6 * x ^ 2 + x) =
        ∑ x : F, quadraticChar F (x * (x ^ 2 - 2 * 3 * x + (3 ^ 2 - 4 * 2))) :=
      sum_congr rfl fun x _ => by congr 1; ring
    have r : ∑ x : F, quadraticChar F (x * (x ^ 2 + 3 * x + 2)) = ∑ x : F, quadraticChar F (x ^ 3 - x) := by
      refine (Fintype.sum_equiv (Equiv.addRight (1 : F)) _ _ (fun x => ?_))
      simp only [Equiv.coe_addRight]
      congr 1; ring
    rw [l, ← iso, r]
  have A := count_eq_sum_chi_gen hF (fun x => x ^ 3 - 6 * x ^ 2 + x)
  have B := count_eq_sum_chi_gen hF (fun x => x ^ 3 - x)
  try simp only at A B
  have : ((univ.filter fun xy : F × F => xy.2 ^ 2 = xy.1 ^ 3 - 6 * xy.1 ^ 2 + xy.1).card : ℤ) =
      (univ.filter fun xy : F × F => xy.2 ^ 2 = xy.1 ^ 3 - xy.1).card := by
    rw [A, B, sum_add_distrib, sum_add_distrib, hS]
  exact_mod_cast this
end F6count

/-! (4) good at odd p and the reduction count. -/
section F6odd
open IsDedekindDomain IsDiscreteValuationRing
variable (v : HeightOneSpectrum (NumberField.RingOfIntegers ℚ))

instance F6_isIntegral :
    WeierstrassCurve.IsIntegral (v.adicCompletionIntegers ℚ) (F6Q.baseChange (v.adicCompletion ℚ)) :=
  ⟨⟨⟨0, -6, 0, 1, 0⟩, by
    ext <;> simp [F6Q, WeierstrassCurve.baseChange, WeierstrassCurve.map] <;> first | rfl | (congr 1; norm_num) | norm_cast⟩⟩

theorem F6_good_at_odd (hv : ((2 : ℤ) : NumberField.RingOfIntegers ℚ) ∉ v.asIdeal) :
    ((F6Q.baseChange (v.adicCompletion ℚ)).minimal (v.adicCompletionIntegers ℚ)).HasGoodReduction
      (v.adicCompletionIntegers ℚ) := by
  have h9 := not_mem_pow_two v hv 9
  have hΔ : HeightOneSpectrum.valuation (v.adicCompletion ℚ)
      (maximalIdeal (v.adicCompletionIntegers ℚ)) (F6Q.baseChange (v.adicCompletion ℚ)).Δ = 1 := by
    simp only [WeierstrassCurve.baseChange, WeierstrassCurve.map_Δ, F6Q_Δ, map_ofNat]
    have := dvr_val_unit v h9
    simpa using this
  have hm := WeierstrassCurve.valuation_Δ_minimal_eq_one _ _ hΔ
  exact WeierstrassCurve.hasGoodReduction_of_valuation_Δ_eq_one _ _ hm

open WeierstrassCurve in
theorem F6_red_count_odd (p : ℕ) [hpF : Fact p.Prime] (hp2 : p ≠ 2) :
    let w := (Rat.HeightOneSpectrum.primesEquiv (R := NumberField.RingOfIntegers ℚ)).symm ⟨p, hpF.out⟩
    Nat.card (((F6Q.baseChange (w.adicCompletion ℚ)).minimal (w.adicCompletionIntegers ℚ)).reduction
        (w.adicCompletionIntegers ℚ)).toAffine.Point =
      (Finset.univ.filter fun xy : ZMod p × ZMod p => xy.2 ^ 2 = xy.1 ^ 3 - 6 * xy.1 ^ 2 + xy.1).card + 1 := by
  intro w
  have hpv : (Rat.HeightOneSpectrum.primesEquiv w : ℕ) = p :=
    congrArg Subtype.val (Equiv.apply_symm_apply _ _)
  have hnot : ∀ q : ℕ, q.Prime → q ≠ p → ((q : ℤ) : NumberField.RingOfIntegers ℚ) ∉ w.asIdeal := by
    intro q hq hqp hd
    rw [int_mem_place_iff, hpv] at hd
    exact hqp ((Nat.prime_dvd_prime_iff_eq hpF.out hq).1 (by exact_mod_cast hd)).symm
  have hodd := hnot 2 Nat.prime_two (Ne.symm hp2)
  have hgood := F6_good_at_odd w hodd
  have h9 := not_mem_pow_two w hodd 9
  let R := w.adicCompletionIntegers ℚ
  let K := w.adicCompletion ℚ
  let W' : WeierstrassCurve R := ⟨0, -6, 0, 1, 0⟩
  have hEq : W'.baseChange K = F6Q.baseChange K := by
    ext <;> simp [W', F6Q, WeierstrassCurve.baseChange, WeierstrassCurve.map, map_ofNat]
  have hcardR : Nat.card (IsLocalRing.ResidueField R) = p := by
    rw [card_residueField_adicCompletionIntegers_rat, hpv]
  haveI : Finite (IsLocalRing.ResidueField R) := Nat.finite_of_card_ne_zero (by rw [hcardR]; exact hpF.out.ne_zero)
  letI : Fintype (IsLocalRing.ResidueField R) := Fintype.ofFinite _
  classical
  have hK : Fintype.card (IsLocalRing.ResidueField R) = p := by rw [← Nat.card_eq_fintype_card, hcardR]
  let iso := ringEquivZModOfCard hK
  let E : WeierstrassCurve (ZMod p) := ⟨0, -6, 0, 1, 0⟩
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
    simp only [WeierstrassCurve.baseChange, WeierstrassCurve.map_Δ, F6Q_Δ, map_ofNat]
    simpa using dvr_val_unit w h9
  have hv2 : HeightOneSpectrum.valuation K (maximalIdeal R) (2 : K) = 1 := by
    simpa using dvr_val_unit w hodd
  have hc1 : (W'.baseChange K).a₁ = 0 := by simp [W', WeierstrassCurve.baseChange, WeierstrassCurve.map]
  have hc3 : (W'.baseChange K).a₃ = 0 := by simp [W', WeierstrassCurve.baseChange, WeierstrassCurve.map]
  have hc6 : (W'.baseChange K).a₆ = 0 := by simp [W', WeierstrassCurve.baseChange, WeierstrassCurve.map]
  have hA2 : HeightOneSpectrum.valuation K (maximalIdeal R) (W'.baseChange K).a₂ ≤ 1 := by
    have : (W'.baseChange K).a₂ = algebraMap R K (-6) := by
      simp [W', WeierstrassCurve.baseChange, WeierstrassCurve.map]
    rw [this]; exact HeightOneSpectrum.valuation_le_one _ _
  have hA : HeightOneSpectrum.valuation K (maximalIdeal R) (W'.baseChange K).a₄ ≤ 1 := by
    have : (W'.baseChange K).a₄ = algebraMap R K 1 := by
      simp [W', WeierstrassCurve.baseChange, WeierstrassCurve.map]
    rw [this]; exact HeightOneSpectrum.valuation_le_one _ _
  have J := card_point_minimal_reduction_B R W' hc1 hc3 hc6 hA2 hA hW hv2
  have T := card_point_eq_zmod hK (W'.map (IsLocalRing.residue R))
  have L : Nat.card (((F6Q.baseChange K).minimal R).reduction R).toAffine.Point =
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
  constructor <;> intro h <;> linear_combination h
end F6odd

/-! (5) at 2: v(Δ) = exp(-9) (12 ∤ 9): not good; v(c₄) = exp(-4): not multiplicative. -/
section F6two
open IsDedekindDomain IsDiscreteValuationRing WithZero
variable (v : HeightOneSpectrum (NumberField.RingOfIntegers ℚ))

theorem zm_pow12_ne_exp9 (x : ℤᵐ⁰) : x ^ 12 ≠ exp (9 : ℤ) := by
  rcases eq_or_ne x 0 with rfl | hx
  · simpa using (WithZero.exp_ne_zero (a := (9 : ℤ))).symm
  · rw [← WithZero.exp_log hx, ← WithZero.exp_nsmul]
    intro h
    have := WithZero.exp_injective h
    simp at this
    omega

theorem F6_vals_at_two (hv : v.asIdeal = Ideal.span {((2 : ℤ) : NumberField.RingOfIntegers ℚ)}) :
    HeightOneSpectrum.valuation (v.adicCompletion ℚ) (maximalIdeal (v.adicCompletionIntegers ℚ))
        (F6Q.baseChange (v.adicCompletion ℚ)).Δ = exp (-9 : ℤ) ∧
    HeightOneSpectrum.valuation (v.adicCompletion ℚ) (maximalIdeal (v.adicCompletionIntegers ℚ))
        (F6Q.baseChange (v.adicCompletion ℚ)).c₄ = exp (-4 : ℤ) := by
  have h2 := dvr_val_two v hv
  have h33 : HeightOneSpectrum.valuation (v.adicCompletion ℚ)
      (maximalIdeal (v.adicCompletionIntegers ℚ)) 33 = 1 := by
    have := dvr_val_unit v (s := 33) (by rw [hv, Ideal.mem_span_singleton]; rintro ⟨c, hc⟩; have := congrArg Rat.ringOfIntegersEquiv hc; simp only [map_mul, map_ofNat, map_intCast, Int.cast_ofNat] at this; omega)
    simpa using this
  simp only [WeierstrassCurve.baseChange, WeierstrassCurve.map_Δ, WeierstrassCurve.map_c₄, F6Q_Δ,
    F6Q_c₄, map_ofNat]
  constructor
  · rw [show (512 : v.adicCompletion ℚ) = 2 ^ 9 by norm_num, map_pow, h2, ← exp_nsmul]; norm_num
  · rw [show (528 : v.adicCompletion ℚ) = 2 ^ 4 * 33 by norm_num, map_mul, map_pow, h2, h33, mul_one,
      ← exp_nsmul]; norm_num

theorem F6_not_good_at_two (hv : v.asIdeal = Ideal.span {((2 : ℤ) : NumberField.RingOfIntegers ℚ)}) :
    ¬ ((F6Q.baseChange (v.adicCompletion ℚ)).minimal (v.adicCompletionIntegers ℚ)).HasGoodReduction
      (v.adicCompletionIntegers ℚ) := by
  intro h
  have hg := h.goodReduction
  set K := v.adicCompletion ℚ
  set R := v.adicCompletionIntegers ℚ
  set W := F6Q.baseChange K
  change HeightOneSpectrum.valuation K (maximalIdeal R) ((W.exists_isMinimal R).choose • W).Δ = 1 at hg
  rw [WeierstrassCurve.variableChange_Δ, map_mul, map_pow, (F6_vals_at_two v hv).1] at hg
  set x := HeightOneSpectrum.valuation K (maximalIdeal R) (((W.exists_isMinimal R).choose.u⁻¹ : Kˣ) : K)
  apply zm_pow12_ne_exp9 x
  have e : exp (-9 : ℤ) * exp (9 : ℤ) = (1 : ℤᵐ⁰) := by rw [← exp_add]; simp
  calc x ^ 12 = x ^ 12 * (exp (-9 : ℤ) * exp (9 : ℤ)) := by rw [e, mul_one]
    _ = (x ^ 12 * exp (-9 : ℤ)) * exp (9 : ℤ) := by rw [mul_assoc]
    _ = exp (9 : ℤ) := by rw [hg, one_mul]

theorem F6_not_mult_at_two (hv : v.asIdeal = Ideal.span {((2 : ℤ) : NumberField.RingOfIntegers ℚ)}) :
    ¬ ((F6Q.baseChange (v.adicCompletion ℚ)).minimal (v.adicCompletionIntegers ℚ)).HasMultiplicativeReduction
      (v.adicCompletionIntegers ℚ) := by
  intro h
  have hm := h.multiplicativeReduction
  have hb := h.badReduction
  set K := v.adicCompletion ℚ
  set R := v.adicCompletionIntegers ℚ
  set W := F6Q.baseChange K
  obtain ⟨hΔ, hc⟩ := F6_vals_at_two v hv
  change HeightOneSpectrum.valuation K (maximalIdeal R) ((W.exists_isMinimal R).choose • W).c₄ = 1 at hm
  change HeightOneSpectrum.valuation K (maximalIdeal R) ((W.exists_isMinimal R).choose • W).Δ < 1 at hb
  rw [WeierstrassCurve.variableChange_c₄, map_mul, map_pow, hc] at hm
  rw [WeierstrassCurve.variableChange_Δ, map_mul, map_pow, hΔ] at hb
  set x := HeightOneSpectrum.valuation K (maximalIdeal R) (((W.exists_isMinimal R).choose.u⁻¹ : Kˣ) : K)
  have hx4 : x ^ 4 = exp (4 : ℤ) := by
    have e : exp (-4 : ℤ) * exp (4 : ℤ) = (1 : ℤᵐ⁰) := by rw [← exp_add]; simp
    calc x ^ 4 = x ^ 4 * (exp (-4 : ℤ) * exp (4 : ℤ)) := by rw [e, mul_one]
      _ = (x ^ 4 * exp (-4 : ℤ)) * exp (4 : ℤ) := by rw [mul_assoc]
      _ = exp (4 : ℤ) := by rw [hm, one_mul]
  have hx12 : x ^ 12 = exp (12 : ℤ) := by
    rw [show (12 : ℕ) = 4 * 3 from rfl, pow_mul, hx4, ← exp_nsmul]; norm_num
  rw [hx12, ← exp_add] at hb
  norm_num at hb
  exact absurd hb (not_lt.mpr (by rw [← exp_zero]; exact exp_le_exp.2 (by norm_num)))
end F6two

/-! (6) rank 0: every rational point is O or (0,0) (2-isogeny onto y² = x³ − 16x). -/
theorem F6_rat_points (x y : ℚ) (h : y ^ 2 = x ^ 3 - 6 * x ^ 2 + x) : x = 0 ∧ y = 0 := by
  by_cases hx : x = 0
  · subst hx; refine ⟨rfl, ?_⟩; simpa using h
  exfalso
  set X := y ^ 2 / x ^ 2
  set Y := y * (1 - x ^ 2) / x ^ 2
  have hX : X = (x ^ 2 - 6 * x + 1) / x := by
    simp only [X]; rw [h]; field_simp
  have hYX : Y ^ 2 = X * (X ^ 2 + 12 * X + 32) := by
    have hY2 : Y ^ 2 = (x ^ 3 - 6 * x ^ 2 + x) * (1 - x ^ 2) ^ 2 / x ^ 4 := by
      simp only [Y]; rw [← h]; field_simp
    rw [hY2, hX]; field_simp; ring
  have hE : (Y / 8) ^ 2 = ((X + 4) / 4) ^ 3 - (X + 4) / 4 := by linear_combination hYX / 64
  have hY0 : Y / 8 = 0 := E32_rat_point_y_eq_zero ((X + 4) / 4) (Y / 8) hE
  have hY : y * (1 - x ^ 2) = 0 := by
    have : Y = 0 := by linarith
    simp only [Y] at this
    field_simp at this
    linear_combination this
  rcases mul_eq_zero.mp hY with hy | h1
  · subst hy
    have hq : (x - 3) ^ 2 = 8 := by
      have : x * (x ^ 2 - 6 * x + 1) = 0 := by linear_combination -h
      rcases mul_eq_zero.mp this with h0 | h0
      · exact absurd h0 hx
      · linear_combination h0
    have hq2 : ((x - 3) / 2) ^ 2 = 2 := by linear_combination hq / 4
    apply irrational_sqrt_two
    refine ⟨|(x - 3) / 2|, ?_⟩
    rw [Rat.cast_abs, ← Real.sqrt_sq_eq_abs]
    congr 1
    exact_mod_cast hq2
  · have hx1 : x ^ 2 = 1 := by linarith
    have : (x - 1) * (x + 1) = 0 := by linear_combination hx1
    rcases mul_eq_zero.mp this with a | b
    · have : x = 1 := by linarith
      subst this; nlinarith [sq_nonneg y]
    · have : x = -1 := by linarith
      subst this; nlinarith [sq_nonneg y]

namespace F6R
open WeierstrassCurve WeierstrassCurve.Affine

def E : WeierstrassCurve.Affine ℚ := (⟨0, -6, 0, 1, 0⟩ : WeierstrassCurve ℚ).toAffine

theorem point_cases (P : E.Point) :
    P = 0 ∨ ∃ h : E.Nonsingular 0 0, P = .some 0 0 h := by
  rcases P with _ | ⟨x, y, h⟩
  · left; rfl
  · right
    have he := (WeierstrassCurve.Affine.equation_iff _ _).1 h.1
    simp [E] at he
    obtain ⟨rfl, rfl⟩ := F6_rat_points x y (by linear_combination he)
    exact ⟨h, rfl⟩

theorem two_smul_eq_zero (P : E.Point) : (2 : ℤ) • P = 0 := by
  rcases point_cases P with rfl | ⟨h, rfl⟩
  · exact zsmul_zero 2
  · rw [two_zsmul]
    have hneg : -(Point.some 0 0 h : E.Point) = Point.some 0 0 h := by
      rw [Point.neg_some]; congr 1; simp [E, WeierstrassCurve.Affine.negY]
    nth_rewrite 2 [← hneg]
    exact add_neg_cancel _

/-- **Rank 0 of y² = x³ − 6x² + x.** -/
theorem rank_zero : Module.finrank ℤ E.Point = 0 := by
  apply Module.finrank_eq_zero_of_rank_eq_zero
  rw [rank_eq_zero_iff]
  intro P
  exact ⟨2, two_ne_zero, two_smul_eq_zero P⟩
end F6R

/-! (7) L-function = E32's, and WEAK BSD. -/
open WeierstrassCurve IsDedekindDomain in
theorem F6_card_eq (v : HeightOneSpectrum (NumberField.RingOfIntegers ℚ))
    (hodd : ((2 : ℤ) : NumberField.RingOfIntegers ℚ) ∉ v.asIdeal) :
    Nat.card ((minimal (v.adicCompletionIntegers ℚ) (F6Q.baseChange (v.adicCompletion ℚ))).reduction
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
  have A := F6_red_count_odd p hp2
  have B := E32_red_count_odd p hp2
  try simp only at A B
  rw [← hvv] at A B
  rw [A, B]
  have hch : ringChar (ZMod p) ≠ 2 := by rw [ZMod.ringChar_zmod_n]; exact hp2
  rw [count_F6_eq hch]

open WeierstrassCurve IsDedekindDomain in
theorem F6_LFunction : F6Q.LFunction = E32Q.LFunction := by
  unfold WeierstrassCurve.LFunction
  congr 1
  funext p
  unfold localEulerFactor localPowerSeries
  congr 2
  by_cases h2 : ((2 : ℤ) : NumberField.RingOfIntegers ℚ) ∈ p.asIdeal
  · have hv := two_place p h2
    rw [localPolynomial_eq_one_of_bad _ _ (F6_not_good_at_two p hv) (F6_not_mult_at_two p hv),
      localPolynomial_eq_one_of_bad _ _ (E32_not_good_at_two p hv) (E32_not_mult_at_two p hv)]
  · unfold localPolynomial
    rw [if_pos (F6_good_at_odd p h2), if_pos (E32_good_at_odd p h2), F6_card_eq p h2]

/-- **WEAK BSD FOR y² = x³ − 6x² + x**, unconditional. -/
theorem F6_weakBSD : WeierstrassCurve.Affine.NumberField.WeakBSD F6R.E := by
  apply weakBSD_E32_of_coeff
  · show (⟨0, 0, 0, -1, 0⟩ : WeierstrassCurve ℚ).LFunction = F6Q.LFunction
    exact F6_LFunction.symm
  · rw [E32R.rank_zero, F6R.rank_zero]

#print axioms F6_weakBSD
