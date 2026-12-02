theorem G6_vals_at_two (hv : v.asIdeal = Ideal.span {((2 : ℤ) : NumberField.RingOfIntegers ℚ)}) :
    HeightOneSpectrum.valuation (v.adicCompletion ℚ) (maximalIdeal (v.adicCompletionIntegers ℚ))
        (G6Q.baseChange (v.adicCompletion ℚ)).Δ = exp (-9 : ℤ) ∧
    HeightOneSpectrum.valuation (v.adicCompletion ℚ) (maximalIdeal (v.adicCompletionIntegers ℚ))
        (G6Q.baseChange (v.adicCompletion ℚ)).c₄ = exp (-4 : ℤ) := by
  have h2 := dvr_val_two v hv
  have h33 : HeightOneSpectrum.valuation (v.adicCompletion ℚ)
      (maximalIdeal (v.adicCompletionIntegers ℚ)) 33 = 1 := by
    have := dvr_val_unit v (s := 33) (by rw [hv, Ideal.mem_span_singleton]; rintro ⟨c, hc⟩; have := congrArg Rat.ringOfIntegersEquiv hc; simp only [map_mul, map_ofNat, map_intCast, Int.cast_ofNat] at this; omega)
    simpa using this
  simp only [WeierstrassCurve.baseChange, WeierstrassCurve.map_Δ, WeierstrassCurve.map_c₄, G6Q_Δ,
    G6Q_c₄, map_ofNat]
  constructor
  · rw [show (512 : v.adicCompletion ℚ) = 2 ^ 9 by norm_num, map_pow, h2, ← exp_nsmul]; norm_num
  · rw [show (528 : v.adicCompletion ℚ) = 2 ^ 4 * 33 by norm_num, map_mul, map_pow, h2, h33, mul_one,
      ← exp_nsmul]; norm_num

theorem G6_not_good_at_two (hv : v.asIdeal = Ideal.span {((2 : ℤ) : NumberField.RingOfIntegers ℚ)}) :
    ¬ ((G6Q.baseChange (v.adicCompletion ℚ)).minimal (v.adicCompletionIntegers ℚ)).HasGoodReduction
      (v.adicCompletionIntegers ℚ) := by
  intro h
  have hg := h.goodReduction
  set K := v.adicCompletion ℚ
  set R := v.adicCompletionIntegers ℚ
  set W := G6Q.baseChange K
  change HeightOneSpectrum.valuation K (maximalIdeal R) ((W.exists_isMinimal R).choose • W).Δ = 1 at hg
  rw [WeierstrassCurve.variableChange_Δ, map_mul, map_pow, (G6_vals_at_two v hv).1] at hg
  set x := HeightOneSpectrum.valuation K (maximalIdeal R) (((W.exists_isMinimal R).choose.u⁻¹ : Kˣ) : K)
  apply zm_pow12_ne_exp9 x
  have e : exp (-9 : ℤ) * exp (9 : ℤ) = (1 : ℤᵐ⁰) := by rw [← exp_add]; simp
  calc x ^ 12 = x ^ 12 * (exp (-9 : ℤ) * exp (9 : ℤ)) := by rw [e, mul_one]
    _ = (x ^ 12 * exp (-9 : ℤ)) * exp (9 : ℤ) := by rw [mul_assoc]
    _ = exp (9 : ℤ) := by rw [hg, one_mul]

theorem G6_not_mult_at_two (hv : v.asIdeal = Ideal.span {((2 : ℤ) : NumberField.RingOfIntegers ℚ)}) :
    ¬ ((G6Q.baseChange (v.adicCompletion ℚ)).minimal (v.adicCompletionIntegers ℚ)).HasMultiplicativeReduction
      (v.adicCompletionIntegers ℚ) := by
  intro h
  have hm := h.multiplicativeReduction
  have hb := h.badReduction
  set K := v.adicCompletion ℚ
  set R := v.adicCompletionIntegers ℚ
  set W := G6Q.baseChange K
  obtain ⟨hΔ, hc⟩ := G6_vals_at_two v hv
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
end G6two

