
/-! /solve#2 step 8b: NOT MULTIPLICATIVE WHEN v(c₄) = exp(-2), for ANY Weierstrass curve over a ℚ-completion:
a unit c₄' = u⁻⁴c₄ would need v(u⁻¹)⁴ = exp 2, impossible (4 ∤ 2). Closes E_5 additive at 5. -/
section E5five
open IsDedekindDomain NumberField WeierstrassCurve IsLocalRing WithZero

theorem no_unit_c4_of_val_two {K : Type*} [Field K] (val : Valuation K ℤᵐ⁰) (W : WeierstrassCurve K)
    (hc : val W.c₄ = exp (-2 : ℤ)) (C : WeierstrassCurve.VariableChange K)
    (hc' : val (C • W).c₄ = 1) : False := by
  rw [WeierstrassCurve.variableChange_c₄, map_mul, map_pow, hc] at hc'
  set x := val (C.u⁻¹ : Kˣ)
  have hx0 : x ≠ 0 := by
    intro h0; rw [h0] at hc'; simp at hc'
  have hx : exp (log x) = x := WithZero.exp_log hx0
  rw [← hx, ← WithZero.exp_nsmul, ← WithZero.exp_add] at hc'
  have := WithZero.exp_injective (hc'.trans WithZero.exp_zero.symm)
  simp only [nsmul_eq_mul, smul_eq_mul] at this
  push_cast at this
  omega

variable (v : HeightOneSpectrum (NumberField.RingOfIntegers ℚ))

theorem not_mult_minimal_of_c4_two (W : WeierstrassCurve (v.adicCompletion ℚ))
    [WeierstrassCurve.IsIntegral (v.adicCompletionIntegers ℚ) W]
    (hc : HeightOneSpectrum.valuation (v.adicCompletion ℚ) (maximalIdeal (v.adicCompletionIntegers ℚ)) W.c₄
      = exp (-2 : ℤ)) :
    ¬ (W.minimal (v.adicCompletionIntegers ℚ)).HasMultiplicativeReduction (v.adicCompletionIntegers ℚ) := by
  intro h
  exact no_unit_c4_of_val_two _ W hc _ h.multiplicativeReduction

theorem E5_vals_at_five (hv : v.asIdeal = Ideal.span {((5 : ℤ) : NumberField.RingOfIntegers ℚ)})
    (h5 : HeightOneSpectrum.valuation (v.adicCompletion ℚ)
      (maximalIdeal (v.adicCompletionIntegers ℚ)) 5 = exp (-1 : ℤ)) :
    HeightOneSpectrum.valuation (v.adicCompletion ℚ)
        (maximalIdeal (v.adicCompletionIntegers ℚ)) (E5Q.baseChange (v.adicCompletion ℚ)).Δ
          = exp (-6 : ℤ) ∧
    HeightOneSpectrum.valuation (v.adicCompletion ℚ)
        (maximalIdeal (v.adicCompletionIntegers ℚ)) (E5Q.baseChange (v.adicCompletion ℚ)).c₄
          = exp (-2 : ℤ) := by
  have hu : ∀ s : ℤ, ¬ (5 : ℤ) ∣ s → HeightOneSpectrum.valuation (v.adicCompletion ℚ)
      (maximalIdeal (v.adicCompletionIntegers ℚ)) ((s : ℤ) : v.adicCompletion ℚ) = 1 := by
    intro s hs
    exact dvr_val_unit v (by
      rw [hv, Ideal.mem_span_singleton]; rintro ⟨c, hc⟩
      have := congrArg Rat.ringOfIntegersEquiv hc
      simp only [map_mul, map_intCast] at this
      exact hs ⟨_, by exact_mod_cast this⟩)
  have h64 := hu 64 (by decide)
  have h48 := hu 48 (by decide)
  simp only [WeierstrassCurve.baseChange, WeierstrassCurve.map_Δ, WeierstrassCurve.map_c₄,
    E5Q_Δ, E5Q_c₄, map_ofNat]
  constructor
  · rw [show (1000000 : v.adicCompletion ℚ) = 5 ^ 6 * ((64 : ℤ) : v.adicCompletion ℚ) by push_cast; norm_num,
      map_mul, map_pow, h5, h64, mul_one, ← WithZero.exp_nsmul]; norm_num
  · rw [show (1200 : v.adicCompletion ℚ) = 5 ^ 2 * ((48 : ℤ) : v.adicCompletion ℚ) by push_cast; norm_num,
      map_mul, map_pow, h5, h48, mul_one, ← WithZero.exp_nsmul]; norm_num
end E5five
