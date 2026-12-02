import FormalConjectures.Millennium.BSD
/-! /solve#5 TWISTS: y^2 = x^3 + 4x has NO model with good reduction at 2 (v(2) = exp(-1), v(3) = 1),
by a 2-adic valuation chain r -> s ending in v(s)^2 = exp(-1). -/
open WithZero WeierstrassCurve IsDiscreteValuationRing IsDedekindDomain

theorem zm_pow_eq (x : ℤᵐ⁰) (n : ℕ) (hn : 0 < n) (k : ℤ) (h : x ^ n = exp ((n : ℤ) * k)) :
    x = exp k := by
  rcases eq_or_ne x 0 with rfl | hx
  · rw [zero_pow hn.ne'] at h; exact absurd h.symm (WithZero.exp_ne_zero)
  · rw [← WithZero.exp_log hx, ← WithZero.exp_nsmul] at h
    rw [← WithZero.exp_log hx]
    congr 1
    have := WithZero.exp_injective h
    simp only [nsmul_eq_mul] at this
    exact Int.eq_of_mul_eq_mul_left (by exact_mod_cast hn.ne') this

theorem zm_sq_ne (x : ℤᵐ⁰) : x ^ 2 ≠ exp (-1 : ℤ) := by
  rcases eq_or_ne x 0 with rfl | hx
  · simpa using (WithZero.exp_ne_zero (a := (-1 : ℤ))).symm
  · rw [← WithZero.exp_log hx, ← WithZero.exp_nsmul]
    intro h
    have := WithZero.exp_injective h
    simp at this
    omega

theorem zm_cancel (a b : ℤ) (y : ℤᵐ⁰) (h : exp a * y ≤ exp b) : y ≤ exp (b - a) := by
  calc y = exp (-a) * (exp a * y) := by
        rw [← mul_assoc, ← WithZero.exp_add, neg_add_cancel, WithZero.exp_zero, one_mul]
    _ ≤ exp (-a) * exp b := by gcongr
    _ = exp (b - a) := by rw [← WithZero.exp_add]; congr 1; ring

theorem zm_le_of_mul (k : ℤ) (y : ℤᵐ⁰) (h : exp k * y ≤ 1) : y ≤ exp (-k) := by
  have := zm_cancel k 0 y (by rwa [WithZero.exp_zero])
  simpa using this

variable (R : Type*) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
variable {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K]

theorem Em4_no_good_model (W : WeierstrassCurve K) (ha1 : W.a₁ = 0) (ha2 : W.a₂ = 0) (ha3 : W.a₃ = 0)
    (ha4 : W.a₄ = 4) (hΔ : HeightOneSpectrum.valuation K (maximalIdeal R) W.Δ = exp (-12 : ℤ))
    (h2 : HeightOneSpectrum.valuation K (maximalIdeal R) (2 : K) = exp (-1 : ℤ))
    (h3 : HeightOneSpectrum.valuation K (maximalIdeal R) (3 : K) = 1)
    (D : VariableChange K) [IsIntegral R (D • W)] :
    HeightOneSpectrum.valuation K (maximalIdeal R) (D • W).Δ ≠ 1 := by
  set V := HeightOneSpectrum.valuation K (maximalIdeal R)
  intro hg
  set x := V ((D.u⁻¹ : Kˣ) : K)
  -- v(u⁻¹) = exp 1
  have hx : x = exp (1 : ℤ) := by
    rw [variableChange_Δ, map_mul, map_pow, hΔ] at hg
    apply zm_pow_eq x 12 (by norm_num) 1
    have e : exp (-12 : ℤ) * exp (12 : ℤ) = (1 : ℤᵐ⁰) := by rw [← WithZero.exp_add]; simp
    calc x ^ 12 = x ^ 12 * (exp (-12 : ℤ) * exp (12 : ℤ)) := by rw [e, mul_one]
      _ = (x ^ 12 * exp (-12 : ℤ)) * exp (12 : ℤ) := by rw [mul_assoc]
      _ = exp ((12 : ℕ) * (1 : ℤ)) := by rw [hg, one_mul]; norm_num
  -- integrality of the new coefficients
  have i1 : V (D • W).a₁ ≤ 1 := by rw [← integralModel_a₁_eq R (D • W)]; exact HeightOneSpectrum.valuation_le_one _ _
  have i2 : V (D • W).a₂ ≤ 1 := by rw [← integralModel_a₂_eq R (D • W)]; exact HeightOneSpectrum.valuation_le_one _ _
  have i3 : V (D • W).a₃ ≤ 1 := by rw [← integralModel_a₃_eq R (D • W)]; exact HeightOneSpectrum.valuation_le_one _ _
  have i4 : V (D • W).a₄ ≤ 1 := by rw [← integralModel_a₄_eq R (D • W)]; exact HeightOneSpectrum.valuation_le_one _ _
  have hx' : V ((D.u⁻¹ : Kˣ) : K) = exp (1 : ℤ) := hx
  have pw : ∀ (k : ℕ) (z : K), V (((D.u⁻¹ : Kˣ) : K) ^ k * z) ≤ 1 → V z ≤ exp (-(k : ℤ)) := by
    intro k z h
    rw [map_mul, map_pow, hx', ← WithZero.exp_nsmul] at h
    exact zm_le_of_mul _ _ (by simpa using h)
  have e1 : (D • W).a₁ = ((D.u⁻¹ : Kˣ) : K) ^ 1 * (2 * D.s) := by rw [variableChange_a₁, ha1]; ring
  have e2 : (D • W).a₂ = ((D.u⁻¹ : Kˣ) : K) ^ 2 * (3 * D.r - D.s ^ 2) := by
    rw [variableChange_a₂, ha1, ha2]; ring
  have e3 : (D • W).a₃ = ((D.u⁻¹ : Kˣ) : K) ^ 3 * (2 * D.t) := by rw [variableChange_a₃, ha1, ha3]; ring
  have e4 : (D • W).a₄ = ((D.u⁻¹ : Kˣ) : K) ^ 4 * (4 + 3 * D.r ^ 2 - 2 * D.s * D.t) := by
    rw [variableChange_a₄, ha1, ha2, ha3, ha4]; ring
  have b1 := pw 1 _ (e1 ▸ i1)
  have hA : V (3 * D.r - D.s ^ 2) ≤ exp (-2 : ℤ) := by simpa using pw 2 _ (e2 ▸ i2)
  have b3 := pw 3 _ (e3 ▸ i3)
  have hB : V (4 + 3 * D.r ^ 2 - 2 * D.s * D.t) ≤ exp (-4 : ℤ) := by simpa using pw 4 _ (e4 ▸ i4)
  rw [map_mul, h2] at b1 b3
  have hs : V D.s ≤ 1 := by simpa using zm_cancel (-1) (-1) _ (by simpa using b1)
  have ht : V D.t ≤ exp (-2 : ℤ) := by simpa using zm_cancel (-1) (-3) _ (by simpa using b3)
  -- v(2st) ≤ exp(-3)
  have h2st : V (2 * D.s * D.t) ≤ exp (-3 : ℤ) := by
    rw [map_mul, map_mul, h2]
    calc exp (-1 : ℤ) * V D.s * V D.t ≤ exp (-1 : ℤ) * 1 * exp (-2 : ℤ) := by gcongr
      _ = exp (-3 : ℤ) := by rw [mul_one, ← WithZero.exp_add]; norm_num
  -- v(4 + 3r²) ≤ exp(-3)
  have h43 : V (4 + 3 * D.r ^ 2) ≤ exp (-3 : ℤ) := by
    have : 4 + 3 * D.r ^ 2 = (4 + 3 * D.r ^ 2 - 2 * D.s * D.t) + 2 * D.s * D.t := by ring
    rw [this]
    refine (Valuation.map_add _ _ _).trans (max_le ?_ h2st)
    exact hB.trans (WithZero.exp_le_exp.2 (by norm_num))
  have h4 : V (4 : K) = exp (-2 : ℤ) := by
    rw [show (4 : K) = 2 ^ 2 by norm_num, map_pow, h2, ← WithZero.exp_nsmul]; norm_num
  -- v(3r²) = exp(-2), so v(r) = exp(-1)
  have h3r2 : V (3 * D.r ^ 2) = exp (-2 : ℤ) := by
    have hlt : V (4 + 3 * D.r ^ 2) < V (-4 : K) := by
      rw [Valuation.map_neg, h4]; exact h43.trans_lt (WithZero.exp_lt_exp.2 (by norm_num))
    have := Valuation.map_add_eq_of_lt_left V hlt
    rw [show (-4 : K) + (4 + 3 * D.r ^ 2) = 3 * D.r ^ 2 by ring, Valuation.map_neg, h4] at this
    exact this
  have hr : V D.r = exp (-1 : ℤ) := by
    rw [map_mul, h3, one_mul, map_pow] at h3r2
    exact zm_pow_eq _ 2 (by norm_num) (-1) (by rw [h3r2]; norm_num)
  -- v(3r) = exp(-1) > v(3r - s²), so v(s²) = exp(-1): impossible
  have h3r : V (3 * D.r) = exp (-1 : ℤ) := by rw [map_mul, h3, one_mul, hr]
  have hlt : V (-(3 * D.r - D.s ^ 2)) < V (3 * D.r) := by
    rw [Valuation.map_neg, h3r]; exact hA.trans_lt (WithZero.exp_lt_exp.2 (by norm_num))
  have := Valuation.map_add_eq_of_lt_left V hlt
  rw [show 3 * D.r + -(3 * D.r - D.s ^ 2) = D.s ^ 2 by ring, h3r, map_pow] at this
  exact zm_sq_ne _ this

#print axioms Em4_no_good_model
