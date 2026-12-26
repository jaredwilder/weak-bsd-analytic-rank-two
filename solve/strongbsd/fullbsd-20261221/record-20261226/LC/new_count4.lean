/-- LC24: three real roots, with the value of the quadratic factor at the root e recorded:
Ψ₂Sq(x) = 4 (x - e)(x - e1)(x - e2), e1 < e2, and (e - e1)(e - e2) = the quadratic factor at e. -/
theorem cubic_three_roots_at (W : WeierstrassCurve ℝ) (e : ℝ) (he : Polynomial.eval e W.Ψ₂Sq = 0)
    (hD : 0 < (e + W.b₂ / 4) ^ 2 - 4 * (e ^ 2 + W.b₂ * e / 4 + W.b₄ / 2)) :
    ∃ e1 e2 : ℝ, e1 < e2 ∧ (∀ x : ℝ, Polynomial.eval x W.Ψ₂Sq = 4 * (x - e) * (x - e1) * (x - e2)) ∧
      (e - e1) * (e - e2) = e ^ 2 + (e + W.b₂ / 4) * e + (e ^ 2 + W.b₂ * e / 4 + W.b₄ / 2) := by
  have hs : √((e + W.b₂ / 4) ^ 2 - 4 * (e ^ 2 + W.b₂ * e / 4 + W.b₄ / 2)) *
      √((e + W.b₂ / 4) ^ 2 - 4 * (e ^ 2 + W.b₂ * e / 4 + W.b₄ / 2)) =
      (e + W.b₂ / 4) ^ 2 - 4 * (e ^ 2 + W.b₂ * e / 4 + W.b₄ / 2) := Real.mul_self_sqrt hD.le
  have hpos := Real.sqrt_pos.mpr hD
  refine ⟨(-(e + W.b₂ / 4) - √((e + W.b₂ / 4) ^ 2 - 4 * (e ^ 2 + W.b₂ * e / 4 + W.b₄ / 2))) / 2,
    (-(e + W.b₂ / 4) + √((e + W.b₂ / 4) ^ 2 - 4 * (e ^ 2 + W.b₂ * e / 4 + W.b₄ / 2))) / 2,
    by linarith, fun x => ?_, ?_⟩
  · rw [cubic_factor W e he x]
    linear_combination (x - e) * hs
  · linear_combination (-1 / 4 : ℝ) * hs

/-- LC24: the bounded oval has the same period integral as the unbounded tail. For the cubic
4 (x - e0)(x - e1)(x - e2) with e1 < e2 < e0, translation by the 2-torsion point (e1, 0),
y ↦ e1 + (e0 - e1)(e2 - e1)/(y - e1), carries (e0, ∞) onto (e1, e2) and preserves dx/√Ψ₂Sq. -/
theorem oval_eq_tail (W : WeierstrassCurve ℝ) (e0 e1 e2 : ℝ) (h12 : e1 < e2) (h20 : e2 < e0)
    (hfac : ∀ x : ℝ, Polynomial.eval x W.Ψ₂Sq = 4 * (x - e0) * (x - e1) * (x - e2)) :
    (∫ x in Set.Ioo e1 e2, W.realPeriodIntegrand x) = ∫ y in Set.Ioi e0, W.realPeriodIntegrand y := by
  have hK : 0 < (e0 - e1) * (e2 - e1) := mul_pos (by linarith) (by linarith)
  have hK' := hK.ne'
  have himg : (fun y : ℝ => e1 + (e0 - e1) * (e2 - e1) / (y - e1)) '' Set.Ioi e0 = Set.Ioo e1 e2 := by
    ext x
    simp only [Set.mem_image, Set.mem_Ioi, Set.mem_Ioo]
    constructor
    · rintro ⟨y, hy, rfl⟩
      have hd : 0 < y - e1 := by linarith
      have h1 : 0 < (e0 - e1) * (e2 - e1) / (y - e1) := div_pos hK hd
      have h2 : (e0 - e1) * (e2 - e1) / (y - e1) < e2 - e1 := by
        rw [div_lt_iff₀ hd]
        nlinarith [mul_pos (sub_pos.mpr h12) (sub_pos.mpr hy)]
      exact ⟨by linarith, by linarith⟩
    · rintro ⟨hx1, hx2⟩
      have hd : 0 < x - e1 := by linarith
      have hd' := hd.ne'
      have h1 : e0 - e1 < (e0 - e1) * (e2 - e1) / (x - e1) := by
        rw [lt_div_iff₀ hd]
        nlinarith [mul_pos (sub_pos.mpr (h12.trans h20)) (sub_pos.mpr hx2)]
      have h2 : (e0 - e1) * (e2 - e1) / ((e0 - e1) * (e2 - e1) / (x - e1)) = x - e1 := by
        rw [div_div_eq_mul_div, mul_div_cancel_left₀ _ hK']
      refine ⟨e1 + (e0 - e1) * (e2 - e1) / (x - e1), by linarith, ?_⟩
      have h3 : e1 + (e0 - e1) * (e2 - e1) / (x - e1) - e1 = (e0 - e1) * (e2 - e1) / (x - e1) := by ring
      rw [h3, h2]
      ring
  have hder : ∀ y ∈ Set.Ioi e0, HasDerivWithinAt (fun y : ℝ => e1 + (e0 - e1) * (e2 - e1) / (y - e1))
      (-((e0 - e1) * (e2 - e1) / (y - e1) ^ 2)) (Set.Ioi e0) y := by
    intro y hy
    have hy0 : e0 < y := hy
    have hd : y - e1 ≠ 0 := by intro h; linarith
    have h1 : HasDerivAt (fun y : ℝ => y - e1) 1 y := (hasDerivAt_id y).sub_const e1
    have h3 := ((h1.inv hd).const_mul ((e0 - e1) * (e2 - e1))).const_add e1
    have hfun : (fun y : ℝ => e1 + (e0 - e1) * (e2 - e1) / (y - e1)) =
        fun y : ℝ => e1 + (e0 - e1) * (e2 - e1) * (y - e1)⁻¹ := by
      funext y
      rw [div_eq_mul_inv]
    rw [hfun]
    exact (h3.congr_deriv (by ring)).hasDerivWithinAt
  have hinj : Set.InjOn (fun y : ℝ => e1 + (e0 - e1) * (e2 - e1) / (y - e1)) (Set.Ioi e0) := by
    intro y hy z hz h
    have hy0 : e0 < y := hy
    have hz0 : e0 < z := hz
    have hy' : y - e1 ≠ 0 := by intro h; linarith
    have hz' : z - e1 ≠ 0 := by intro h; linarith
    have h' : e1 + (e0 - e1) * (e2 - e1) / (y - e1) = e1 + (e0 - e1) * (e2 - e1) / (z - e1) := h
    have h1 : (e0 - e1) * (e2 - e1) / (y - e1) = (e0 - e1) * (e2 - e1) / (z - e1) := by linarith
    rw [div_eq_div_iff hy' hz'] at h1
    have h2 : (e0 - e1) * (e2 - e1) * ((z - e1) - (y - e1)) = 0 := by linear_combination h1
    rcases mul_eq_zero.mp h2 with h3 | h3
    · exact absurd h3 hK'
    · linarith
  rw [← himg, MeasureTheory.integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi hder hinj]
  refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioi (fun y hy => ?_)
  have hy0 : e0 < y := hy
  have hd : 0 < y - e1 := by linarith
  have hpsi : 0 < Polynomial.eval y W.Ψ₂Sq := by
    rw [hfac y]
    exact mul_pos (mul_pos (mul_pos (by norm_num) (by linarith)) hd) (by linarith)
  have hTpos : 0 < (e0 - e1) * (e2 - e1) / (y - e1) ^ 2 := div_pos hK (pow_pos hd 2)
  have hkey : Polynomial.eval (e1 + (e0 - e1) * (e2 - e1) / (y - e1)) W.Ψ₂Sq =
      Polynomial.eval y W.Ψ₂Sq * ((e0 - e1) * (e2 - e1) / (y - e1) ^ 2) ^ 2 := by
    rw [hfac, hfac y]
    exact two_torsion_translate e0 e1 e2 y (by intro h; linarith)
  show |(-((e0 - e1) * (e2 - e1) / (y - e1) ^ 2))| • W.realPeriodIntegrand (e1 + (e0 - e1) * (e2 - e1) / (y - e1)) =
    W.realPeriodIntegrand y
  unfold WeierstrassCurve.realPeriodIntegrand
  rw [hkey, Real.sqrt_mul hpsi.le, Real.sqrt_sq hTpos.le, abs_neg, abs_of_pos hTpos, smul_eq_mul, mul_inv,
    mul_left_comm, mul_inv_cancel₀ hTpos.ne', mul_one]

/-- LC24: three real roots. Below the largest root e0 the period integral is exactly the tail: the integrand
vanishes off the bounded oval (e1, e2), and the oval equals the tail. -/
theorem below_eq_tail (W : WeierstrassCurve ℝ) (e0 : ℝ) (he : Polynomial.eval e0 W.Ψ₂Sq = 0)
    (hpos : ∀ x : ℝ, e0 < x → 0 < Polynomial.eval x W.Ψ₂Sq) (hΔ : W.Δ ≠ 0)
    (hD : 0 < (e0 + W.b₂ / 4) ^ 2 - 4 * (e0 ^ 2 + W.b₂ * e0 / 4 + W.b₄ / 2)) :
    (∫ x in Set.Iic e0, W.realPeriodIntegrand x) = ∫ y in Set.Ioi e0, W.realPeriodIntegrand y := by
  obtain ⟨e1, e2, h12, hfac, hQ⟩ := cubic_three_roots_at W e0 he hD
  have hQ0 : e0 ^ 2 + (e0 + W.b₂ / 4) * e0 + (e0 ^ 2 + W.b₂ * e0 / 4 + W.b₄ / 2) ≠ 0 := by
    intro h
    apply hΔ
    rw [delta_factor W e0 he, h]
    ring
  have h2ne : e2 ≠ e0 := by
    intro h
    apply hQ0
    rw [← hQ, h]
    ring
  have h20 : e2 < e0 := by
    rcases lt_or_gt_of_ne h2ne with h | h
    · exact h
    · exfalso
      have h0 : Polynomial.eval e2 W.Ψ₂Sq = 0 := by
        rw [hfac e2]
        ring
      linarith [hpos e2 h]
  rw [← oval_eq_tail W e0 e1 e2 h12 h20 hfac]
  refine MeasureTheory.setIntegral_eq_of_subset_of_forall_diff_eq_zero measurableSet_Iic
    (fun x hx => le_of_lt (lt_trans hx.2 h20)) (fun x hx => ?_)
  have hx0 : x ≤ e0 := hx.1
  have hxn : ¬ (e1 < x ∧ x < e2) := hx.2
  have hle : Polynomial.eval x W.Ψ₂Sq ≤ 0 := by
    rw [hfac x]
    by_cases h1 : x ≤ e1
    · have ha : 0 ≤ (x - e0) * (x - e1) := mul_nonneg_of_nonpos_of_nonpos (by linarith) (by linarith)
      have hb : 0 ≤ -(x - e2) := by linarith
      nlinarith [mul_nonneg ha hb]
    · have h1' : e1 < x := not_le.mp h1
      have h2 : e2 ≤ x := by
        by_contra hc
        exact hxn ⟨h1', not_le.mp hc⟩
      have ha : 0 ≤ -(x - e0) * (x - e1) := mul_nonneg (by linarith) (by linarith)
      have hb : 0 ≤ x - e2 := by linarith
      nlinarith [mul_nonneg ha hb]
  unfold WeierstrassCurve.realPeriodIntegrand
  rw [Real.sqrt_eq_zero'.mpr hle, inv_zero]

/-- LC24: THE COUNT. For a real Weierstrass curve with Δ ≠ 0 whose 2-torsion cubic has largest real root e0,
the period integral below e0 is 0 (one real root) or equals the tail above e0 (three real roots). -/
theorem below_zero_or_tail (W : WeierstrassCurve ℝ) (e0 : ℝ) (he : Polynomial.eval e0 W.Ψ₂Sq = 0)
    (hpos : ∀ x : ℝ, e0 < x → 0 < Polynomial.eval x W.Ψ₂Sq) (hΔ : W.Δ ≠ 0) :
    (∫ x in Set.Iic e0, W.realPeriodIntegrand x) = 0 ∨
      (∫ x in Set.Iic e0, W.realPeriodIntegrand x) = ∫ y in Set.Ioi e0, W.realPeriodIntegrand y := by
  rcases lt_trichotomy ((e0 + W.b₂ / 4) ^ 2 - 4 * (e0 ^ 2 + W.b₂ * e0 / 4 + W.b₄ / 2)) 0 with h | h | h
  · exact Or.inl (rest_zero_of_nonpos W e0 (fun x hx => psi_nonpos_below W e0 he h x hx))
  · exfalso
    apply hΔ
    rw [delta_factor W e0 he, h]
    ring
  · exact Or.inr (below_eq_tail W e0 he hpos hΔ h)

/-- LC25: LATTICE COMPARISON GIVES THE ANCHOR. If a nonzero rational multiple of z lies in a lattice that is
stable under complex conjugation and whose real points are ℤ·a, then Re z is a rational multiple of a. -/
theorem re_rat_of_lattice (L : PeriodPair)
    (hL : ∀ z : ℂ, (starRingEnd ℂ) z ∈ L.lattice ↔ z ∈ L.lattice)
    (a : ℝ) (hcyc : ∀ x : ℝ, (x : ℂ) ∈ L.lattice ↔ ∃ n : ℤ, x = n * a)
    (z : ℂ) (c : ℚ) (hc : c ≠ 0) (hz : (c : ℂ) * z ∈ L.lattice) :
    ∃ q : ℚ, z.re = (q : ℝ) * a := by
  have h1 : (starRingEnd ℂ) ((c : ℂ) * z) ∈ L.lattice := (hL _).mpr hz
  have hre : ((c : ℂ) * z).re = (c : ℝ) * z.re := by
    simp [Complex.mul_re]
  have e : (c : ℂ) * z + (starRingEnd ℂ) ((c : ℂ) * z) = ((2 * ((c : ℝ) * z.re) : ℝ) : ℂ) := by
    rw [Complex.add_conj, hre]
  have h2 : ((2 * ((c : ℝ) * z.re) : ℝ) : ℂ) ∈ L.lattice := by
    rw [← e]
    exact L.lattice.add_mem hz h1
  obtain ⟨n, hn⟩ := (hcyc _).mp h2
  have hc' : (c : ℝ) ≠ 0 := by exact_mod_cast hc
  have h3 : z.re = (n : ℝ) / (2 * (c : ℝ)) * a := by
    rw [div_mul_eq_mul_div, eq_div_iff (mul_ne_zero two_ne_zero hc')]
    linear_combination hn
  exact ⟨n / (2 * c), by push_cast; exact h3⟩
