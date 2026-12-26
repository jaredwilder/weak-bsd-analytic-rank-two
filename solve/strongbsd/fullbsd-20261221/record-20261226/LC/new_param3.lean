/-- LC28: ONE POINT IS ENOUGH. If the curve point with parameter c·F(t0) is unchanged by the loop δ at a single t0
(same ℘ and same ℘', both parameters off the lattice), then c·symbol(δ) is a lattice point. -/
theorem lattice_of_point_invariance (f : OAI.NumberTheory.Transcendence.MixedTate.Modular.Newform)
    (hinv : OAI.NumberTheory.Transcendence.MixedTate.Modular.InvAt (2 : ℤ) (CongruenceSubgroup.Gamma0 f.level)
      (f : UpperHalfPlane → ℂ))
    (L : PeriodPair) (c : ℚ) (δ : Matrix.SpecialLinearGroup (Fin 2) ℤ)
    (hδ : δ ∈ CongruenceSubgroup.Gamma0 f.level) (t0 : UpperHalfPlane)
    (h0 : (c : ℂ) * OAI.NumberTheory.Transcendence.MixedTate.Modular.ePrimitive (f : UpperHalfPlane → ℂ) t0 ∉ L.lattice)
    (h1 : (c : ℂ) * OAI.NumberTheory.Transcendence.MixedTate.Modular.ePrimitive (f : UpperHalfPlane → ℂ) (δ • t0) ∉ L.lattice)
    (e : L.weierstrassP ((c : ℂ) * OAI.NumberTheory.Transcendence.MixedTate.Modular.ePrimitive (f : UpperHalfPlane → ℂ) (δ • t0)) =
      L.weierstrassP ((c : ℂ) * OAI.NumberTheory.Transcendence.MixedTate.Modular.ePrimitive (f : UpperHalfPlane → ℂ) t0))
    (d : L.derivWeierstrassP ((c : ℂ) * OAI.NumberTheory.Transcendence.MixedTate.Modular.ePrimitive (f : UpperHalfPlane → ℂ) (δ • t0)) =
      L.derivWeierstrassP ((c : ℂ) * OAI.NumberTheory.Transcendence.MixedTate.Modular.ePrimitive (f : UpperHalfPlane → ℂ) t0)) :
    (c : ℂ) * OAI.NumberTheory.Transcendence.MixedTate.Modular.symbol δ (f : UpperHalfPlane → ℂ) ∈ L.lattice := by
  have hgl : OAI.NumberTheory.Transcendence.MixedTate.Modular.Global (2 : ℤ) (f : UpperHalfPlane → ℂ) :=
    OAI.NumberTheory.Transcendence.MixedTate.Modular.Newform.global f
  have hp := hgl.period hinv hδ t0
  have h := OAI.NumberTheory.Transcendence.MixedTate.Elliptic.cubic_inj h1 h0 e d
  rw [hp] at h
  have e2 : (c : ℂ) * (OAI.NumberTheory.Transcendence.MixedTate.Modular.ePrimitive (f : UpperHalfPlane → ℂ) t0 +
      OAI.NumberTheory.Transcendence.MixedTate.Modular.symbol δ (f : UpperHalfPlane → ℂ)) -
      (c : ℂ) * OAI.NumberTheory.Transcendence.MixedTate.Modular.ePrimitive (f : UpperHalfPlane → ℂ) t0 =
      (c : ℂ) * OAI.NumberTheory.Transcendence.MixedTate.Modular.symbol δ (f : UpperHalfPlane → ℂ) := by ring
  rwa [e2] at h

/-- LC28: THE x-COORDINATE ALONE AT TWO POINTS. ℘ x = ℘ y only says x ≡ ±y. If the x-coordinate ℘(c·F) is unchanged
by δ at two points t0, t1 whose parameters differ by more than a half-lattice point (2c(F t0 − F t1) ∉ lattice),
the minus sign cannot hold at both, so c·symbol(δ) is a lattice point. -/
theorem lattice_of_two_x (f : OAI.NumberTheory.Transcendence.MixedTate.Modular.Newform)
    (hinv : OAI.NumberTheory.Transcendence.MixedTate.Modular.InvAt (2 : ℤ) (CongruenceSubgroup.Gamma0 f.level)
      (f : UpperHalfPlane → ℂ))
    (L : PeriodPair) (c : ℚ) (δ : Matrix.SpecialLinearGroup (Fin 2) ℤ)
    (hδ : δ ∈ CongruenceSubgroup.Gamma0 f.level) (t0 t1 : UpperHalfPlane)
    (a0 : (c : ℂ) * OAI.NumberTheory.Transcendence.MixedTate.Modular.ePrimitive (f : UpperHalfPlane → ℂ) t0 ∉ L.lattice)
    (b0 : (c : ℂ) * OAI.NumberTheory.Transcendence.MixedTate.Modular.ePrimitive (f : UpperHalfPlane → ℂ) (δ • t0) ∉ L.lattice)
    (a1 : (c : ℂ) * OAI.NumberTheory.Transcendence.MixedTate.Modular.ePrimitive (f : UpperHalfPlane → ℂ) t1 ∉ L.lattice)
    (b1 : (c : ℂ) * OAI.NumberTheory.Transcendence.MixedTate.Modular.ePrimitive (f : UpperHalfPlane → ℂ) (δ • t1) ∉ L.lattice)
    (hsep : 2 * (c : ℂ) * (OAI.NumberTheory.Transcendence.MixedTate.Modular.ePrimitive (f : UpperHalfPlane → ℂ) t0 -
      OAI.NumberTheory.Transcendence.MixedTate.Modular.ePrimitive (f : UpperHalfPlane → ℂ) t1) ∉ L.lattice)
    (e0 : L.weierstrassP ((c : ℂ) * OAI.NumberTheory.Transcendence.MixedTate.Modular.ePrimitive (f : UpperHalfPlane → ℂ) (δ • t0)) =
      L.weierstrassP ((c : ℂ) * OAI.NumberTheory.Transcendence.MixedTate.Modular.ePrimitive (f : UpperHalfPlane → ℂ) t0))
    (e1 : L.weierstrassP ((c : ℂ) * OAI.NumberTheory.Transcendence.MixedTate.Modular.ePrimitive (f : UpperHalfPlane → ℂ) (δ • t1)) =
      L.weierstrassP ((c : ℂ) * OAI.NumberTheory.Transcendence.MixedTate.Modular.ePrimitive (f : UpperHalfPlane → ℂ) t1)) :
    (c : ℂ) * OAI.NumberTheory.Transcendence.MixedTate.Modular.symbol δ (f : UpperHalfPlane → ℂ) ∈ L.lattice := by
  have hgl : OAI.NumberTheory.Transcendence.MixedTate.Modular.Global (2 : ℤ) (f : UpperHalfPlane → ℂ) :=
    OAI.NumberTheory.Transcendence.MixedTate.Modular.Newform.global f
  have p0 := hgl.period hinv hδ t0
  have p1 := hgl.period hinv hδ t1
  rcases (OAI.NumberTheory.Transcendence.MixedTate.Elliptic.X_eq_iff b0 a0).mp e0 with h | h
  · rw [p0] at h
    have e2 : (c : ℂ) * (OAI.NumberTheory.Transcendence.MixedTate.Modular.ePrimitive (f : UpperHalfPlane → ℂ) t0 +
        OAI.NumberTheory.Transcendence.MixedTate.Modular.symbol δ (f : UpperHalfPlane → ℂ)) -
        (c : ℂ) * OAI.NumberTheory.Transcendence.MixedTate.Modular.ePrimitive (f : UpperHalfPlane → ℂ) t0 =
        (c : ℂ) * OAI.NumberTheory.Transcendence.MixedTate.Modular.symbol δ (f : UpperHalfPlane → ℂ) := by ring
    rwa [e2] at h
  · rcases (OAI.NumberTheory.Transcendence.MixedTate.Elliptic.X_eq_iff b1 a1).mp e1 with h' | h'
    · rw [p1] at h'
      have e2 : (c : ℂ) * (OAI.NumberTheory.Transcendence.MixedTate.Modular.ePrimitive (f : UpperHalfPlane → ℂ) t1 +
          OAI.NumberTheory.Transcendence.MixedTate.Modular.symbol δ (f : UpperHalfPlane → ℂ)) -
          (c : ℂ) * OAI.NumberTheory.Transcendence.MixedTate.Modular.ePrimitive (f : UpperHalfPlane → ℂ) t1 =
          (c : ℂ) * OAI.NumberTheory.Transcendence.MixedTate.Modular.symbol δ (f : UpperHalfPlane → ℂ) := by ring
      rwa [e2] at h'
    · exfalso
      apply hsep
      rw [p0] at h
      rw [p1] at h'
      have hsub := L.lattice.sub_mem h h'
      have e2 : (c : ℂ) * (OAI.NumberTheory.Transcendence.MixedTate.Modular.ePrimitive (f : UpperHalfPlane → ℂ) t0 +
          OAI.NumberTheory.Transcendence.MixedTate.Modular.symbol δ (f : UpperHalfPlane → ℂ)) +
          (c : ℂ) * OAI.NumberTheory.Transcendence.MixedTate.Modular.ePrimitive (f : UpperHalfPlane → ℂ) t0 -
          ((c : ℂ) * (OAI.NumberTheory.Transcendence.MixedTate.Modular.ePrimitive (f : UpperHalfPlane → ℂ) t1 +
          OAI.NumberTheory.Transcendence.MixedTate.Modular.symbol δ (f : UpperHalfPlane → ℂ)) +
          (c : ℂ) * OAI.NumberTheory.Transcendence.MixedTate.Modular.ePrimitive (f : UpperHalfPlane → ℂ) t1) =
          2 * (c : ℂ) * (OAI.NumberTheory.Transcendence.MixedTate.Modular.ePrimitive (f : UpperHalfPlane → ℂ) t0 -
          OAI.NumberTheory.Transcendence.MixedTate.Modular.ePrimitive (f : UpperHalfPlane → ℂ) t1) := by ring
      rwa [e2] at hsub

/-- LC28: A REAL LATTICE POINT IS ENOUGH. If 2c·r is a (real) lattice point of a lattice whose real points are
ℤ·a, with c a nonzero rational, then r is a rational multiple of a. -/
theorem re_rat_of_real_point (L : PeriodPair) (a : ℝ)
    (hcyc : ∀ x : ℝ, (x : ℂ) ∈ L.lattice ↔ ∃ n : ℤ, x = n * a)
    (r : ℝ) (c : ℚ) (hc : c ≠ 0) (h : ((2 * (c : ℝ) * r : ℝ) : ℂ) ∈ L.lattice) :
    ∃ q : ℚ, r = (q : ℝ) * a := by
  obtain ⟨n, hn⟩ := (hcyc _).mp h
  have hc' : (c : ℝ) ≠ 0 := by exact_mod_cast hc
  have h3 : r = (n : ℝ) / (2 * (c : ℝ)) * a := by
    rw [div_mul_eq_mul_div, eq_div_iff (mul_ne_zero two_ne_zero hc')]
    linear_combination hn
  exact ⟨n / (2 * c), by push_cast; exact h3⟩

/-- LC28: A PERIOD OF ℘' LIES IN THE LATTICE: z³℘'(z) → −2 at the pole, z³℘'(z + w) → 0 off the lattice. -/
theorem period_of_frequently_deriv (L : PeriodPair) (w : ℂ)
    (h : Filter.Frequently (fun z : ℂ => L.derivWeierstrassP (z + w) = L.derivWeierstrassP z)
      (nhdsWithin (0 : ℂ) {0}ᶜ)) :
    w ∈ L.lattice := by
  by_contra hw
  have hA : AnalyticAt ℂ (L.derivWeierstrassPExcept 0) 0 := PeriodPair.analyticAt_derivWeierstrassPExcept _ 0
  have hB : AnalyticAt ℂ L.derivWeierstrassP w := OAI.NumberTheory.Transcendence.MixedTate.Elliptic.ana_Y hw
  have hp : Filter.Tendsto (fun z : ℂ => z ^ 3) (nhds 0) (nhds ((0 : ℂ) ^ 3)) := (continuous_pow 3).tendsto 0
  have hE : Filter.Tendsto (L.derivWeierstrassPExcept 0) (nhds 0) (nhds (L.derivWeierstrassPExcept 0 0)) :=
    hA.continuousAt.tendsto
  have h1 : Filter.Tendsto (fun z : ℂ => z ^ 3 * L.derivWeierstrassP z) (nhdsWithin (0 : ℂ) {0}ᶜ) (nhds (-2)) := by
    have ht0 : Filter.Tendsto (fun z : ℂ => z ^ 3 * L.derivWeierstrassPExcept 0 z - 2) (nhds 0)
        (nhds ((0 : ℂ) ^ 3 * L.derivWeierstrassPExcept 0 0 - 2)) := (hp.mul hE).sub_const 2
    have e : (0 : ℂ) ^ 3 * L.derivWeierstrassPExcept 0 0 - 2 = -2 := by simp
    rw [e] at ht0
    refine (ht0.mono_left nhdsWithin_le_nhds).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with z hz
    have hz' : z ≠ 0 := by simpa using hz
    rw [OAI.NumberTheory.Transcendence.MixedTate.Elliptic.expand_Y, mul_sub, ← mul_div_assoc,
      mul_div_cancel_left₀ _ (pow_ne_zero 3 hz')]
  have h2 : Filter.Tendsto (fun z : ℂ => z ^ 3 * L.derivWeierstrassP (z + w)) (nhdsWithin (0 : ℂ) {0}ᶜ) (nhds 0) := by
    have hadd : Filter.Tendsto (fun z : ℂ => z + w) (nhds 0) (nhds w) := by
      have h0 : Filter.Tendsto (fun z : ℂ => z + w) (nhds 0) (nhds (0 + w)) :=
        (continuous_id.add continuous_const).tendsto 0
      rw [zero_add] at h0
      exact h0
    have hcw : Filter.Tendsto (fun z : ℂ => L.derivWeierstrassP (z + w)) (nhds 0) (nhds (L.derivWeierstrassP w)) :=
      hB.continuousAt.tendsto.comp hadd
    have ht0 : Filter.Tendsto (fun z : ℂ => z ^ 3 * L.derivWeierstrassP (z + w)) (nhds 0)
        (nhds ((0 : ℂ) ^ 3 * L.derivWeierstrassP w)) := hp.mul hcw
    have e : (0 : ℂ) ^ 3 * L.derivWeierstrassP w = 0 := by simp
    rw [e] at ht0
    exact ht0.mono_left nhdsWithin_le_nhds
  have h3 : Filter.Tendsto (fun z : ℂ => z ^ 3 * L.derivWeierstrassP z - z ^ 3 * L.derivWeierstrassP (z + w))
      (nhdsWithin (0 : ℂ) {0}ᶜ) (nhds (-2 - 0)) := h1.sub h2
  have h4 : Filter.Eventually (fun z : ℂ => z ^ 3 * L.derivWeierstrassP z - z ^ 3 * L.derivWeierstrassP (z + w) ≠ 0)
      (nhdsWithin (0 : ℂ) {0}ᶜ) := h3.eventually_ne (by norm_num)
  exact h (h4.mono (fun z hz heq => hz (by rw [heq, sub_self])))

/-- LC28: LATTICE COMPARISON FROM THE y-COORDINATE ALONE. If ℘'(c·F) is unchanged by one Γ0 loop δ on the upper
half-plane, then c·symbol(δ) is a lattice point. -/
theorem lattice_of_y_invariance (f : OAI.NumberTheory.Transcendence.MixedTate.Modular.Newform)
    (hinv : OAI.NumberTheory.Transcendence.MixedTate.Modular.InvAt (2 : ℤ) (CongruenceSubgroup.Gamma0 f.level)
      (f : UpperHalfPlane → ℂ))
    (L : PeriodPair) (c : ℚ) (hc : c ≠ 0) (δ : Matrix.SpecialLinearGroup (Fin 2) ℤ)
    (hδ : δ ∈ CongruenceSubgroup.Gamma0 f.level)
    (h : ∀ t : UpperHalfPlane,
      L.derivWeierstrassP ((c : ℂ) * OAI.NumberTheory.Transcendence.MixedTate.Modular.ePrimitive (f : UpperHalfPlane → ℂ) (δ • t)) =
      L.derivWeierstrassP ((c : ℂ) * OAI.NumberTheory.Transcendence.MixedTate.Modular.ePrimitive (f : UpperHalfPlane → ℂ) t)) :
    (c : ℂ) * OAI.NumberTheory.Transcendence.MixedTate.Modular.symbol δ (f : UpperHalfPlane → ℂ) ∈ L.lattice := by
  have hgl : OAI.NumberTheory.Transcendence.MixedTate.Modular.Global (2 : ℤ) (f : UpperHalfPlane → ℂ) :=
    OAI.NumberTheory.Transcendence.MixedTate.Modular.Newform.global f
  apply period_of_frequently_deriv L
  rw [frequently_nhdsWithin_iff]
  have hF : Filter.Tendsto (fun t : UpperHalfPlane =>
      (c : ℂ) * OAI.NumberTheory.Transcendence.MixedTate.Modular.ePrimitive (f : UpperHalfPlane → ℂ) t)
      UpperHalfPlane.atImInfty (nhds 0) := by
    have h0 : Filter.Tendsto (fun t : UpperHalfPlane =>
        (c : ℂ) * OAI.NumberTheory.Transcendence.MixedTate.Modular.ePrimitive (f : UpperHalfPlane → ℂ) t)
        UpperHalfPlane.atImInfty (nhds ((c : ℂ) * 0)) := hgl.primitive.infinity.const_mul (c : ℂ)
    rw [mul_zero] at h0
    exact h0
  refine hF.frequently (p := fun z : ℂ =>
    L.derivWeierstrassP (z + (c : ℂ) * OAI.NumberTheory.Transcendence.MixedTate.Modular.symbol δ (f : UpperHalfPlane → ℂ)) =
      L.derivWeierstrassP z ∧ z ∈ ({0}ᶜ : Set ℂ)) ?_
  refine (primitive_frequently_ne_zero f).mono (fun t ht =>
    ⟨?_, Set.mem_compl_singleton_iff.mpr (mul_ne_zero (Rat.cast_ne_zero.mpr hc) ht)⟩)
  show L.derivWeierstrassP ((c : ℂ) * OAI.NumberTheory.Transcendence.MixedTate.Modular.ePrimitive (f : UpperHalfPlane → ℂ) t +
      (c : ℂ) * OAI.NumberTheory.Transcendence.MixedTate.Modular.symbol δ (f : UpperHalfPlane → ℂ)) =
    L.derivWeierstrassP ((c : ℂ) * OAI.NumberTheory.Transcendence.MixedTate.Modular.ePrimitive (f : UpperHalfPlane → ℂ) t)
  rw [← mul_add, ← hgl.period hinv hδ t]
  exact h t

/-- LC28: x-invariance only NEAR THE CUSP is enough (eventually along Im t → ∞). -/
theorem lattice_of_x_invariance_eventually (f : OAI.NumberTheory.Transcendence.MixedTate.Modular.Newform)
    (hinv : OAI.NumberTheory.Transcendence.MixedTate.Modular.InvAt (2 : ℤ) (CongruenceSubgroup.Gamma0 f.level)
      (f : UpperHalfPlane → ℂ))
    (L : PeriodPair) (c : ℚ) (hc : c ≠ 0) (δ : Matrix.SpecialLinearGroup (Fin 2) ℤ)
    (hδ : δ ∈ CongruenceSubgroup.Gamma0 f.level)
    (h : Filter.Eventually (fun t : UpperHalfPlane =>
      L.weierstrassP ((c : ℂ) * OAI.NumberTheory.Transcendence.MixedTate.Modular.ePrimitive (f : UpperHalfPlane → ℂ) (δ • t)) =
      L.weierstrassP ((c : ℂ) * OAI.NumberTheory.Transcendence.MixedTate.Modular.ePrimitive (f : UpperHalfPlane → ℂ) t))
      UpperHalfPlane.atImInfty) :
    (c : ℂ) * OAI.NumberTheory.Transcendence.MixedTate.Modular.symbol δ (f : UpperHalfPlane → ℂ) ∈ L.lattice :=
  lattice_of_x_invariance_high f hinv L c hc δ hδ ((primitive_frequently_ne_zero f).and_eventually h)
