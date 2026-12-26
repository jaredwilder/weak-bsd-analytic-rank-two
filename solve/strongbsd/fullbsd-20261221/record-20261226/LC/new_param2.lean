/-- LC27: THE PRIMITIVE OF A NEWFORM IS NOT EVENTUALLY ZERO AT THE CUSP. If the library's primitive of 2πi·f
vanished on a half-plane Im z ≥ A, the identity theorem on the upper half-plane would make it vanish everywhere,
so its derivative 2πi·f would vanish, against f ≠ 0. -/
theorem primitive_frequently_ne_zero (f : OAI.NumberTheory.Transcendence.MixedTate.Modular.Newform) :
    Filter.Frequently (fun t : UpperHalfPlane =>
      OAI.NumberTheory.Transcendence.MixedTate.Modular.ePrimitive (f : UpperHalfPlane → ℂ) t ≠ 0)
      UpperHalfPlane.atImInfty := by
  intro hev
  have hgl : OAI.NumberTheory.Transcendence.MixedTate.Modular.Global (2 : ℤ) (f : UpperHalfPlane → ℂ) :=
    OAI.NumberTheory.Transcendence.MixedTate.Modular.Newform.global f
  have hP := hgl.primitive
  obtain ⟨A, hA⟩ := (UpperHalfPlane.atImInfty_mem _).mp hev
  have hU : IsOpen {w : ℂ | 0 < w.im} := isOpen_lt continuous_const Complex.continuous_im
  have hdiff : DifferentiableOn ℂ
      (OAI.NumberTheory.Transcendence.MixedTate.Modular.ePrimitive (f : UpperHalfPlane → ℂ) ∘ UpperHalfPlane.ofComplex)
      {w : ℂ | 0 < w.im} := by
    intro w hw
    have h := hP.deriv ⟨w, hw⟩
    exact h.differentiableAt.differentiableWithinAt
  have hana := hdiff.analyticOnNhd hU
  have hconn : IsPreconnected {w : ℂ | 0 < w.im} := (convex_halfSpace_im_gt 0).isPreconnected
  obtain ⟨z0, hz0im⟩ : ∃ z0 : ℂ, z0.im = max A 0 + 1 := ⟨⟨0, max A 0 + 1⟩, rfl⟩
  have hmA : A ≤ max A 0 := le_max_left A 0
  have hm0 : (0 : ℝ) ≤ max A 0 := le_max_right A 0
  have hz0 : z0 ∈ {w : ℂ | 0 < w.im} := by
    show 0 < z0.im
    rw [hz0im]; linarith
  have hloc : (OAI.NumberTheory.Transcendence.MixedTate.Modular.ePrimitive (f : UpperHalfPlane → ℂ) ∘
      UpperHalfPlane.ofComplex) =ᶠ[nhds z0] 0 := by
    have hopen : IsOpen {w : ℂ | max A 0 < w.im} := isOpen_lt continuous_const Complex.continuous_im
    have hmem : z0 ∈ {w : ℂ | max A 0 < w.im} := by
      show max A 0 < z0.im
      rw [hz0im]; linarith
    filter_upwards [hopen.mem_nhds hmem] with w hw
    have hw' : max A 0 < w.im := hw
    have hw0 : 0 < w.im := by linarith
    have hz := hA ⟨w, hw0⟩ (by show A ≤ w.im; linarith)
    show OAI.NumberTheory.Transcendence.MixedTate.Modular.ePrimitive (f : UpperHalfPlane → ℂ)
      (UpperHalfPlane.ofComplex w) = 0
    rw [UpperHalfPlane.ofComplex_apply_of_im_pos hw0]
    exact not_not.mp hz
  have hzero := hana.eqOn_zero_of_preconnected_of_eventuallyEq_zero hconn hz0 hloc
  apply OAI.NumberTheory.Transcendence.MixedTate.Modular.Newform.ne_zero f
  funext z
  have hd := hP.deriv z
  have hzU : (z : ℂ) ∈ {w : ℂ | 0 < w.im} := z.im_pos
  have hG0 : (OAI.NumberTheory.Transcendence.MixedTate.Modular.ePrimitive (f : UpperHalfPlane → ℂ) ∘
      UpperHalfPlane.ofComplex) =ᶠ[nhds (z : ℂ)] 0 := by
    filter_upwards [hU.mem_nhds hzU] with w hw using hzero hw
  have hd0 : HasDerivAt (OAI.NumberTheory.Transcendence.MixedTate.Modular.ePrimitive (f : UpperHalfPlane → ℂ) ∘
      UpperHalfPlane.ofComplex) 0 (z : ℂ) := by
    have hc : HasDerivAt (0 : ℂ → ℂ) (0 : ℂ) (z : ℂ) := hasDerivAt_const (z : ℂ) (0 : ℂ)
    exact hc.congr_of_eventuallyEq hG0
  have heq := hd.unique hd0
  have hτ : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 :=
    mul_ne_zero (mul_ne_zero two_ne_zero (by exact_mod_cast Real.pi_ne_zero)) Complex.I_ne_zero
  show (f : UpperHalfPlane → ℂ) z = 0
  exact (mul_eq_zero.mp heq).resolve_left hτ

/-- LC27: LATTICE COMPARISON FROM ONE SENTENCE. Let F be the library's primitive of the newform (F' = 2πi·f,
F → 0 at i∞). If the x-coordinate ℘(c·F) of a lattice L is unchanged by one loop δ of Γ0(N), then c·symbol(δ)
is a lattice point of L. Uses: the move law F(δ·t) = F(t) + symbol(δ), the cusp limit, the pole of ℘ at 0, and
that F is not eventually zero at the cusp. -/
theorem lattice_of_x_invariance (f : OAI.NumberTheory.Transcendence.MixedTate.Modular.Newform)
    (hinv : OAI.NumberTheory.Transcendence.MixedTate.Modular.InvAt (2 : ℤ) (CongruenceSubgroup.Gamma0 f.level)
      (f : UpperHalfPlane → ℂ))
    (L : PeriodPair) (c : ℚ) (hc : c ≠ 0) (δ : Matrix.SpecialLinearGroup (Fin 2) ℤ)
    (hδ : δ ∈ CongruenceSubgroup.Gamma0 f.level)
    (h : ∀ t : UpperHalfPlane,
      L.weierstrassP ((c : ℂ) * OAI.NumberTheory.Transcendence.MixedTate.Modular.ePrimitive (f : UpperHalfPlane → ℂ) (δ • t)) =
      L.weierstrassP ((c : ℂ) * OAI.NumberTheory.Transcendence.MixedTate.Modular.ePrimitive (f : UpperHalfPlane → ℂ) t)) :
    (c : ℂ) * OAI.NumberTheory.Transcendence.MixedTate.Modular.symbol δ (f : UpperHalfPlane → ℂ) ∈ L.lattice := by
  have hgl : OAI.NumberTheory.Transcendence.MixedTate.Modular.Global (2 : ℤ) (f : UpperHalfPlane → ℂ) :=
    OAI.NumberTheory.Transcendence.MixedTate.Modular.Newform.global f
  exact lattice_of_cusp_invariance UpperHalfPlane.atImInfty L _ (c : ℂ) (Rat.cast_ne_zero.mpr hc)
    (OAI.NumberTheory.Transcendence.MixedTate.Modular.ePrimitive (f : UpperHalfPlane → ℂ))
    (fun t => OAI.NumberTheory.Transcendence.MixedTate.Modular.ePrimitive (f : UpperHalfPlane → ℂ) (δ • t))
    hgl.primitive.infinity (fun t => hgl.period hinv hδ t)
    ((primitive_frequently_ne_zero f).mono (fun t ht => ⟨ht, h t⟩))

/-- LC27: the same from invariance at points with F ≠ 0 arbitrarily high (no use of non-vanishing). -/
theorem lattice_of_x_invariance_high (f : OAI.NumberTheory.Transcendence.MixedTate.Modular.Newform)
    (hinv : OAI.NumberTheory.Transcendence.MixedTate.Modular.InvAt (2 : ℤ) (CongruenceSubgroup.Gamma0 f.level)
      (f : UpperHalfPlane → ℂ))
    (L : PeriodPair) (c : ℚ) (hc : c ≠ 0) (δ : Matrix.SpecialLinearGroup (Fin 2) ℤ)
    (hδ : δ ∈ CongruenceSubgroup.Gamma0 f.level)
    (h : Filter.Frequently (fun t : UpperHalfPlane =>
      OAI.NumberTheory.Transcendence.MixedTate.Modular.ePrimitive (f : UpperHalfPlane → ℂ) t ≠ 0 ∧
      L.weierstrassP ((c : ℂ) * OAI.NumberTheory.Transcendence.MixedTate.Modular.ePrimitive (f : UpperHalfPlane → ℂ) (δ • t)) =
      L.weierstrassP ((c : ℂ) * OAI.NumberTheory.Transcendence.MixedTate.Modular.ePrimitive (f : UpperHalfPlane → ℂ) t))
      UpperHalfPlane.atImInfty) :
    (c : ℂ) * OAI.NumberTheory.Transcendence.MixedTate.Modular.symbol δ (f : UpperHalfPlane → ℂ) ∈ L.lattice := by
  have hgl : OAI.NumberTheory.Transcendence.MixedTate.Modular.Global (2 : ℤ) (f : UpperHalfPlane → ℂ) :=
    OAI.NumberTheory.Transcendence.MixedTate.Modular.Newform.global f
  exact lattice_of_cusp_invariance UpperHalfPlane.atImInfty L _ (c : ℂ) (Rat.cast_ne_zero.mpr hc)
    (OAI.NumberTheory.Transcendence.MixedTate.Modular.ePrimitive (f : UpperHalfPlane → ℂ))
    (fun t => OAI.NumberTheory.Transcendence.MixedTate.Modular.ePrimitive (f : UpperHalfPlane → ℂ) (δ • t))
    hgl.primitive.infinity (fun t => hgl.period hinv hδ t) h
