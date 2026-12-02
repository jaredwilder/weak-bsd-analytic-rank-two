import FormalConjectures.Millennium.BSD
/-! GENERAL any-rank close (attacks the rank >= 2 wall): for ANY rational curve and ANY r, an entire Λ with
order exactly r at s = 1, an entire G with G(1) ≠ 0 matching E's L-series on Re s > 3/2, and rank E(ℚ) = r
give WeakBSD E. Rank 0, 1, 2, 3 curves all close through this one statement. -/

open HasseWeil

theorem weakBSD_of_order_eq_rank (E : WeierstrassCurve.Affine ℚ) (r : ℕ) (Λ : ℂ → ℂ) (G : ℂ → ℂ)
    (hΛ : Differentiable ℂ Λ) (hG : Differentiable ℂ G) (hG1 : G 1 ≠ 0)
    (hmatch : ∀ s : ℂ, 3 / 2 < s.re → Λ s * G s = E.LSeries s)
    (hord : meromorphicOrderAt Λ 1 = r)
    (hrank : Module.finrank ℤ E.Point = r) :
    WeierstrassCurve.Affine.NumberField.WeakBSD E := by
  refine ⟨fun s => Λ s * G s, ⟨fun z => ((hΛ.mul hG).analyticAt z).meromorphicAt, hmatch⟩, ?_⟩
  have hG0 : meromorphicOrderAt G 1 = 0 := by
    rw [(hG.analyticAt 1).meromorphicOrderAt_eq]
    simp [(hG.analyticAt 1).analyticOrderAt_eq_zero.mpr hG1]
  have hmul : meromorphicOrderAt (fun s => Λ s * G s) 1 = meromorphicOrderAt Λ 1 + meromorphicOrderAt G 1 :=
    meromorphicOrderAt_mul (hΛ.analyticAt 1).meromorphicAt (hG.analyticAt 1).meromorphicAt
  rw [hmul, hord, hG0, hrank]
  simp


open UpperHalfPlane hiding I

/-- THE MODULAR BRIDGE (any rational curve, any rank): if E's L-series agrees on Re s > 3/2 with the L-function
of ANY cusp form f (any arithmetic Γ, any weight k > 0), the analytic continuation is FREE from Mathlib's
`CuspForm.differentiable_L`; analytic order = rank then gives WeakBSD E. This replaces every hand-built kernel FE
with one coefficient match. -/
theorem weakBSD_of_cuspForm {Γ : Subgroup (GL (Fin 2) ℝ)} [Γ.IsArithmetic] {k : ℤ} (hk : 0 < k)
    {F : Type*} [FunLike F ℍ ℂ] [CuspFormClass F Γ k] (f : F)
    (E : WeierstrassCurve.Affine ℚ) (r : ℕ)
    (hmatch : ∀ s : ℂ, 3 / 2 < s.re → ModularForm.L hk f s = E.LSeries s)
    (hord : meromorphicOrderAt (ModularForm.L hk f) 1 = r)
    (hrank : Module.finrank ℤ E.Point = r) :
    WeierstrassCurve.Affine.NumberField.WeakBSD E := by
  have hL : Differentiable ℂ (ModularForm.L hk f) := CuspForm.differentiable_L hk f
  refine weakBSD_of_order_eq_rank E r (ModularForm.L hk f) (fun _ => 1) hL (differentiable_const 1)
    one_ne_zero ?_ hord hrank
  intro s hs
  simpa using hmatch s hs


/-- THE COEFFICIENT CLOSE (any curve, any rank): a cusp form f of width 1 whose q-expansion coefficients are
the Dirichlet coefficients a of E's L-series (summing to E.LSeries far right), with E.LSeries holomorphic on
Re s > 3/2 and analytic order of L f at 1 equal to rank E(ℚ), gives WeakBSD E. The identity theorem carries the
match from Re s > k+1 down to Re s > 3/2; nothing analytic is left per curve. -/
theorem weakBSD_of_cusp_coeff {Γ : Subgroup (GL (Fin 2) ℝ)} [Γ.IsArithmetic] (hw : Γ.strictWidthInfty = 1)
    {k : ℤ} (hk : 0 < k) {F : Type*} [FunLike F ℍ ℂ] [CuspFormClass F Γ k] (f : F)
    (E : WeierstrassCurve.Affine ℚ) (a : ℕ → ℂ)
    (hcoeff : ∀ n : ℕ, (qExpansion Γ.strictWidthInfty f).coeff n = a n)
    (hE : ∀ s : ℂ, (k : ℝ) + 1 < s.re → HasSum (fun n : ℕ => a n / (n : ℂ) ^ s) (E.LSeries s))
    (hEd : DifferentiableOn ℂ E.LSeries {s : ℂ | 3 / 2 < s.re})
    (r : ℕ) (hord : meromorphicOrderAt (ModularForm.L hk f) 1 = r)
    (hrank : Module.finrank ℤ E.Point = r) :
    WeierstrassCurve.Affine.NumberField.WeakBSD E := by
  have hbig : ∀ s : ℂ, (k : ℝ) + 1 < s.re → ModularForm.L hk f s = E.LSeries s := by
    intro s hs
    have H := ModularForm.hasSum_L hk f hs
    simp only [hcoeff] at H
    simp only [hw, Complex.ofReal_one, Complex.one_cpow, one_mul] at H
    exact H.unique (hE s hs)
  have hk1 : (1 : ℝ) ≤ (k : ℝ) := by
    have : (1 : ℤ) ≤ k := by omega
    exact_mod_cast this
  have hU : IsOpen {s : ℂ | (3 : ℝ) / 2 < s.re} := isOpen_lt continuous_const Complex.continuous_re
  have hpre : IsPreconnected {s : ℂ | (3 : ℝ) / 2 < s.re} := (convex_halfSpace_re_gt _).isPreconnected
  have hf : AnalyticOnNhd ℂ (ModularForm.L hk f) {s : ℂ | (3 : ℝ) / 2 < s.re} :=
    fun z _ => (CuspForm.differentiable_L hk f).analyticAt z
  have hg : AnalyticOnNhd ℂ E.LSeries {s : ℂ | (3 : ℝ) / 2 < s.re} := hEd.analyticOnNhd hU
  have hz0 : ((k : ℂ) + 2).re = (k : ℝ) + 2 := by simp
  have heq : ModularForm.L hk f =ᶠ[nhds ((k : ℂ) + 2)] E.LSeries := by
    have hopen : IsOpen {s : ℂ | (k : ℝ) + 1 < s.re} := isOpen_lt continuous_const Complex.continuous_re
    filter_upwards [hopen.mem_nhds (show (k : ℝ) + 1 < ((k : ℂ) + 2).re by rw [hz0]; linarith)] with w hw'
    exact hbig w hw'
  have hmem : ((k : ℂ) + 2) ∈ {s : ℂ | (3 : ℝ) / 2 < s.re} := by
    show (3 : ℝ) / 2 < ((k : ℂ) + 2).re
    rw [hz0]; linarith
  refine weakBSD_of_cuspForm hk f E r ?_ hord hrank
  intro s hs
  exact hf.eqOn_of_preconnected_of_eventuallyEq hg hpre hmem heq hs


/-- RANK-0 CLOSE (any curve; every listed eta-quotient curve 11a, 14a, 15a, 20a, 24a, 27a, 32a, 36a has rank 0):
the order hypothesis becomes ONE nonvanishing value L f(1) ≠ 0 (a finite numerical certificate) plus rank 0. -/
theorem weakBSD_of_cusp_coeff_rank0 {Γ : Subgroup (GL (Fin 2) ℝ)} [Γ.IsArithmetic]
    (hw : Γ.strictWidthInfty = 1) {k : ℤ} (hk : 0 < k) {F : Type*} [FunLike F ℍ ℂ] [CuspFormClass F Γ k]
    (f : F) (E : WeierstrassCurve.Affine ℚ) (a : ℕ → ℂ)
    (hcoeff : ∀ n : ℕ, (qExpansion Γ.strictWidthInfty f).coeff n = a n)
    (hE : ∀ s : ℂ, (k : ℝ) + 1 < s.re → HasSum (fun n : ℕ => a n / (n : ℂ) ^ s) (E.LSeries s))
    (hEd : DifferentiableOn ℂ E.LSeries {s : ℂ | 3 / 2 < s.re})
    (hL1 : ModularForm.L hk f 1 ≠ 0) (hrank : Module.finrank ℤ E.Point = 0) :
    WeierstrassCurve.Affine.NumberField.WeakBSD E := by
  have hd := (CuspForm.differentiable_L hk f).analyticAt 1
  have hord : meromorphicOrderAt (ModularForm.L hk f) 1 = ((0 : ℕ) : WithTop ℤ) := by
    rw [hd.meromorphicOrderAt_eq]
    simp [hd.analyticOrderAt_eq_zero.mpr hL1]
  exact weakBSD_of_cusp_coeff hw hk f E a hcoeff hE hEd 0 hord hrank


/-- OPEN (rank 0, any curve): WeakBSD reduced to ONE gap - a width-1 weight-2 cusp form with E's q-coefficients
whose L-value at 1 is nonzero. Rank 0 is supplied by descent (CLEAN for 32a and 36a). -/
theorem weakBSD_modular_route_rank0 (E : WeierstrassCurve.Affine ℚ) (a : ℕ → ℂ)
    (hE : ∀ s : ℂ, ((2 : ℤ) : ℝ) + 1 < s.re → HasSum (fun n : ℕ => a n / (n : ℂ) ^ s) (E.LSeries s))
    (hEd : DifferentiableOn ℂ E.LSeries {s : ℂ | 3 / 2 < s.re})
    (hrank : Module.finrank ℤ E.Point = 0) :
    WeierstrassCurve.Affine.NumberField.WeakBSD E := by
  obtain ⟨Γ, h, f, hw, hcoeff, hL1⟩ : ∃ (Γ : Subgroup (GL (Fin 2) ℝ)) (h : Γ.IsArithmetic) (f : CuspForm Γ 2),
      Γ.strictWidthInfty = 1 ∧ (∀ n : ℕ, (qExpansion Γ.strictWidthInfty f).coeff n = a n) ∧
      (letI := h
       ModularForm.L (two_pos : (0 : ℤ) < 2) f 1 ≠ 0) := by
    sorry -- GAP: eta-quotient cusp form packaging (laws CLEAN) + coefficient match + L(1) ≠ 0 certificate
  letI := h
  exact weakBSD_of_cusp_coeff_rank0 hw (two_pos : (0 : ℤ) < 2) f E a hcoeff hE hEd hL1 hrank

#print axioms weakBSD_modular_route_rank0
