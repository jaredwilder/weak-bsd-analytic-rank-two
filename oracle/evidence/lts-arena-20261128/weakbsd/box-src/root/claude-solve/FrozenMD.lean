import Mathlib
import FormalConjectures.Millennium.BSD

open Complex

namespace R2A

/-- An even function about 1 has zero derivative at 1. -/
theorem deriv_eq_zero_of_symm {f : ℂ → ℂ} (hf : DifferentiableAt ℂ f 1)
    (hsym : ∀ s, f (2 - s) = f s) : deriv f 1 = 0 := by
  have hcomp : HasDerivAt (fun s => f (2 - s)) (deriv f 1 * (-1)) 1 := by
    have h1 : HasDerivAt (fun s : ℂ => 2 - s) (-1) 1 := by
      simpa using (hasDerivAt_id (1 : ℂ)).const_sub 2
    have h2 : HasDerivAt f (deriv f 1) ((fun s : ℂ => 2 - s) 1) := by
      have : (fun s : ℂ => 2 - s) 1 = 1 := by norm_num
      rw [this]; exact hf.hasDerivAt
    exact h2.comp 1 h1
  have hfun : (fun s => f (2 - s)) = f := funext hsym
  rw [hfun] at hcomp
  have := hcomp.unique hf.hasDerivAt
  linear_combination -this / 2

/-- Order exactly 2 at the centre for an even analytic function. -/
theorem order_two_of_symm {f : ℂ → ℂ} (hf : AnalyticAt ℂ f 1) (hsym : ∀ s, f (2 - s) = f s)
    (h0 : f 1 = 0) (h2 : iteratedDeriv 2 f 1 ≠ 0) : analyticOrderAt f 1 = (2 : ℕ) := by
  rw [analyticOrderAt_eq_nat_iff_iteratedDeriv_eq_zero hf]
  refine ⟨fun j hj => ?_, h2⟩
  interval_cases j
  · simpa using h0
  · rw [iteratedDeriv_one]; exact deriv_eq_zero_of_symm hf.differentiableAt hsym

/-- **Rank-2 weak BSD template, every curve over Q.** -/
theorem weakBSD_rank_two_template (E : WeierstrassCurve.Affine ℚ) (L Λ G : ℂ → ℂ)
    (hc : HasseWeil.HasMeromorphicContinuation E L) (hLa : AnalyticAt ℂ L 1)
    (hGa : AnalyticAt ℂ G 1) (hG1 : G 1 ≠ 0) (hΛ : ∀ s, Λ s = G s * L s)
    (hΛa : AnalyticAt ℂ Λ 1) (hsym : ∀ s, Λ (2 - s) = Λ s) (hL1 : L 1 = 0)
    (h2 : iteratedDeriv 2 Λ 1 ≠ 0) (hr : Module.finrank ℤ E.Point = 2) :
    WeierstrassCurve.Affine.NumberField.WeakBSD E := by
  have hΛ1 : Λ 1 = 0 := by rw [hΛ, hL1, mul_zero]
  have hoΛ := order_two_of_symm hΛa hsym hΛ1 h2
  have hfun : Λ = fun s => G s * L s := funext hΛ
  have hmul : analyticOrderAt Λ 1 = analyticOrderAt G 1 + analyticOrderAt L 1 := by
    rw [hfun]; exact analyticOrderAt_mul hGa hLa
  have hG0 : analyticOrderAt G 1 = 0 := hGa.analyticOrderAt_eq_zero.mpr hG1
  rw [hG0, zero_add, hoΛ] at hmul
  refine ⟨L, hc, ?_⟩
  rw [hLa.meromorphicOrderAt_eq, ← hmul, hr]
  rfl

end R2A

open Complex Real MeasureTheory

namespace Link2c

noncomputable def φ (f : ℂ → ℂ) (r : ℝ) : ℂ := ∫ t : ℝ in Set.Ioi 0, f (r + I * t)

/-- **Integrated Hecke relation.** -/
theorem hecke_rays (f : ℂ → ℂ) (p : ℕ) (hp : 0 < p) (ap : ℂ)
    (hT : ∀ t : ℝ, 0 < t → (p : ℂ) * f (p * (I * t)) +
        (1 / (p : ℂ)) * ∑ k ∈ Finset.range p, f ((I * t + k) / p) = ap * f (I * t))
    (hI0 : IntegrableOn (fun t : ℝ => f (I * t)) (Set.Ioi 0))
    (hIp : IntegrableOn (fun t : ℝ => f (p * (I * t))) (Set.Ioi 0))
    (hIk : ∀ k ∈ Finset.range p, IntegrableOn (fun t : ℝ => f ((I * t + k) / p)) (Set.Ioi 0)) :
    φ f 0 + ∑ k ∈ Finset.range p, φ f ((k : ℝ) / p) = ap * φ f 0 := by
  have hp' : (0 : ℝ) < p := by exact_mod_cast hp
  have hpC : (p : ℂ) ≠ 0 := by exact_mod_cast hp.ne'
  -- substitution 1: ∫ f(p·it) dt = (1/p) φ(0)
  have hsub0 : ∫ t : ℝ in Set.Ioi 0, f (p * (I * t)) = (1 / (p : ℂ)) * φ f 0 := by
    have := integral_comp_mul_left_Ioi (fun u : ℝ => f (I * u)) (0 : ℝ) hp'
    simp only [mul_zero] at this
    have e : ∀ t : ℝ, f (p * (I * t)) = (fun u : ℝ => f (I * u)) (p * t) := by
      intro t; simp only; congr 1; push_cast; ring
    simp_rw [e]
    rw [this, φ]
    simp only [Complex.ofReal_zero, zero_add, real_smul]
    push_cast; field_simp
  -- substitution 2: ∫ f((it + k)/p) dt = p φ(k/p)
  have hsubk : ∀ k : ℕ, ∫ t : ℝ in Set.Ioi 0, f ((I * t + k) / p) = (p : ℂ) * φ f ((k : ℝ) / p) := by
    intro k
    have hq : (0 : ℝ) < 1 / p := by positivity
    have := integral_comp_mul_left_Ioi (fun u : ℝ => f (((k : ℝ) / p : ℝ) + I * u)) (0 : ℝ) hq
    simp only [mul_zero] at this
    have e : ∀ t : ℝ, f ((I * t + k) / p) = (fun u : ℝ => f (((k : ℝ) / p : ℝ) + I * u)) (1 / p * t) := by
      intro t; simp only; congr 1; push_cast; field_simp; ring
    simp_rw [e]
    rw [this, φ]
    simp only [real_smul]
    push_cast; field_simp
  -- integrate the Hecke identity along the imaginary axis
  have hint : ∫ t : ℝ in Set.Ioi 0, ((p : ℂ) * f (p * (I * t)) +
      (1 / (p : ℂ)) * ∑ k ∈ Finset.range p, f ((I * t + k) / p)) =
      ∫ t : ℝ in Set.Ioi 0, ap * f (I * t) := by
    refine setIntegral_congr_fun measurableSet_Ioi fun t ht => hT t ht
  rw [integral_add (hIp.const_mul _) ((integrable_finset_sum _ hIk).const_mul _),
    integral_const_mul, integral_const_mul, integral_finset_sum _ hIk, integral_const_mul] at hint
  rw [hsub0] at hint
  simp_rw [hsubk] at hint
  rw [← Finset.mul_sum] at hint
  have h0 : φ f 0 = ∫ t : ℝ in Set.Ioi 0, f (I * t) := by
    simp [φ]
  rw [← h0] at hint
  calc φ f 0 + ∑ k ∈ Finset.range p, φ f ((k : ℝ) / p)
      = (p : ℂ) * (1 / (p : ℂ) * φ f 0) + 1 / (p : ℂ) * ((p : ℂ) * ∑ k ∈ Finset.range p, φ f ((k : ℝ) / p)) := by
        field_simp
    _ = ap * φ f 0 := hint

end Link2c

namespace MDZero

/-- **Manin-Drinfeld integrality, algebraic form.** -/
theorem md_integrality {φ : ℝ → ℂ} {p : ℕ} {ap ω : ℂ}
    (hrel : φ 0 + ∑ k ∈ Finset.range p, φ ((k : ℝ) / p) = ap * φ 0)
    (hper : ∀ k ∈ Finset.range p, ∃ m : ℤ, φ ((k : ℝ) / p) - φ 0 = m * ω) :
    ∃ M : ℤ, ((p : ℂ) + 1 - ap) * φ 0 = M * ω := by
  classical
  choose m hm using hper
  set M : ℤ := -∑ k ∈ (Finset.range p).attach, m k.1 k.2 with hM
  refine ⟨M, ?_⟩
  have hsum : ∑ k ∈ Finset.range p, φ ((k : ℝ) / p) =
      (p : ℂ) * φ 0 + (∑ k ∈ (Finset.range p).attach, (m k.1 k.2 : ℂ)) * ω := by
    rw [← Finset.sum_attach (Finset.range p) (fun k => φ ((k : ℝ) / p))]
    have : ∀ k ∈ (Finset.range p).attach, φ (((k : ℕ) : ℝ) / p) = φ 0 + (m k.1 k.2 : ℂ) * ω := by
      intro k _
      have := hm k.1 k.2
      linear_combination this
    rw [Finset.sum_congr rfl this, Finset.sum_add_distrib, Finset.sum_const, Finset.card_attach,
      Finset.card_range, Finset.sum_mul, nsmul_eq_mul]
  rw [hsum] at hrel
  rw [hM]
  push_cast
  linear_combination hrel

/-- **The exact zero from Manin-Drinfeld + one inequality.** -/
theorem md_exact_zero {φ : ℝ → ℂ} {p : ℕ} {ap ω : ℂ}
    (hrel : φ 0 + ∑ k ∈ Finset.range p, φ ((k : ℝ) / p) = ap * φ 0)
    (hper : ∀ k ∈ Finset.range p, ∃ m : ℤ, φ ((k : ℝ) / p) - φ 0 = m * ω)
    (hd : (p : ℂ) + 1 - ap ≠ 0) (hsmall : ‖((p : ℂ) + 1 - ap) * φ 0‖ < ‖ω‖) :
    φ 0 = 0 := by
  obtain ⟨M, hM⟩ := md_integrality hrel hper
  have hM0 : M = 0 := by
    by_contra hne
    have h1 : (1 : ℝ) ≤ ‖(M : ℂ)‖ := by
      rw [Complex.norm_intCast]; exact_mod_cast Int.one_le_abs hne
    have : ‖ω‖ ≤ ‖((p : ℂ) + 1 - ap) * φ 0‖ := by
      rw [hM, norm_mul]
      calc ‖ω‖ = 1 * ‖ω‖ := (one_mul _).symm
        _ ≤ ‖(M : ℂ)‖ * ‖ω‖ := by gcongr
    linarith
  rw [hM0] at hM
  simp at hM
  exact hM.resolve_left hd

end MDZero


/-! ## /solve step 16: THE FROZEN TARGET, general form through the whole Manin-Drinfeld chain. -/

open Complex Real MeasureTheory

/-- **Weak BSD at rank 2 for ANY E/Q from Manin-Drinfeld data** (every link CLEAN: R2A template,
Link2c.hecke_rays, MDZero.md_exact_zero). Inputs: the completed L-function's bridge data, its central
value tied to a modular symbol of a Hecke eigenform f (Λ(1) = c·φ_f(0)), the Hecke identity of f on the
imaginary axis, ray integrability at the cusps, the period statement, one inequality, rank 2. -/
theorem weakBSD_rank_two_of_manin_drinfeld (E : WeierstrassCurve.Affine ℚ) (L Λ G : ℂ → ℂ)
    (hc : HasseWeil.HasMeromorphicContinuation E L) (hLa : AnalyticAt ℂ L 1)
    (hGa : AnalyticAt ℂ G 1) (hG1 : G 1 ≠ 0) (hΛ : ∀ s, Λ s = G s * L s)
    (hΛa : AnalyticAt ℂ Λ 1) (hsym : ∀ s, Λ (2 - s) = Λ s) (h2 : iteratedDeriv 2 Λ 1 ≠ 0)
    (hr : Module.finrank ℤ E.Point = 2)
    (f : ℂ → ℂ) (c : ℂ) (hcentral : Λ 1 = c * Link2c.φ f 0)
    (p : ℕ) (hp : 0 < p) (ap ω : ℂ)
    (hT : ∀ t : ℝ, 0 < t → (p : ℂ) * f (p * (I * t)) +
        (1 / (p : ℂ)) * ∑ k ∈ Finset.range p, f ((I * t + k) / p) = ap * f (I * t))
    (hI0 : IntegrableOn (fun t : ℝ => f (I * t)) (Set.Ioi 0))
    (hIp : IntegrableOn (fun t : ℝ => f (p * (I * t))) (Set.Ioi 0))
    (hIk : ∀ k ∈ Finset.range p, IntegrableOn (fun t : ℝ => f ((I * t + k) / p)) (Set.Ioi 0))
    (hper : ∀ k ∈ Finset.range p, ∃ m : ℤ, Link2c.φ f ((k : ℝ) / p) - Link2c.φ f 0 = m * ω)
    (hd : (p : ℂ) + 1 - ap ≠ 0) (hsmall : ‖((p : ℂ) + 1 - ap) * Link2c.φ f 0‖ < ‖ω‖) :
    WeierstrassCurve.Affine.NumberField.WeakBSD E := by
  have hrel := Link2c.hecke_rays f p hp ap hT hI0 hIp hIk
  have hφ0 : Link2c.φ f 0 = 0 := MDZero.md_exact_zero hrel hper hd hsmall
  have hΛ1 : Λ 1 = 0 := by rw [hcentral, hφ0, mul_zero]
  have hL1 : L 1 = 0 := by
    rw [hΛ] at hΛ1
    exact (mul_eq_zero.mp hΛ1).resolve_left hG1
  exact R2A.weakBSD_rank_two_template E L Λ G hc hLa hGa hG1 hΛ hΛa hsym hL1 h2 hr

#print axioms weakBSD_rank_two_of_manin_drinfeld
