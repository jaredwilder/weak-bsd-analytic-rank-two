import E41Bridge
import Link41B
/-! link41 / Link41 (Claude Opus 5.5, 2026-12-02): the three E41 inputs of
`weakBSD_rank_two_of_period_certificate` (gapiso/FrozenCert.lean).
 (a) `B41.E41_bridge_link`   : E41_bridge + the Mellin identity at s = 1 + Fr = g41(i·b·x) + Λ(1) = b⁻¹·φ_{g41}(0).
 (b) `L41.birch_on_rays`     : φ_g(0) = Σ_{a<41} (χ41(a)/τ)·φ_{f32}(a/41), from f32 = Σ e(n)qⁿ (Link41B, CLEAN).
 (c) `B41.E41_coeff_twist`   : a_n(E41) = χ41(n)·a_n(E32)  (estate En_coeff_match_chi);
     `B41.f32_coeff_eq_E32`  : f32 = Σ a_n(E32) qⁿ on ℍ   -- THE ONE OPEN LEMMA (η-product = CM theta). -/
set_option maxHeartbeats 4000000
open Filter Asymptotics MeasureTheory Set Complex
open scoped Topology

namespace B41

/-- a_n(E41) as complex numbers. -/
noncomputable def linkA41 (n : ℕ) : ℂ := (((EnT41.EnQ 41).LFunction n : ℤ) : ℂ)
/-- a_n(E32) as complex numbers. -/
noncomputable def linkE32 (n : ℕ) : ℂ := ((E32Q.LFunction n : ℤ) : ℂ)
/-- g41(z) = Σ_{n≥1} a_n(E41) e^{2πinz}. -/
noncomputable def linkG41 : ℂ → ℂ := L41.qser linkA41

/-- **(a) CENTRAL LINK**: E41_bridge, plus Λ(1) = mellin Fr 1, Fr x = 1·g41(i·b·x), Λ(1) = b⁻¹·φ_{g41}(0). -/
theorem E41_bridge_link : ∃ (L Λ G : ℂ → ℂ) (Fr : ℝ → ℝ) (b : ℝ),
    HasseWeil.HasMeromorphicContinuation (EnT41.EnQ 41).toAffine L ∧
    AnalyticAt ℂ L 1 ∧ AnalyticAt ℂ G 1 ∧ G 1 ≠ 0 ∧ (∀ s, Λ s = G s * L s) ∧ AnalyticAt ℂ Λ 1 ∧
    (∀ s, Λ (2 - s) = Λ s) ∧ iteratedDeriv 2 Λ 1 ≠ 0 ∧
    0 < b ∧ Λ 1 = mellin (fun x => (Fr x : ℂ)) 1 ∧
    (∀ x : ℝ, 0 < x → (Fr x : ℂ) = ((1 : ℝ) : ℂ) * linkG41 (I * (b * x))) ∧
    Λ 1 = ((b⁻¹ : ℝ) : ℂ) * GapP.φ linkG41 0 := by
  obtain ⟨Fr, M, κ, c, d, Gr, hMv, hcv, hM, hκ, hc, hd, hcont, hFE, hdec, hser, hGr, hGr0, hmatch⟩ :=
    E41_package_c
  obtain ⟨P, Gp, F, hfg, h0, hg, hk, he, hGp, hGp0, hm, hF, hcF, hFEF, hserF⟩ :=
    plus_pair_of_scaled_kernel Fr M κ c hM hκ (fun k => (((EnT41.EnQ 41).LFunction (k + 1) : ℤ) : ℝ))
      (EnT41.EnQ 41).toAffine.LSeries Gr hcont hFE hd hdec hser hGr hGr0 hmatch
  have hΛ : Differentiable ℂ P.Λ := fun s => P.differentiableAt_Λ (Or.inr h0) (Or.inr hg)
  obtain ⟨L, G, hL, hL1, hGa, hG1, hΛGL⟩ := split_LG (EnT41.EnQ 41) P.Λ Gp hΛ hGp (hGp0 1 (by norm_num))
    (fun s hs => hGp0 s (by linarith)) hm
  -- Mellin identity at s = 1 (f₀ = g₀ = 0, so f_modif = f off the null set {1})
  have hΛ1 : P.Λ 1 = mellin (fun x => (F x : ℂ)) 1 := by
    have hfun : P.Λ 1 = P.Λ₀ 1 := by simp [WeakFEPair.Λ, h0, hg]
    rw [hfun, WeakFEPair.Λ₀]
    unfold mellin
    refine setIntegral_congr_ae measurableSet_Ioi ?_
    have hne : ∀ᵐ x : ℝ, x ∉ ({1} : Set ℝ) := (Set.countable_singleton (1 : ℝ)).ae_notMem volume
    filter_upwards [hne] with x hx1 hx0
    congr 1
    simp only [Set.mem_singleton_iff] at hx1
    have hx0' : (0 : ℝ) < x := hx0
    rcases lt_or_gt_of_ne hx1 with h | h
    · have h' : ¬ (1 : ℝ) < x := not_lt.mpr h.le
      simp [WeakFEPair.f_modif, Set.indicator, h0, hg, hF, hx0', h, h']
    · have h' : ¬ x < 1 := not_lt.mpr h.le
      simp [WeakFEPair.f_modif, Set.indicator, h0, hg, hF, h, h']
  set b : ℝ := c / (2 * Real.pi) with hb
  have hb0 : 0 < b := by positivity
  have hpi : (2 * (Real.pi : ℂ)) ≠ 0 := mul_ne_zero two_ne_zero (by exact_mod_cast Real.pi_ne_zero)
  have hFg : ∀ x : ℝ, 0 < x → (F x : ℂ) = ((1 : ℝ) : ℂ) * linkG41 (I * (b * x)) := by
    intro x hx
    rw [hserF x hx, Complex.ofReal_one, one_mul, linkG41, L41.qser, Complex.ofReal_tsum]
    refine tsum_congr fun k => ?_
    rw [L41.qe, linkA41, Complex.ofReal_mul, Complex.ofReal_exp]
    congr 1
    congr 1
    have h2 : (2 * (Real.pi : ℂ)) * ((c : ℂ) / (2 * (Real.pi : ℂ))) = c := mul_div_cancel₀ _ hpi
    rw [hb]
    push_cast
    calc -((c : ℂ) * ((k : ℂ) + 1) * (x : ℂ))
        = -(((2 * (Real.pi : ℂ)) * ((c : ℂ) / (2 * (Real.pi : ℂ)))) * ((k : ℂ) + 1) * (x : ℂ)) := by
          rw [h2]
      _ = _ := by linear_combination (-1 : ℂ) * (((2 * (Real.pi : ℂ)) * ((c : ℂ) / (2 * (Real.pi : ℂ)))) *
            ((k : ℂ) + 1) * (x : ℂ)) * Complex.I_mul_I
  have hmel := L41.mellin_one_symbol F linkG41 1 b hb0 hFg
  refine ⟨L, P.Λ, G, F, b, hL, hL1, hGa, hG1, hΛGL, hΛ.analyticAt 1, plus_FE P hfg h0 hg hk he, ?_,
    hb0, hΛ1, hFg, ?_⟩
  · obtain ⟨hint, hd2⟩ := iteratedDeriv_two_Λ P h0 hg F hF hcF
    rw [hd2, logsq_half F hFEF hint]
    have hM0 : M = 53792 := by rw [hMv]; norm_num
    have hcc : c = 2 * Real.pi / Real.sqrt 53792 := by rw [hcv, hM0]
    obtain ⟨hc1, hc2⟩ := cb41
    rw [← hcc] at hc1 hc2
    have ha : ∀ k : ℕ, |(((EnT41.EnQ 41).LFunction (k + 1) : ℤ) : ℝ)| ≤ ((k : ℝ) + 1) ^ 2 := by
      intro k
      have h := E41_abs_le_sq (k + 1)
      have h' : |(((EnT41.EnQ 41).LFunction (k + 1) : ℤ) : ℝ)| ≤ (((k + 1 : ℕ) : ℤ) : ℝ) ^ 2 := by
        exact_mod_cast h
      simpa using h'
    have hpos := logsq_pos_of_cert F (fun k => (((EnT41.EnQ 41).LFunction (k + 1) : ℤ) : ℝ)) c hc ha
      (fun t ht => hserF t (by linarith)) 300 100 (head41 c hc1 hc2) (tail41 c (by linarith))
    have h2 : (0 : ℝ) < 2 * ∫ t in Ioi (1 : ℝ), Real.log t ^ 2 * F t := by linarith
    exact_mod_cast h2.ne'
  · rw [hΛ1, hmel]; push_cast; ring

/-- **(c), E41 side (CLEAN)**: a_n(E41) = χ41(n)·a_n(E32) for n ≠ 0. -/
theorem E41_coeff_twist (n : ℕ) (hn : n ≠ 0) : linkA41 n = L41.chi41 (n : ZMod 41) * linkE32 n := by
  have h : (EnT41.EnQ 41).LFunction n = jacobiSym (n : ℤ) 41 * E32Q.LFunction n := by
    rw [← EnT41.χn_eq_jacobiSym 41 n]
    exact EnT41.En_coeff_match_chi 41 (by norm_num) n hn
  rw [linkA41, linkE32, L41.chi41_nat, h]
  push_cast; ring

theorem linkG41_eq : linkG41 = L41.qser (fun n => L41.chi41 (n : ZMod 41) * linkE32 n) := by
  funext z
  unfold linkG41 L41.qser
  refine tsum_congr fun k => ?_
  rw [E41_coeff_twist (k + 1) (Nat.succ_ne_zero k)]

/-- **(c), THE OPEN LEMMA**: the η-product f32 = η(4z)²η(8z)² has q-coefficients a_n(E32)
(b_n = a_n(E32) for all n ≥ 1, stated as the q-expansion on ℍ). -/
theorem f32_coeff_eq_E32 : ∀ z : ℂ, 0 < z.im →
    HasSum (fun k : ℕ => linkE32 (k + 1) * L41.qe (k + 1) z) (L41.f32 z) := by
  sorry

/-- **(b) for E41** (CLEAN modulo f32_coeff_eq_E32 only). -/
theorem E41_birch_on_rays : GapP.φ linkG41 0 = ∑ a ∈ Finset.range 41,
    (L41.chi41 (a : ZMod 41) / gaussSum L41.chi41 ZMod.stdAddChar) *
      GapP.φ L41.f32 ((a : ℝ) / ((41 : ℕ) : ℝ)) := by
  rw [linkG41_eq]
  exact L41.birch_on_rays linkE32 f32_coeff_eq_E32

/-- (a)+(b) in exactly the shape `weakBSD_rank_two_of_period_certificate` consumes (hcentral, htw). -/
theorem E41_period_inputs : ∃ (L Λ G : ℂ → ℂ) (c : ℂ),
    HasseWeil.HasMeromorphicContinuation (EnT41.EnQ 41).toAffine L ∧
    AnalyticAt ℂ L 1 ∧ AnalyticAt ℂ G 1 ∧ G 1 ≠ 0 ∧ (∀ s, Λ s = G s * L s) ∧ AnalyticAt ℂ Λ 1 ∧
    (∀ s, Λ (2 - s) = Λ s) ∧ iteratedDeriv 2 Λ 1 ≠ 0 ∧
    Λ 1 = c * GapP.φ linkG41 0 ∧
    GapP.φ linkG41 0 = ∑ a ∈ Finset.range 41,
      (L41.chi41 (a : ZMod 41) / gaussSum L41.chi41 ZMod.stdAddChar) *
        GapP.φ L41.f32 ((a : ℝ) / ((41 : ℕ) : ℝ)) := by
  obtain ⟨L, Λ, G, Fr, b, h1, h2, h3, h4, h5, h6, h7, h8, -, -, -, hc⟩ := E41_bridge_link
  exact ⟨L, Λ, G, ((b⁻¹ : ℝ) : ℂ), h1, h2, h3, h4, h5, h6, h7, h8, hc, E41_birch_on_rays⟩

end B41

#print axioms B41.E41_bridge_link
#print axioms B41.E41_coeff_twist
#print axioms B41.linkG41_eq
#print axioms B41.E41_birch_on_rays
#print axioms B41.E41_period_inputs
