import E761Bridge
import Link41B
/-! bridgefam / Link761 (Claude Opus 5.5, 2026-12-02): port of link41/Link41.lean part (a) to y² = x³ − 761²x.
 `B761.E761_bridge_link` : E761_bridge + the Mellin identity at s = 1 + Fr = g761(i·b·x) + Λ(1) = b⁻¹·φ_g761(0).
 Uses only the generic L41.qser / L41.qe / L41.mellin_one_symbol / GapP.φ from Link41B (CLEAN). -/
set_option maxHeartbeats 4000000
open Filter Asymptotics MeasureTheory Set Complex
open scoped Topology

namespace B761

/-- a_n(E761) as complex numbers. -/
noncomputable def linkA761 (n : ℕ) : ℂ := (((EnT41.EnQ 761).LFunction n : ℤ) : ℂ)
/-- g761(z) = Σ_{n≥1} a_n(E761) e^{2πinz}. -/
noncomputable def linkG761 : ℂ → ℂ := L41.qser linkA761

/-- **(a) CENTRAL LINK**: E761_bridge, plus Λ(1) = mellin Fr 1, Fr x = 1·g761(i·b·x), Λ(1) = b⁻¹·φ_{g761}(0). -/
theorem E761_bridge_link : ∃ (L Λ G : ℂ → ℂ) (Fr : ℝ → ℝ) (b : ℝ),
    HasseWeil.HasMeromorphicContinuation (EnT41.EnQ 761).toAffine L ∧
    AnalyticAt ℂ L 1 ∧ AnalyticAt ℂ G 1 ∧ G 1 ≠ 0 ∧ (∀ s, Λ s = G s * L s) ∧ AnalyticAt ℂ Λ 1 ∧
    (∀ s, Λ (2 - s) = Λ s) ∧ iteratedDeriv 2 Λ 1 ≠ 0 ∧
    0 < b ∧ Λ 1 = mellin (fun x => (Fr x : ℂ)) 1 ∧
    (∀ x : ℝ, 0 < x → (Fr x : ℂ) = ((1 : ℝ) : ℂ) * linkG761 (I * (b * x))) ∧
    Λ 1 = ((b⁻¹ : ℝ) : ℂ) * GapP.φ linkG761 0 := by
  obtain ⟨Fr, M, κ, c, d, Gr, hMv, hcv, hM, hκ, hc, hd, hcont, hFE, hdec, hser, hGr, hGr0, hmatch⟩ :=
    E761_package_c
  obtain ⟨P, Gp, F, hfg, h0, hg, hk, he, hGp, hGp0, hm, hF, hcF, hFEF, hserF⟩ :=
    plus_pair_of_scaled_kernel Fr M κ c hM hκ (fun k => (((EnT41.EnQ 761).LFunction (k + 1) : ℤ) : ℝ))
      (EnT41.EnQ 761).toAffine.LSeries Gr hcont hFE hd hdec hser hGr hGr0 hmatch
  have hΛ : Differentiable ℂ P.Λ := fun s => P.differentiableAt_Λ (Or.inr h0) (Or.inr hg)
  obtain ⟨L, G, hL, hL1, hGa, hG1, hΛGL⟩ := split_LG (EnT41.EnQ 761) P.Λ Gp hΛ hGp (hGp0 1 (by norm_num))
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
  have hFg : ∀ x : ℝ, 0 < x → (F x : ℂ) = ((1 : ℝ) : ℂ) * linkG761 (I * (b * x)) := by
    intro x hx
    rw [hserF x hx, Complex.ofReal_one, one_mul, linkG761, L41.qser, Complex.ofReal_tsum]
    refine tsum_congr fun k => ?_
    rw [L41.qe, linkA761, Complex.ofReal_mul, Complex.ofReal_exp]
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
  have hmel := L41.mellin_one_symbol F linkG761 1 b hb0 hFg
  refine ⟨L, P.Λ, G, F, b, hL, hL1, hGa, hG1, hΛGL, hΛ.analyticAt 1, plus_FE P hfg h0 hg hk he, ?_,
    hb0, hΛ1, hFg, ?_⟩
  · obtain ⟨hint, hd2⟩ := iteratedDeriv_two_Λ P h0 hg F hF hcF
    rw [hd2, logsq_half F hFEF hint]
    have hM0 : M = 18531872 := by rw [hMv]; norm_num
    have hcc : c = 2 * Real.pi / Real.sqrt 18531872 := by rw [hcv, hM0]
    obtain ⟨hc1, hc2⟩ := cb761
    rw [← hcc] at hc1 hc2
    have ha : ∀ k : ℕ, |(((EnT41.EnQ 761).LFunction (k + 1) : ℤ) : ℝ)| ≤ ((k : ℝ) + 1) ^ 2 := by
      intro k
      have h := E761_abs_le_sq (k + 1)
      have h' : |(((EnT41.EnQ 761).LFunction (k + 1) : ℤ) : ℝ)| ≤ (((k + 1 : ℕ) : ℤ) : ℝ) ^ 2 := by
        exact_mod_cast h
      simpa using h'
    have hpos := logsq_pos_of_cert F (fun k => (((EnT41.EnQ 761).LFunction (k + 1) : ℤ) : ℝ)) c hc ha
      (fun t ht => hserF t (by linarith)) 7799 3000 (head761 c hc1 hc2) (tail761 c (by linarith))
    have h2 : (0 : ℝ) < 2 * ∫ t in Ioi (1 : ℝ), Real.log t ^ 2 * F t := by linarith
    exact_mod_cast h2.ne'
  · rw [hΛ1, hmel]; push_cast; ring

end B761

#print axioms B761.E761_bridge_link
