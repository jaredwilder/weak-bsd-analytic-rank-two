import Mathlib

/-!
# (Z) Manin-Drinfeld, links 3+4 as algebra: integrality and the exact zero (/solve step 16, Claude Opus 5.5)

Input: the integrated Hecke relation (Link2c.hecke_rays, CLEAN) and the period statement
φ(k/p) − φ(0) ∈ ℤ·ω (what Γ0(32) transport gives on the real line of periods).
Output: (p + 1 − a_p)·φ(0) ∈ ℤ·ω   (Manin-Drinfeld integrality), and the EXACT ZERO
φ(0) = 0 as soon as |(p + 1 − a_p)·φ(0)| < |ω| (an interval certificate).
After this file the E41 gap Λ(1) = 0 needs ONLY: f32 modular on Γ0(32) (scout running).
-/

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

#print axioms MDZero.md_integrality
#print axioms MDZero.md_exact_zero
