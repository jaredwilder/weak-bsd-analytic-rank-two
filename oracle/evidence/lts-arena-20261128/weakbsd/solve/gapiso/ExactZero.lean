
/-! ## /solve step 9 (/jspace): EXACT ZERO BY INTEGRALITY - the Manin-Drinfeld move, general.
PARI receipt (gapiso/integral.gp): over 97 squarefree n <= 160 the twisted level-32 symbol sum S(n) is an
INTEGER every time, and S(n) = 0 <=> analytic rank >= 1 in 97/97. So L(1) = c * S with S in Z, and the
exact zero needs only |L(1)| < |c|: an interval certificate (the estate's head/tail machinery), not 16
exact symbol values. -/

namespace ExactZero
open Complex

/-- An integer multiple of c that is smaller than |c| vanishes. -/
theorem zero_of_int_mul_small {c v : ℂ} {S : ℤ} (hc : c ≠ 0) (hv : v = c * S) (hsmall : ‖v‖ < ‖c‖) :
    v = 0 := by
  have hS : S = 0 := by
    by_contra hS
    have h1 : (1 : ℝ) ≤ ‖(S : ℂ)‖ := by
      rw [Complex.norm_intCast]
      exact_mod_cast Int.one_le_abs hS
    have : ‖c‖ ≤ ‖v‖ := by
      rw [hv, norm_mul]
      calc ‖c‖ = ‖c‖ * 1 := (mul_one _).symm
        _ ≤ ‖c‖ * ‖(S : ℂ)‖ := by gcongr
    linarith
  rw [hv, hS]; simp

/-- **General rank-2 criterion with the exact zero replaced by INTEGRALITY + SMALLNESS** (any E/Q). -/
theorem weakBSD_rank_two_of_integrality (E : WeierstrassCurve.Affine ℚ) (L Λ G : ℂ → ℂ)
    (hc : HasseWeil.HasMeromorphicContinuation E L) (hLa : AnalyticAt ℂ L 1)
    (hGa : AnalyticAt ℂ G 1) (hG1 : G 1 ≠ 0) (hΛ : ∀ s, Λ s = G s * L s)
    (hΛa : AnalyticAt ℂ Λ 1) (hsym : ∀ s, Λ (2 - s) = Λ s)
    (c : ℂ) (S : ℤ) (hc0 : c ≠ 0) (hint : L 1 = c * S) (hsmall : ‖L 1‖ < ‖c‖)
    (h2 : iteratedDeriv 2 Λ 1 ≠ 0) (hr : Module.finrank ℤ E.Point = 2) :
    WeierstrassCurve.Affine.NumberField.WeakBSD E :=
  R2A.weakBSD_rank_two_template E L Λ G hc hLa hGa hG1 hΛ hΛa hsym
    (zero_of_int_mul_small hc0 hint hsmall) h2 hr

end ExactZero

#print axioms ExactZero.zero_of_int_mul_small
#print axioms ExactZero.weakBSD_rank_two_of_integrality

/-- **THE E34 CLOSE, refired at its four exact gaps** (rank side fully CLEAN: E34_rank_eq_two). -/
theorem E34_weakBSD_close [Module.Finite ℤ R2.E.Point] :
    WeierstrassCurve.Affine.NumberField.WeakBSD R2.E := by
  -- (A1) continuation with the sign +1 functional equation (theta twist of E32 by chi_136)
  have A1 : ∃ L Λ G : ℂ → ℂ, HasseWeil.HasMeromorphicContinuation R2.E L ∧ AnalyticAt ℂ L 1 ∧
      AnalyticAt ℂ G 1 ∧ G 1 ≠ 0 ∧ (∀ s, Λ s = G s * L s) ∧ AnalyticAt ℂ Λ 1 ∧
      (∀ s, Λ (2 - s) = Λ s) ∧
      -- (A2) Birch twist + symbol integrality: L(1) = c * S(34), S(34) in Z  (PARI: S(34) = 0)
      (∃ c : ℂ, c ≠ 0 ∧ ∃ S : ℤ, L 1 = c * S ∧
      -- (A3) the interval bound |L(1)| < |c|  (PARI: L(1) ~ 2e-42)
        ‖L 1‖ < ‖c‖) ∧
      -- (A4) the leading term  (PARI: L''(1)/2 = 6.385)
      iteratedDeriv 2 Λ 1 ≠ 0 := by
    sorry
  obtain ⟨L, Λ, G, hc, hLa, hGa, hG1, hΛ, hΛa, hsym, ⟨c, hc0, S, hint, hsmall⟩, h2⟩ := A1
  exact ExactZero.weakBSD_rank_two_of_integrality R2.E L Λ G hc hLa hGa hG1 hΛ hΛa hsym c S hc0
    hint hsmall h2 E34_rank_eq_two

#print axioms E34_weakBSD_close
