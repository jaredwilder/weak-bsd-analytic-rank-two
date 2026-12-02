import FormalConjectures.Millennium.BSD
import Mathlib.NumberTheory.ModularForms.LFunction

open Complex
open scoped Topology

namespace GPTWeakBSD
/-- Pointwise Gamma completion and reflection force a zero at the positive mirror of 0. -/
theorem pointwise_completion_forces_zero_two
    (L Λ : ℂ → ℂ) (N ε : ℂ)
    (hN : N ≠ 0)
    (hcomp : ∀ s, Λ s = exp (log N * (s / 2)) * (Gammaℂ s / 2) * L s)
    (hreflect : ∀ s, Λ (2 - s) = ε * Λ s) : L 2 = 0 := by
  have hz : Λ 0 = 0 := by
    rw [hcomp]
    simp [Gammaℂ_def, Gamma_zero]
  have htwo : Λ 2 = 0 := by simpa [hz] using hreflect 0
  rw [hcomp] at htwo
  have hg : Gammaℂ (2 : ℂ) ≠ 0 := by
    have h := Gammaℂ_add_one (s := (1 : ℂ)) one_ne_zero
    norm_num [Gammaℂ_one] at h
    rw [h]
    exact div_ne_zero (div_ne_zero (inv_ne_zero (ofReal_ne_zero.mpr Real.pi_ne_zero)) (by norm_num)) (ofReal_ne_zero.mpr Real.pi_ne_zero)
  exact (mul_eq_zero.mp htwo).resolve_left (mul_ne_zero (exp_ne_zero _) (div_ne_zero hg (by norm_num)))

/-- The arithmetic rank is recovered from the complete central Taylor jet. -/
theorem close_from_jet (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic]
    (L : ℂ → ℂ) (hL : HasseWeil.HasAnalyticContinuation E L)
    (hlow : ∀ j : ℕ, j < Module.finrank ℤ E.Point → iteratedDeriv j L 1 = 0)
    (hne : iteratedDeriv (Module.finrank ℤ E.Point) L 1 ≠ 0) :
    WeierstrassCurve.Affine.NumberField.WeakBSD E := by
  refine ⟨L, hL.hasMeromorphicContinuation, ?_⟩
  have ha := hL.1 1
  have ho : analyticOrderAt L 1 = Module.finrank ℤ E.Point :=
    (analyticOrderAt_eq_nat_iff_iteratedDeriv_eq_zero ha).mpr ⟨hlow, hne⟩
  rw [ha.meromorphicOrderAt_eq, ho]
  rfl
#print axioms pointwise_completion_forces_zero_two
#print axioms close_from_jet
end GPTWeakBSD
