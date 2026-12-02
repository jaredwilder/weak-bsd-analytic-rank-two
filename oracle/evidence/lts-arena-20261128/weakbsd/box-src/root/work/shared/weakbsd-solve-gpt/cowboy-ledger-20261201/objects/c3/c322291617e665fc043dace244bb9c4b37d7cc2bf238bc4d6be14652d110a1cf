import FormalConjectures.Millennium.BSD
import Mathlib
/-! An error bound of one plus a rank-parity identity closes the exact target. -/
namespace FearlessBSD
theorem equality_of_adjacent_sign (n r : ℕ)
    (hlo : n ≤ r + 1) (hhi : r ≤ n + 1)
    (h : (-1 : ℂ)^n = (-1 : ℂ)^r) : n = r := by
  have hn : (-1 : ℂ)^n ≠ 0 := pow_ne_zero _ (by norm_num)
  have hr : (-1 : ℂ)^r ≠ 0 := pow_ne_zero _ (by norm_num)
  have hc : n = r ∨ n = r+1 ∨ r = n+1 := by omega
  rcases hc with he | he | he
  · exact he
  · exfalso
    rw [he, pow_succ] at h
    apply hr
    linear_combination -h / 2
  · exfalso
    rw [he, pow_succ] at h
    apply hn
    linear_combination h / 2

theorem whole_from_one_error_and_parity
    (h : ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic],
      ∃ (L : ℂ → ℂ) (n : ℕ),
      HasseWeil.HasAnalyticContinuation E L ∧
      analyticOrderAt L 1 = n ∧
      n ≤ Module.finrank ℤ E.Point + 1 ∧
      Module.finrank ℤ E.Point ≤ n + 1 ∧
      (-1 : ℂ)^n = (-1 : ℂ)^(Module.finrank ℤ E.Point)) :
    type_of% @WeierstrassCurve.Affine.Rat.weakBSD := by
  intro E hE
  obtain ⟨L, n, hL, ho, hlo, hhi, hp⟩ := h E
  have hnr := equality_of_adjacent_sign n (Module.finrank ℤ E.Point) hlo hhi hp
  refine ⟨L, hL.hasMeromorphicContinuation, ?_⟩
  rw [(hL.1 1).meromorphicOrderAt_eq, ho, hnr]
  rfl

#print axioms equality_of_adjacent_sign
#print axioms whole_from_one_error_and_parity
end FearlessBSD
