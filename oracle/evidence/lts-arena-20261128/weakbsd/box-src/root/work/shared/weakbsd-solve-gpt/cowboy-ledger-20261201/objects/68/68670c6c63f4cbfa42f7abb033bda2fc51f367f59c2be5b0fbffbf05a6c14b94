import FormalConjectures.Millennium.BSD
import Mathlib
/-! Moment nonvanishing gives an exact upper bound, without assuming
finite order; combining with arithmetic lower vanishing closes weak BSD. -/
namespace FearlessMomentClose
open MeasureTheory Filter
open scoped BigOperators

theorem upper_from_moment (F : ℂ → ℂ) (j r : ℕ)
    (hf : AnalyticAt ℂ F 1) (hj : j ≤ r)
    (hn : iteratedDeriv j F 1 ≠ 0) : analyticOrderAt F 1 ≤ r := by
  by_contra! h
  have hh : ((r+1 : ℕ) : ℕ∞) ≤ analyticOrderAt F 1 := by
    cases he : analyticOrderAt F 1 with
    | top => simp
    | coe n => rw [he] at h; exact_mod_cast (show r+1 ≤ n by exact Nat.succ_le_of_lt (by exact_mod_cast h))
  exact hn ((natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero hf).mp hh j (by omega))

theorem close_from_moment (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic]
    (L : ℂ → ℂ) (hL : HasseWeil.HasAnalyticContinuation E L)
    (hlow : ∀ j < Module.finrank ℤ E.Point, iteratedDeriv j L 1 = 0)
    (hhigh : ∃ j ≤ Module.finrank ℤ E.Point, iteratedDeriv j L 1 ≠ 0) :
    WeierstrassCurve.Affine.NumberField.WeakBSD E := by
  obtain ⟨j,hj,hne⟩ := hhigh
  have hge := (natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero (hL.1 1)).mpr hlow
  have hle := upper_from_moment L j _ (hL.1 1) hj hne
  have ho : analyticOrderAt L 1 = Module.finrank ℤ E.Point := le_antisymm hle hge
  refine ⟨L,hL.hasMeromorphicContinuation,?_⟩
  rw [(hL.1 1).meromorphicOrderAt_eq,ho]
  rfl

#print axioms upper_from_moment
#print axioms close_from_moment
end FearlessMomentClose
