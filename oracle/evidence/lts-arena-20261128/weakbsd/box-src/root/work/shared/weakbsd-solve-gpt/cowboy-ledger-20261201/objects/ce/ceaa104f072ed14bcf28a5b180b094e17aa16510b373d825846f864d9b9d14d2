import FormalConjectures.Millennium.BSD
import Mathlib
/-! Pole-safe central order and reflection constraints. -/
namespace FearlessBSD
open Complex

theorem reflection_sign (F : ℂ → ℂ) (e : ℂ) (n : ℕ)
    (h : ∀ s, F (2 - s) = e * F s)
    (hn : iteratedDeriv n F 1 ≠ 0) : e = (-1 : ℂ)^n := by
  have he : (fun s : ℂ => F (2-s)) = fun s => e * F s := funext h
  have hd := congrArg (fun f : ℂ → ℂ => iteratedDeriv n f 1) he
  change iteratedDeriv n (fun s : ℂ => F (2-s)) 1 =
    iteratedDeriv n (fun s : ℂ => e * F s) 1 at hd
  rw [iteratedDeriv_comp_const_sub, iteratedDeriv_const_mul_field] at hd
  simp only [smul_eq_mul] at hd
  norm_num at hd
  exact (hd.resolve_right hn).symm

theorem unit_preserves_order (F U : ℂ → ℂ)
    (hf : AnalyticAt ℂ F 1) (hu : AnalyticAt ℂ U 1)
    (hne : U 1 ≠ 0) :
    analyticOrderAt (U * F) 1 = analyticOrderAt F 1 := by
  rw [analyticOrderAt_mul hu hf, hu.analyticOrderAt_eq_zero.mpr hne, zero_add]

theorem whole_from_completed_order
    (h : ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic],
      ∃ (F U : ℂ → ℂ), HasseWeil.HasAnalyticContinuation E (U * F) ∧
        AnalyticAt ℂ F 1 ∧ AnalyticAt ℂ U 1 ∧ U 1 ≠ 0 ∧
        analyticOrderAt F 1 = Module.finrank ℤ E.Point) :
    type_of% @WeierstrassCurve.Affine.Rat.weakBSD := by
  intro E hE
  obtain ⟨F,U,hL,hF,hU,hU0,hr⟩ := h E
  refine ⟨U * F,hL.hasMeromorphicContinuation,?_⟩
  rw [(hL.1 1).meromorphicOrderAt_eq, unit_preserves_order F U hF hU hU0, hr]
  rfl

#print axioms reflection_sign
#print axioms unit_preserves_order
#print axioms whole_from_completed_order
end FearlessBSD
