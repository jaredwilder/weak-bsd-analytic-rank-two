import FormalConjectures.Millennium.BSD
import Mathlib
/-! Strengthen a Dirichlet-series identity on Re(s)>2 to Re(s)>3/2 by analytic continuation. -/
namespace GPT62HalfplaneBridge
open Complex Filter
open scoped Topology

theorem identity_from_right_halfplane
    (a : ℕ → ℂ) (F : ℂ → ℂ)
    (habs : LSeries.abscissaOfAbsConv a ≤ ((3/2 : ℝ) : EReal))
    (hF : Differentiable ℂ F)
    (h2 : ∀ z : ℂ, 2 < z.re → LSeries a z = F z) :
    ∀ z : ℂ, 3/2 < z.re → LSeries a z = F z := by
  let U : Set ℂ := {z | (3/2 : ℝ) < z.re}
  have hpre : IsPreconnected U := (convex_halfSpace_re_gt (3/2 : ℝ)).isPreconnected
  have ha : AnalyticOnNhd ℂ (LSeries a) U := by
    intro z hz
    have hr : (3/2 : ℝ) < z.re := hz
    have hrE : ((3/2 : ℝ) : EReal) < (z.re : EReal) :=
      by exact_mod_cast hr
    exact (LSeries_analyticOnNhd a) z (lt_of_le_of_lt habs hrE)
  have hfan : AnalyticOnNhd ℂ F U := fun z hz => hF.analyticAt z
  have h0 : (3:ℂ) ∈ U := by norm_num [U]
  have hev : LSeries a =ᶠ[𝓝 (3:ℂ)] F :=
    Filter.eventually_of_mem ((Complex.isOpen_re_gt (2:ℝ)).mem_nhds (by norm_num))
      (fun z hz => h2 z hz)
  have heq : Set.EqOn (LSeries a) F U :=
    ha.eqOn_of_preconnected_of_eventuallyEq hfan hpre h0 hev
  exact fun z hz => heq hz

#print axioms identity_from_right_halfplane
end GPT62HalfplaneBridge
