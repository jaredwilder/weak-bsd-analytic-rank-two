import FormalConjectures.Millennium.BSD
import Mathlib
/-! Nonzero Dirichlet normalization rules out infinite central order. -/
namespace FearlessBSD
open Filter Complex
open scoped Topology

theorem finite_central_order (a : ℕ → ℂ) (L : ℂ → ℂ)
    (ha : a 1 ≠ 0) (hs : LSeries.abscissaOfAbsConv a < ⊤)
    (hL : ∀ z, AnalyticAt ℂ L z)
    (hagree : ∀ s : ℂ, 3 / 2 < s.re → L s = LSeries a s) :
    ∃ n : ℕ, analyticOrderAt L 1 = n := by
  have hn : analyticOrderAt L 1 ≠ ⊤ := by
    intro ht
    have hz := (AnalyticOnNhd.analyticOrderAt_eq_top_iff_eq_zero 1 hL).mp ht
    have hev : (fun t : ℝ => LSeries a (t : ℂ)) =ᶠ[atTop] fun _ => 0 := by
      filter_upwards [eventually_gt_atTop (3 / 2 : ℝ)] with t ht
      rw [← hagree (t : ℂ) (by simpa using ht), hz]
      rfl
    have hlim := LSeries.tendsto_atTop hs
    have hzlim : Tendsto (fun t : ℝ => LSeries a (t : ℂ)) atTop (nhds 0) :=
      tendsto_const_nhds.congr' hev.symm
    exact ha (tendsto_nhds_unique hlim hzlim)
  cases h : analyticOrderAt L 1 with
  | top => exact False.elim (hn h)
  | coe n => exact ⟨n, rfl⟩

#print axioms finite_central_order
end FearlessBSD
