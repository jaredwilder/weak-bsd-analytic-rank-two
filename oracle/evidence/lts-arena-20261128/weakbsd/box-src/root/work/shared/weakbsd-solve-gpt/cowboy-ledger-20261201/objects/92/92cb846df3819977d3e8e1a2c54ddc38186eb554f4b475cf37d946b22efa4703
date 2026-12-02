import EllipticLogarithm
import Mathlib
/-!
SOLVE campaign: for ANY genuine meromorphic continuation of any E/Q,
the meromorphic order at every point Re(s)>=4 is EXACTLY ZERO.
Not just nonvanishing: this is a divisor-free certified half-plane,
including no poles. The true central BSD point s=1 is still outside.
-/
namespace GPT6Campaign3
open Complex

theorem elliptic_LSeries_analytic_above_two
    (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic]
    (s : ℂ) (hs : (2:ℝ) < s.re) :
    AnalyticAt ℂ (E.LSeries) s := by
  let a : ℕ → ℂ := ((↑) ∘ E.LFunction)
  have h2 : LSeriesSummable a (2:ℂ) :=
    HasseWeilR1H1.LSeriesSummable_of_gt_three_halves E (by norm_num)
  have hab : LSeries.abscissaOfAbsConv a ≤ ((2:ℝ):EReal) := by
    simpa using h2.abscissaOfAbsConv_le
  have hc : LSeries.abscissaOfAbsConv a < s.re :=
    hab.trans_lt (EReal.coe_lt_coe_iff.mpr hs)
  change AnalyticAt ℂ (LSeries a) s
  exact (LSeries_analyticOnNhd a) s hc

theorem elliptic_meromorphic_divisor_zero_right
    (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic]
    (L : ℂ → ℂ)
    (hL : HasseWeil.HasMeromorphicContinuation E L)
    (s : ℂ) (hs : (4:ℝ) ≤ s.re) :
    meromorphicOrderAt L s = 0 := by
  have ha := elliptic_LSeries_analytic_above_two E s (by linarith)
  have hne := elliptic_LSeries_nonzero_four E s hs
  have hLoc : L =ᶠ[nhds s] E.LSeries := by
    filter_upwards [(Complex.isOpen_re_gt (3/2)).mem_nhds
      (by linarith : (3/2:ℝ) < s.re)] with z hz
    exact hL.2 z hz
  rw [meromorphicOrderAt_congr (hLoc.filter_mono nhdsWithin_le_nhds)]
  rw [ha.meromorphicOrderAt_eq, ha.analyticOrderAt_eq_zero.mpr hne]
  rfl

#print axioms elliptic_LSeries_analytic_above_two
#print axioms elliptic_meromorphic_divisor_zero_right
end GPT6Campaign3
