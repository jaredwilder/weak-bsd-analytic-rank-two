import EllipticZeroFreeBest
import Mathlib
/-!
SOLVE campaign: a canonical analytic logarithm of EVERY elliptic
L-series over Q on Re(s)>4, where its real part is positive and it
cannot cross the principal logarithm's slit. This is a genuine
analytical control for complex contour manipulations (not BSD).
-/
namespace GPT6Campaign3
open Complex

theorem elliptic_LSeries_analytic_right
    (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic]
    (s : ℂ) (hs : (4:ℝ) < s.re) :
    AnalyticAt ℂ (E.LSeries) s := by
  let a : ℕ → ℂ := ((↑) ∘ E.LFunction)
  have h2 : LSeriesSummable a (2:ℂ) := by
    exact HasseWeilR1H1.LSeriesSummable_of_gt_three_halves E (by norm_num)
  have hab : LSeries.abscissaOfAbsConv a ≤ ((2:ℝ):EReal) := by
    simpa using h2.abscissaOfAbsConv_le
  have hc : LSeries.abscissaOfAbsConv a < s.re :=
    hab.trans_lt (EReal.coe_lt_coe_iff.mpr (by linarith))
  change AnalyticAt ℂ (LSeries a) s
  exact (LSeries_analyticOnNhd a) s hc

theorem elliptic_log_analytic_right
    (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic]
    (s : ℂ) (hs : (4:ℝ) < s.re) :
    AnalyticAt ℂ (fun z => Complex.log (E.LSeries z)) s := by
  have hpos : 0 < (E.LSeries s).re :=
    elliptic_LSeries_positive_real_part_right_halfplane E s hs.le
  have hLog : AnalyticAt ℂ Complex.log (E.LSeries s) := by
    have hdiff : DifferentiableOn ℂ Complex.log Complex.slitPlane :=
      fun z hz => (Complex.differentiableAt_log hz).differentiableWithinAt
    exact (hdiff.analyticOnNhd Complex.isOpen_slitPlane)
      (E.LSeries s) (Complex.mem_slitPlane_iff.mpr (Or.inl hpos))
  have hL := elliptic_LSeries_analytic_right E s hs
  simpa only [Function.comp_def] using hLog.comp hL

#print axioms elliptic_LSeries_analytic_right
#print axioms elliptic_log_analytic_right
end GPT6Campaign3
