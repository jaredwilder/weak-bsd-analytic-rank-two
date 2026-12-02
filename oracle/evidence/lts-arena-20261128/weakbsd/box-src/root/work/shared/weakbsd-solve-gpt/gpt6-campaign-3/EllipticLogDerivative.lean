import EllipticLogarithm
import Mathlib
/-!
SOLVE campaign: logarithmic derivative of the actual rational elliptic
L-series on the uniform Re(s)>4 nonvanishing half-plane, no modularity
or general BSD rank theorem.
-/
namespace GPT6Campaign3
open Complex

theorem elliptic_logarithmic_derivative_right
    (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic]
    (s : ℂ) (hs : (4:ℝ) < s.re) :
    deriv (fun z : ℂ => Complex.log (E.LSeries z)) s =
      deriv (E.LSeries) s / E.LSeries s := by
  have hpos : 0 < (E.LSeries s).re :=
    elliptic_LSeries_positive_real_part_right_halfplane E s hs.le
  have hslit : E.LSeries s ∈ Complex.slitPlane :=
    Complex.mem_slitPlane_iff.mpr (Or.inl hpos)
  have hL : HasDerivAt (E.LSeries) (deriv (E.LSeries) s) s :=
    (elliptic_LSeries_analytic_right E s hs).differentiableAt.hasDerivAt
  have hLog := (Complex.hasDerivAt_log hslit).comp s hL
  have hEq : deriv (fun z : ℂ => Complex.log (E.LSeries z)) s =
      (E.LSeries s)⁻¹ * deriv (E.LSeries) s := by
    exact hLog.deriv
  rw [hEq]
  ring

#print axioms elliptic_logarithmic_derivative_right
end GPT6Campaign3
