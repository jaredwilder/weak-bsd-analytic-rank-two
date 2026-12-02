import EllipticZeroFreeBest
import ZeroFreeTenth
/-! SOLVE campaign: explicit 10% disk at Re(s)>=6, for every E/Q. -/
namespace GPT6Campaign3
open Complex

theorem elliptic_uniform_disk_tenth
    (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic]
    (s : ℂ) (hs : (6:ℝ) ≤ s.re) :
    ‖E.LSeries s - 1‖ < (1/10:ℝ) := by
  let a : ℕ → ℂ := ((↑) ∘ E.LFunction)
  have ha1 : a 1 = 1 := by
    change (E.LFunction 1:ℂ) = 1
    rw [GPT6WeakBSD.elliptic_LFunction_coeff_one]
    norm_num
  have ha : ∀ n : ℕ, ‖a n‖ ≤ (n:ℝ)^2 := by
    intro n
    change ‖(E.LFunction n:ℂ)‖ ≤ (n:ℝ)^2
    simpa only [Complex.norm_intCast] using
      FearlessGlobal.elliptic_coefficient_bound E n
  exact normalized_quadratic_dirichlet_disk_tenth a ha1 ha s hs

#print axioms elliptic_uniform_disk_tenth
end GPT6Campaign3
