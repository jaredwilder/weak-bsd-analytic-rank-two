import ZeroFree
import FearlessGlobal
import GPT6Step02FullAnalyticBridge
/-!
SOLVE run III: fixed explicit, UNIFORM zero-free half-plane
Re(s) ≥ 6 for the ACTUAL Hasse-Weil Dirichlet series attached to
every elliptic E/Q. Uses credited Hasse coefficient bound proof.
No BSD/Modularity/sorry axiom is imported.
-/
namespace GPT6Campaign3
open Complex

theorem elliptic_LSeries_uniform_zero_free_disk
    (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic]
    (s : ℂ) (hs : (6:ℝ) ≤ s.re) :
    ‖E.LSeries s - 1‖ < (1/2:ℝ) := by
  let a : ℕ → ℂ := ((↑) ∘ E.LFunction)
  have ha1 : a 1 = 1 := by
    change (E.LFunction 1 : ℂ) = 1
    rw [GPT6WeakBSD.elliptic_LFunction_coeff_one]
    norm_num
  have ha_bound : ∀ n : ℕ, ‖a n‖ ≤ (n:ℝ)^2 := by
    intro n
    change ‖(E.LFunction n : ℂ)‖ ≤ (n:ℝ)^2
    simpa only [Complex.norm_intCast] using
      FearlessGlobal.elliptic_coefficient_bound E n
  exact normalized_quadratic_dirichlet_zero_free a ha1 ha_bound s hs

theorem elliptic_LSeries_uniform_nonzero
    (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic]
    (s : ℂ) (hs : (6:ℝ) ≤ s.re) :
    E.LSeries s ≠ 0 := by
  intro hz
  have h := elliptic_LSeries_uniform_zero_free_disk E s hs
  rw [hz] at h
  norm_num at h

theorem elliptic_continuation_uniform_nonzero
    (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic]
    (L : ℂ → ℂ) (hL : HasseWeil.HasMeromorphicContinuation E L)
    (s : ℂ) (hs : (6:ℝ) ≤ s.re) :
    L s ≠ 0 := by
  rw [hL.2 s (by linarith : (3/2:ℝ) < s.re)]
  exact elliptic_LSeries_uniform_nonzero E s hs

#print axioms elliptic_LSeries_uniform_zero_free_disk
#print axioms elliptic_LSeries_uniform_nonzero
#print axioms elliptic_continuation_uniform_nonzero
end GPT6Campaign3
