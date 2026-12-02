import E2605ExplicitSelfDual
import FearlessSemiprimePair
import FearlessSquarefreeMoments
import Mathlib
/-!
Self-dual E2605 complex elliptic heat series is the coercion of a
REAL theta/Dirichlet series, with exact scale fixed, no approximations.
This exposes its genuine classical real functional equation.
-/
namespace GPT6Close
open Complex FearlessSquarefreeAnalytic FearlessEvenFE HurwitzZeta
open Filter Set Asymptotics MeasureTheory
set_option maxHeartbeats 10000000

noncomputable def E2605RealHeat (t : ℝ) : ℝ :=
  (FearlessUniversalMellin.heat (W 2605) selfdualScale t).re

theorem E2605RealHeat_complex (t : ℝ) :
    ((E2605RealHeat t : ℝ) : ℂ) =
      FearlessUniversalMellin.heat (W 2605) selfdualScale t := by
  let b : ℕ → ℝ := fun k =>
    (W 2605).LFunction (k+1) *
      Real.exp (-(selfdualScale*(k+1)*t))
  have hSeries : FearlessUniversalMellin.heat (W 2605) selfdualScale t =
      ((∑'k:ℕ, b k):ℂ) := by
    unfold FearlessUniversalMellin.heat
    apply tsum_congr
    intro k
    dsimp [b]
    push_cast
    ring
  unfold E2605RealHeat
  rw [hSeries]
  rw [←Complex.ofReal_tsum]
  simp

theorem E2605RealHeat_FE (t : ℝ) (ht : 0 < t) :
    E2605RealHeat (1/t) = -t^2 * E2605RealHeat t := by
  have h := E2605_explicit_selfdual_heat_FE t ht
  rw [←E2605RealHeat_complex (1/t),
      ←E2605RealHeat_complex t] at h
  exact_mod_cast h

#print axioms E2605RealHeat_complex
#print axioms E2605RealHeat_FE
end GPT6Close
