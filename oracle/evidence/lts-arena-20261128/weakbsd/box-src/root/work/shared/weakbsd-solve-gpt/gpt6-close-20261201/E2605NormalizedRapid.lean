import E2605RealHeat
import FearlessPrimeFamily
import FearlessClaudeJet
import FearlessSquarefreeMoments
import Mathlib
/-!
SOLVE: prove that the *explicit selfdual normalized elliptic heat*
at c0=2*pi/sqrt(32*2605^2) is Rapid: integrable on positive reals
and rapidly decaying at BOTH 0 and infinity. This is the rigorous
differentiation-under-the-Mellin-integral premise for the third moment
interval certificate, all the way to the exact analytic order.
-/
namespace GPT6Close
open Complex FearlessSquarefreeAnalytic FearlessEvenFE HurwitzZeta
open Filter Set Asymptotics MeasureTheory
set_option maxHeartbeats 10000000
set_option maxRecDepth 20000
set_option linter.constructorNameAsVariable false

private theorem E2605_real_series (t : ℝ) :
    E2605RealHeat t =
      ∑'k:ℕ, (((W 2605).LFunction (k+1):ℤ):ℝ) *
        Real.exp (-(selfdualScale*(k+1)*t)) := by
  have h := E2605RealHeat_complex t
  have he :
      (((∑'k:ℕ, (((W 2605).LFunction (k+1):ℤ):ℝ) *
        Real.exp (-(selfdualScale*(k+1)*t))):ℝ):ℂ) =
        FearlessUniversalMellin.heat (W 2605) selfdualScale t := by
    rw [Complex.ofReal_tsum]
    unfold FearlessUniversalMellin.heat
    apply tsum_congr
    intro k
    push_cast
    ring
  exact Complex.ofReal_injective (h.trans he.symm)

private theorem E2605_coeff_bound (k : ℕ) :
    |(((W 2605).LFunction (k+1):ℤ):ℝ)| ≤
        ((k:ℝ)+1)^2 := by
  have h := FearlessGlobal.elliptic_coefficient_bound (W 2605) (k+1)
  simpa only [Complex.norm_intCast, Nat.cast_add, Nat.cast_one,
    Int.cast_abs, Real.norm_eq_abs] using h

private theorem E2605RealHeat_decay :
    E2605RealHeat =O[atTop]
      (fun t : ℝ => Real.exp (-selfdualScale*t)) := by
  have h := FearlessOddFamily.series_decay
    (fun k : ℕ => (((W 2605).LFunction (k+1):ℤ):ℝ))
    E2605_coeff_bound selfdualScale selfdualScale_pos
  have he :
      E2605RealHeat =
        (fun t : ℝ =>
          ∑'k:ℕ, (((W 2605).LFunction (k+1):ℤ):ℝ) *
            Real.exp (-(selfdualScale*(k+1)*t))) :=
    funext E2605_real_series
  rw [he]
  exact h

private theorem E2605RealHeat_continuous :
    ContinuousOn E2605RealHeat (Ioi 0) := by
  let a := Real.sqrt (scale 2605)
  have ha : 0 < a := by
    dsimp [a]
    apply Real.sqrt_pos.mpr
    unfold scale
    positivity
  have hlin : ContinuousOn (fun t:ℝ => a*t) (Ioi 0) :=
    (continuous_const.mul continuous_id).continuousOn
  have hmap : MapsTo (fun t:ℝ => a*t) (Ioi 0) (Ioi 0) := by
    intro t ht
    exact mul_pos ha ht
  have hblock : ContinuousOn
      (fun t:ℝ => FearlessEvenFE.blockF
        (FearlessEvenFE.famS 2605) (FearlessEvenFE.famW 2605)
        (4*2605) (a*t)) (Ioi 0) := by
    unfold FearlessEvenFE.blockF
    apply continuousOn_finset_sum
    intro i hi
    have hc1 : ContinuousOn
      (fun t:ℝ => evenKernel (((i.2:ℝ)/(4*2605:ℕ):ℝ) : UnitAddCircle) (a*t))
      (Ioi 0) :=
      (continuousOn_evenKernel _).comp hlin hmap
    have hc2 : ContinuousOn
      (fun t:ℝ => oddKernel (((i.1:ℝ)/(4*2605:ℕ):ℝ) : UnitAddCircle) (a*t))
      (Ioi 0) :=
      (continuousOn_oddKernel _).comp hlin hmap
    have hc3 := (hc1.mul hc2)
    have hc4 := Complex.continuous_ofReal.comp_continuousOn hc3
    exact continuousOn_const.mul hc4
  have hcontC : ContinuousOn
      (fun t:ℝ => (((4*2605:ℕ):ℂ) *
        FearlessEvenFE.blockF
          (FearlessEvenFE.famS 2605) (FearlessEvenFE.famW 2605)
          (4*2605) (a*t))) (Ioi 0) :=
    continuousOn_const.mul hblock
  have hcontR : ContinuousOn
      (fun t:ℝ => ((((4*2605:ℕ):ℂ) *
        FearlessEvenFE.blockF
          (FearlessEvenFE.famS 2605) (FearlessEvenFE.famW 2605)
          (4*2605) (a*t))).re) (Ioi 0) :=
    Complex.continuous_re.comp_continuousOn hcontC
  refine hcontR.congr ?_
  intro t ht
  change E2605RealHeat t =
    (((4*2605:ℕ):ℂ) * FearlessEvenFE.blockF
          (FearlessEvenFE.famS 2605) (FearlessEvenFE.famW 2605)
          (4*2605) (a*t)).re
  unfold E2605RealHeat
  rw [E2605_explicit_heat_eq_block t ht]

/-- The explicit EXACT self-dual, weight-two functional-equation pair
for the actual E2605 heat kernel, constructed without existential
scale ambiguity. It is not a BSD/rank-one theorem. -/
noncomputable def E2605_signed_pair : WeakFEPair ℂ :=
  FearlessPrimeFamily.pair E2605RealHeat (-1)
    (by norm_num : (-1:ℝ) ≠ 0)
    E2605RealHeat_continuous
    (by
      intro t ht
      rw [E2605RealHeat_FE t ht]
      ring)
    selfdualScale selfdualScale_pos E2605RealHeat_decay

theorem E2605_signed_pair_f_eq_heat (t:ℝ) (ht:0<t) :
    E2605_signed_pair.f t =
      FearlessUniversalMellin.heat (W 2605) selfdualScale t := by
  change (E2605RealHeat t:ℂ) = _
  exact E2605RealHeat_complex t

theorem E2605_normalized_heat_rapid :
    FearlessJet.Rapid
      (FearlessUniversalMellin.heat (W 2605) selfdualScale) := by
  let P := E2605_signed_pair
  have hP : FearlessJet.Rapid P.f :=
    FearlessClaudeJet.pair_rapid P rfl rfl
  apply FearlessSquarefreeMoments.rapid_congr_positive P.f
    (FearlessUniversalMellin.heat (W 2605) selfdualScale) hP
  intro t ht
  change (E2605RealHeat t:ℂ) =
    FearlessUniversalMellin.heat (W 2605) selfdualScale t
  exact E2605RealHeat_complex t

#print axioms E2605_signed_pair_f_eq_heat
#print axioms E2605_normalized_heat_rapid
end GPT6Close
