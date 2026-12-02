import FearlessMomentCapControls
import FearlessTwoSpectralTests
/-! Full unchanged BSD shot using the explicit analytic cap where it
applies, and the actual central moment otherwise. -/
open FearlessUniversalFricke FearlessUniversalCloseV3
open FearlessUniversalMomentBound FearlessExplicitMomentCap
open FearlessTailMomentDominance FearlessMomentCapControls
open Complex Filter Set MeasureTheory
set_option maxHeartbeats 80000

theorem fearless_moment_cap_full_target :
    type_of% @WeierstrassCurve.Affine.Rat.weakBSD := by
  intro E hE
  have hf : ∃ (c:ℝ) (ε:ℂ), 0<c ∧ ε≠0 ∧ FrickeLaw E c ε := by
    exact?
  obtain ⟨c,ε,hc,he,hf⟩ := hf
  let r := Module.finrank ℤ E.Point
  apply rank_law_of_moments E c hc ε he hf
  · intro j hj
    -- The genuine lower-rank vanishing theorem remains necessary.
    exact?
  · let T := max 2 (64/c)
    have hT : 1<T := (by norm_num : (1:ℝ)<2).trans_le (le_max_left _ _)
    have hct : 64≤c*T := by
      have hh := (div_le_iff₀ hc).mp (le_max_right (2:ℝ) (64/c))
      linarith
    have hp : ε=(-1:ℂ)^r := by
      exact?
    by_cases hcap : capMass c T < 2^r*floorMass c T
    · have hmass := (upper_mass E c hc ε he hf T hT).trans_lt
        (hcap.trans_le (mul_le_mul_of_nonneg_left (lower_mass E c hc ε he hf T hT hct) (by positivity)))
      have hpos := positive_half_of_mass E c hc ε he hf T hT hct r hmass
      have hreal := half_moment E c hc ε he hf r hp
      intro hz
      have hzero := congrArg Complex.re hz
      change (moment E c r).re = (0:ℂ).re at hzero
      rw [hreal,Complex.zero_re] at hzero
      linarith
    · -- The explicit envelope is insufficient here; use the true moment.
      exact?

#print axioms fearless_moment_cap_full_target
