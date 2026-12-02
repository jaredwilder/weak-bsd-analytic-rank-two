import FearlessExplicit2605
import Mathlib.Analysis.Real.Pi.Bounds
/-! Machine-checked rational enclosure for the canonical E2605 heat scale,
used by the rational interval positivity certificate. -/
namespace GPT6Audit

theorem E2605_explicit_scale_bounds :
    (4263803 / 10000000000 : ℝ) < FearlessExplicit2605.C ∧
    FearlessExplicit2605.C < (4263804 / 10000000000 : ℝ) := by
  let u : ℝ := Real.sqrt (2 * ((4 * 2605 : ℕ) : ℝ) ^ 2)
  have hu : 0 < u := by dsimp [u]; positivity
  have hu2 : u ^ 2 = (217152800 : ℝ) := by
    dsimp [u]
    norm_num [Real.sq_sqrt]
  have hul : (147361053 / 10000 : ℝ) < u := by nlinarith
  have huu : u < (147361054 / 10000 : ℝ) := by nlinarith
  have hpilo : (31415926 / 10000000 : ℝ) < Real.pi := by
    have h := Real.pi_gt_d20
    norm_num at h ⊢
    linarith
  have hpiup : Real.pi < (31415927 / 10000000 : ℝ) := by
    have h := Real.pi_lt_d20
    norm_num at h ⊢
    linarith
  have hl : (4263803 / 10000000000 : ℝ) * u < 2 * Real.pi := by
    nlinarith
  have hr : 2 * Real.pi < (4263804 / 10000000000 : ℝ) * u := by
    nlinarith
  change (4263803 / 10000000000 : ℝ) < 2 * Real.pi / u ∧
    2 * Real.pi / u < (4263804 / 10000000000 : ℝ)
  exact ⟨(lt_div_iff₀ hu).mpr hl, (div_lt_iff₀ hu).mpr hr⟩

#print axioms E2605_explicit_scale_bounds
end GPT6Audit
