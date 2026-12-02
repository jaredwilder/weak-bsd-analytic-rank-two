import ActualUniversalComplexHeat
import Mathlib
/-!
SOLVE campaign: new ALL-CURVES consequence of Claude/GPT universal Fricke
machine, using our unconditional far-out nonzero actual elliptic heat.

If ANY correct Fricke inversion law exists for an elliptic curve over Q,
its scalar epsilon is FORCED by mathematical involution to epsilon²=1,
hence epsilon=+1 or -1. No eigenform, modularity, or BSD used.
This gives a kernel-proof audit of the root-number sign constraint.
-/
namespace GPT6UniversalHeatTail
set_option maxHeartbeats 10000000
set_option maxRecDepth 20000

theorem actual_fricke_scalar_squares_to_one
    (W : WeierstrassCurve ℚ) (c : ℝ) (hc : 0 < c)
    (ε : ℂ)
    (hLaw : ∀ t:ℝ, 0 < t → FearlessUniversalMellin.heat W c (1/t) =
       ε * (t:ℂ)^2 * FearlessUniversalMellin.heat W c t) :
    ε^2 = 1 := by
  let T : ℝ := max 1 (Real.log 1000 / c)
  have hTpos : 0 < T := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
  have hTlog : Real.log 1000 / c ≤ T := le_max_right _ _
  have hNZ : FearlessUniversalMellin.heat W c T ≠ 0 :=
    universal_complex_heat_nonzero W c T hc hTlog
  have h1 := hLaw T hTpos
  have h2 := hLaw (1/T) (one_div_pos.mpr hTpos)
  have hTne : (T:ℂ) ≠ 0 := by exact_mod_cast hTpos.ne'
  have hinv : FearlessUniversalMellin.heat W c T =
       ε * ((1/T:ℝ):ℂ)^2 *
         (ε * (T:ℂ)^2 * FearlessUniversalMellin.heat W c T) := by
    have h2' : FearlessUniversalMellin.heat W c T =
        ε * ((1/T:ℝ):ℂ)^2 * FearlessUniversalMellin.heat W c (1/T) := by
      simpa only [one_div, inv_inv] using h2
    rw [h1] at h2'
    exact h2' 
  have hmul : FearlessUniversalMellin.heat W c T =
      ε^2 * FearlessUniversalMellin.heat W c T := by
    calc
      _ = ε * ((1/T:ℝ):ℂ)^2 *
          (ε * (T:ℂ)^2 * FearlessUniversalMellin.heat W c T) := hinv
      _ = ε^2 * FearlessUniversalMellin.heat W c T := by
        have hcast : ((1/T:ℝ):ℂ) = (T:ℂ)⁻¹ := by simp only [one_div, Complex.ofReal_inv]
        rw [hcast]
        field_simp
  have hzero : (ε^2-1) * FearlessUniversalMellin.heat W c T = 0 := by
    calc
      _ = ε^2 * FearlessUniversalMellin.heat W c T -
          FearlessUniversalMellin.heat W c T := by ring
      _ = 0 := sub_eq_zero.mpr hmul.symm
  have hs : ε^2-1=0 := (mul_eq_zero.mp hzero).resolve_right hNZ
  exact sub_eq_zero.mp hs

theorem actual_fricke_scalar_is_plus_or_minus_one
    (W : WeierstrassCurve ℚ) (c : ℝ) (hc : 0 < c)
    (ε : ℂ)
    (hLaw : ∀ t:ℝ, 0 < t → FearlessUniversalMellin.heat W c (1/t) =
       ε * (t:ℂ)^2 * FearlessUniversalMellin.heat W c t) :
    ε=1 ∨ ε=-1 := by
  have hh := actual_fricke_scalar_squares_to_one W c hc ε hLaw
  have hsq : ε^2 = (1:ℂ)^2 := by simpa using hh
  exact (sq_eq_sq_iff_eq_or_eq_neg).mp hsq

#print axioms actual_fricke_scalar_squares_to_one
#print axioms actual_fricke_scalar_is_plus_or_minus_one
end GPT6UniversalHeatTail
