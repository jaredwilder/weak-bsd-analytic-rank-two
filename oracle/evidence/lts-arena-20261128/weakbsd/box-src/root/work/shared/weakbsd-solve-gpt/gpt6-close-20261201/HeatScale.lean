import FearlessUniversalMellin
import Mathlib
/-!
SOLVE 2026-12-01.
A true parameter change identity for the ACTUAL rational elliptic heat
kernel, and its Mellin transform. It is an exact equality of infinite
series, no truncation and no assumed modularity.
-/
namespace GPT6Close
open Complex

theorem elliptic_heat_scale
    (W : WeierstrassCurve ℚ) (c₁ c₂ t : ℝ)
    (hc₂ : c₂ ≠ 0) :
    FearlessUniversalMellin.heat W c₁ t =
      FearlessUniversalMellin.heat W c₂ ((c₁ / c₂) * t) := by
  unfold FearlessUniversalMellin.heat
  apply tsum_congr
  intro k
  have he : -(c₂ * ((k + 1 : ℕ) : ℝ) * (c₁ / c₂ * t)) =
      -(c₁ * ((k + 1 : ℕ) : ℝ) * t) := by
    field_simp
  simp only [Nat.cast_add, Nat.cast_one] at he
  rw [←he]

theorem elliptic_heat_mellin_scale
    (W : WeierstrassCurve ℚ) (c₁ c₂ : ℝ)
    (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) (s : ℂ) :
    mellin (FearlessUniversalMellin.heat W c₁) s =
      (↑(c₁ / c₂) : ℂ) ^ (-s) *
        mellin (FearlessUniversalMellin.heat W c₂) s := by
  have hscale : (FearlessUniversalMellin.heat W c₁) =
      fun t => FearlessUniversalMellin.heat W c₂ ((c₁ / c₂) * t) :=
    funext (fun t => elliptic_heat_scale W c₁ c₂ t hc₂.ne')
  rw [hscale]
  have h := mellin_comp_mul_left
    (FearlessUniversalMellin.heat W c₂) s (div_pos hc₁ hc₂)
  simpa only [smul_eq_mul] using h

#print axioms elliptic_heat_scale
#print axioms elliptic_heat_mellin_scale
end GPT6Close
