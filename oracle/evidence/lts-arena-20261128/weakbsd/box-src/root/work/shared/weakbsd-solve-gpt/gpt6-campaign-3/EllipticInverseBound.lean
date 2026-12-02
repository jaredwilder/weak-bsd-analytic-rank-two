import EllipticTenth
import Mathlib
/-!
SOLVE campaign: explicit uniform lower magnitude bounds, supporting
safe division by E.LSeries in analytic logarithm arguments.
These do not extend the zero-free region to the critical point.
-/
namespace GPT6Campaign3
open Complex

theorem elliptic_lower_norm_five
    (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic]
    (s : ℂ) (hs : (5:ℝ) ≤ s.re) :
    (1/2:ℝ) < ‖E.LSeries s‖ := by
  have hd := elliptic_uniform_disk_five E s hs
  have htri := norm_add_le
    (E.LSeries s) (1 - E.LSeries s)
  have he : ‖(E.LSeries s) + (1 - E.LSeries s)‖ = 1 := by
    have hh : E.LSeries s + (1 - E.LSeries s) = 1 := by ring
    rw [hh]
    simp
  rw [he, norm_sub_rev] at htri
  linarith

theorem elliptic_lower_norm_six
    (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic]
    (s : ℂ) (hs : (6:ℝ) ≤ s.re) :
    (9/10:ℝ) < ‖E.LSeries s‖ := by
  have hd := elliptic_uniform_disk_tenth E s hs
  have htri := norm_add_le
    (E.LSeries s) (1 - E.LSeries s)
  have he : ‖(E.LSeries s) + (1 - E.LSeries s)‖ = 1 := by
    have hh : E.LSeries s + (1 - E.LSeries s) = 1 := by ring
    rw [hh]
    simp
  rw [he, norm_sub_rev] at htri
  linarith

#print axioms elliptic_lower_norm_five
#print axioms elliptic_lower_norm_six
end GPT6Campaign3
