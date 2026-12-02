import Mathlib
/-!
SOLVE 2026-12-01: kernel-verified real interval arithmetic envelope
used by the E2605/M3 exact external certificate.
The bilinear rectangle's extreme values occur at the corners,
including the critical case where the theta heat kernel changes sign.
This fact is the linchpin of the fast rigorous interval enclosure.
-/
namespace GPT6Close

/-- Bilinear interval enclosure: when a≤w≤b, c≤f≤d and 0≤a,
the product w*f lies within the minimum and maximum of the FOUR
corner products. Handles f<0 (essential for E2605). -/
theorem signed_product_corner_enclosure
    (a b c d w f : ℝ)
    (ha : 0 ≤ a) (hab : a ≤ b)
    (haw : a ≤ w) (hwb : w ≤ b)
    (hcf : c ≤ f) (hfd : f ≤ d) :
    min (min (a*c) (a*d)) (min (b*c) (b*d)) ≤ w*f ∧
    w*f ≤ max (max (a*c) (a*d)) (max (b*c) (b*d)) := by
  have hw0 : 0 ≤ w := ha.trans haw
  constructor
  · rcases le_or_gt 0 c with hc | hc
    · have hf0 : 0 ≤ f := hc.trans hcf
      have hA : a*c ≤ a*f := mul_le_mul_of_nonneg_left hcf ha
      have hB : a*f ≤ w*f := mul_le_mul_of_nonneg_right haw hf0
      exact (min_le_of_left_le (min_le_left _ _)).trans (hA.trans hB)
    · have hA : w*c ≤ w*f := mul_le_mul_of_nonneg_left hcf hw0
      have hB : b*c ≤ w*c :=
        mul_le_mul_of_nonpos_right hwb hc.le
      exact (min_le_of_right_le (min_le_left _ _)).trans (hB.trans hA)
  · rcases le_or_gt 0 d with hd | hd
    · have hA : w*f ≤ w*d := mul_le_mul_of_nonneg_left hfd hw0
      have hB : w*d ≤ b*d := mul_le_mul_of_nonneg_right hwb hd
      exact (hA.trans hB).trans
        (le_max_of_le_right (le_max_right _ _))
    · have hA : w*f ≤ w*d := mul_le_mul_of_nonneg_left hfd hw0
      have hB : w*d ≤ a*d :=
        mul_le_mul_of_nonpos_right haw hd.le
      exact (hA.trans hB).trans
        (le_max_of_le_left (le_max_right _ _))

#print axioms signed_product_corner_enclosure
end GPT6Close
