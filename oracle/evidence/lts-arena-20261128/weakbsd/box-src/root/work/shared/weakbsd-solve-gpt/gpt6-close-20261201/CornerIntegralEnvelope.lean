import CornerEnvelope
import Mathlib
/-!
SOLVE 2026-12-01: kernel-checked analytical underpinning for the
E2605/M3 exact external interval certificate.

For two positive/negative monotone coefficient sums and an increasing
nonnegative weight, their product on a finite subinterval lies between
the four endpoint corner products. Integrating preserves the
explicit rational endpoint enclosure. Sign-changing heat sums ARE
handled, not incorrectly assumed nonnegative.
-/
namespace GPT6Close
open MeasureTheory Set

theorem signed_product_integral_corner_enclosure
    (l r a b c d : ℝ) (w f : ℝ → ℝ)
    (hlr : l ≤ r) (ha : 0 ≤ a) (hab : a ≤ b)
    (hInt : IntegrableOn (fun u => w u * f u) (Icc l r))
    (hw : ∀ u ∈ Icc l r, a ≤ w u ∧ w u ≤ b)
    (hf : ∀ u ∈ Icc l r, c ≤ f u ∧ f u ≤ d) :
    (r-l) * (min (min (a*c) (a*d)) (min (b*c) (b*d))) ≤
      ∫ u in Icc l r, w u * f u ∧
    (∫ u in Icc l r, w u * f u) ≤
      (r-l) * (max (max (a*c) (a*d)) (max (b*c) (b*d))) := by
  let L : ℝ := min (min (a*c) (a*d)) (min (b*c) (b*d))
  let U : ℝ := max (max (a*c) (a*d)) (max (b*c) (b*d))
  have hfinite : volume (Icc l r) ≠ ⊤ := by
    rw [Real.volume_Icc]
    exact ENNReal.ofReal_ne_top
  have hL : IntegrableOn (fun _ : ℝ => L) (Icc l r) :=
    integrableOn_const hfinite
  have hU : IntegrableOn (fun _ : ℝ => U) (Icc l r) :=
    integrableOn_const hfinite
  have hLow : ∀ᵐ u ∂(volume.restrict (Icc l r)), L ≤ w u * f u := by
    filter_upwards [ae_restrict_mem measurableSet_Icc] with u hu
    exact (signed_product_corner_enclosure a b c d (w u) (f u)
      ha hab (hw u hu).1 (hw u hu).2 (hf u hu).1 (hf u hu).2).1
  have hHigh : ∀ᵐ u ∂(volume.restrict (Icc l r)), w u * f u ≤ U := by
    filter_upwards [ae_restrict_mem measurableSet_Icc] with u hu
    exact (signed_product_corner_enclosure a b c d (w u) (f u)
      ha hab (hw u hu).1 (hw u hu).2 (hf u hu).1 (hf u hu).2).2
  have hvol : volume.real (Icc l r) = r-l := by
    rw [Measure.real_def, Real.volume_Icc, ENNReal.toReal_ofReal]
    exact sub_nonneg.mpr hlr
  have hLo := integral_mono_ae hL.integrable hInt.integrable hLow
  have hHi := integral_mono_ae hInt.integrable hU.integrable hHigh
  rw [setIntegral_const] at hLo hHi
  simp only [smul_eq_mul, hvol] at hLo hHi
  exact ⟨hLo,hHi⟩

#print axioms signed_product_integral_corner_enclosure
end GPT6Close
