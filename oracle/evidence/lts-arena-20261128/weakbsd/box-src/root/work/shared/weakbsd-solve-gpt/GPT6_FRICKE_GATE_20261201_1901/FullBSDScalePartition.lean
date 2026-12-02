import LargeScaleBSDRankZero
import FearlessUniversalCloseV3
/-!
EXACT original unrestricted rational weakBSD theorem decomposed by true
self-dual Fricke scale. This is NOT a proof of the open conjecture:
three serious external inputs are EXPLICIT, and no global Fricke
availability or small-scale arithmetic-rank comparison is assumed.

New analytic consequence: for every high scale c>=2, the entire
analytic work is automatically done and BSD reduces to MW rank=0.
For c<2, proof must use actual rank matching. In particular broad
proof search should not waste effort deriving high-scale central jets.
-/
namespace GPT6FrickeGate
open FearlessUniversalFricke
open Complex

set_option maxHeartbeats 10000000

def AllFrickeAvailability : Prop :=
  ∀ (E : WeierstrassCurve ℚ), E.IsElliptic →
    ∃ (c:ℝ) (ε:ℂ), 0<c ∧ ε≠0 ∧ FrickeLaw E c ε

def AllSmallScaleWeakBSD : Prop :=
  ∀ (E : WeierstrassCurve ℚ), E.IsElliptic →
    ∀ (c:ℝ) (ε:ℂ), 0<c → c<2 →
      FrickeLaw E c ε →
      WeierstrassCurve.Affine.NumberField.WeakBSD E.toAffine

def HighScaleArithmeticRankZero : Prop :=
  ∀ (E : WeierstrassCurve ℚ), E.IsElliptic →
    ∀ (c:ℝ) (ε:ℂ), 2≤c →
      FrickeLaw E c ε →
      Module.finrank ℤ E.toAffine.Point=0

theorem full_unrestricted_rational_BSD_of_scale_split
    (hFricke : AllFrickeAvailability)
    (hSmall : AllSmallScaleWeakBSD)
    (hHigh : HighScaleArithmeticRankZero) :
    type_of% @WeierstrassCurve.Affine.Rat.weakBSD := by
  intro E hE
  obtain ⟨c,ε,hc,he,hF⟩ := hFricke E hE
  by_cases hlt : c<2
  · exact hSmall E hE c ε hc hlt hF
  · have hge : 2≤c := le_of_not_gt hlt
    letI : E.IsElliptic := hE
    exact (large_scale_weakBSD_iff_MW_rank_zero E c hge ε hF).mpr
      (hHigh E hE c ε hge hF)

#print axioms full_unrestricted_rational_BSD_of_scale_split
end GPT6FrickeGate
