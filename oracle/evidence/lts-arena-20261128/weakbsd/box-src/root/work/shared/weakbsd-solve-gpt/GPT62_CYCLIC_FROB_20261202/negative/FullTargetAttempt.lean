import SixFrobenius
import K71FrobeniusCoset
import CM71Kummer
import FearlessUniversalCloseV3
import FearlessUniversalFricke
/-!
EXACT unchanged LeftToSolve universal rational weak BSD target.
We take a whole-theorem kernel shot using the newest Claude Fricke and
Mellin moment machinery, without assuming the missing universal
transform law or arbitrary-rank moment law.
Expected rejection is evidence of genuine remaining mathematical gaps,
not a BSD proof.
-/
namespace GPT62NightWhole
open FearlessUniversalCloseV3 FearlessUniversalFricke

theorem full_unrestricted_rational_BSD :
    type_of% @WeierstrassCurve.Affine.Rat.weakBSD := by
  intro E hE
  have hFricke :
      ∃ (c:ℝ) (ε:ℂ), 0<c ∧ ε≠0 ∧ FearlessUniversalFricke.FrickeLaw E c ε := by
    aesop
  obtain ⟨c,ε,hc,he,hF⟩ := hFricke
  have hvan : ∀ j<Module.finrank ℤ E.toAffine.Point,
      FearlessUniversalCloseV3.moment E c j = 0 := by
    aesop
  have hne : FearlessUniversalCloseV3.moment E c
      (Module.finrank ℤ E.toAffine.Point) ≠ 0 := by
    aesop
  exact rank_law_of_moments E c hc ε he hF hvan hne

#print axioms full_unrestricted_rational_BSD
end GPT62NightWhole
