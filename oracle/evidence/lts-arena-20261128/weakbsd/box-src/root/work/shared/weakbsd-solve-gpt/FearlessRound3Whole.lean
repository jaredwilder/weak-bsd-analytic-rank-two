import FearlessCorrectedModularity
import FearlessDeflation
import FearlessSeparator
/-! Full unrestricted target attempt: the corrected modularity statement,
not the false admitted normalization, and the actual central-moment bridge. -/
namespace FearlessRound3
open MeasureTheory Filter Set
open scoped Topology

theorem whole_target : type_of% @WeierstrassCurve.Affine.Rat.weakBSD := by
  apply FearlessMomentShot.whole_from_separator
  intro E hE
  have hm : FearlessCorrectedModularity.CorrectModularity := by
    exact?
  obtain ⟨L,hL⟩ := FearlessCorrectedModularity.all_continuations hm E
  refine ⟨L,hL,?_,?_⟩
  · intro j hj
    exact?
  · exact?

#print axioms whole_target
end FearlessRound3
