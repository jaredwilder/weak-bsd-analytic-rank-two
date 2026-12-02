import FearlessE41Final
open FearlessE41Wire Set MeasureTheory
-- Direct attack on the remaining two specific moment obligations.
theorem e41_unconditional_attempt :
    WeierstrassCurve.Affine.NumberField.WeakBSD E41T.E41Q.toAffine := by
  apply FearlessE41Final.E41_weakBSD_of_two_moments
  · exact?
  · exact?

-- The unrestricted original target remains open.
theorem whole_target : type_of% @WeierstrassCurve.Affine.Rat.weakBSD := by
  exact?
