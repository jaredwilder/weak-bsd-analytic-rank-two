import FearlessSemiprimeRank3
open FearlessSquarefreeAnalytic FearlessSemiprimeRank3
theorem fearless_rank3_attempt :
    WeierstrassCurve.Affine.NumberField.WeakBSD (W 2605).toAffine := by
  obtain ⟨c,hc,hv,hiff⟩ := E2605_odd_moments
  apply hiff.mpr
  constructor
  · exact?
  · exact?
#print axioms fearless_rank3_attempt
