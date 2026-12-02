import FearlessGridWitness
open FearlessExplicitClose FearlessSquarefreeAnalytic

theorem fearless_rank3_final_attempt :
    WeierstrassCurve.Affine.NumberField.WeakBSD (W 2605).toAffine := by
  apply rank3_from_rank_one_theorem
  · exact?
  · exact?

#print axioms fearless_rank3_final_attempt
