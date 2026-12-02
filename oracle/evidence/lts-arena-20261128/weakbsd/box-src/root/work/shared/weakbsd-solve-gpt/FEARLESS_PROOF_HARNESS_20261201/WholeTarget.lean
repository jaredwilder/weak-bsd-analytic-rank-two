import CleanSearch
open FearlessUniversalCloseV3 FearlessUniversalFricke FearlessUniversalRankAttack
open Complex Filter Set MeasureTheory
set_option maxHeartbeats 1500000

theorem full_target_attempt :
    type_of% @WeierstrassCurve.Affine.Rat.weakBSD := by
  intro E hE
  clean_close 2 3000

audit_full_bsd full_target_attempt
