import FearlessMomentCapControls
import FearlessTwoSpectralTests
import FastSearch
open FearlessHarness
set_option maxHeartbeats 1000000
theorem fast_index_control (E : WeierstrassCurve ℚ) [E.IsElliptic] :
    FearlessUniversalRankAttack.index2 E =
      2 ^ Module.finrank ℤ E.toAffine.Point * FearlessUniversalRankAttack.torsion2 E := by
  fast_close 1 150
audit_clean fast_index_control
theorem fast_mw_control (E : WeierstrassCurve ℚ) [E.IsElliptic] :
    Module.Finite ℤ E.toAffine.Point := by
  fast_close 1 150
audit_clean fast_mw_control
