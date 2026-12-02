import CleanSearch
open FearlessHarness
set_option maxHeartbeats 1000000

theorem indexed_control (E : WeierstrassCurve ℚ) [E.IsElliptic] :
    FearlessUniversalRankAttack.index2 E =
      2 ^ Module.finrank ℤ E.toAffine.Point * FearlessUniversalRankAttack.torsion2 E := by
  clean_close 1 4000
audit_clean indexed_control

theorem scan_control (E : WeierstrassCurve ℚ) [E.IsElliptic] :
    FearlessUniversalRankAttack.index2 E =
      2 ^ Module.finrank ℤ E.toAffine.Point * FearlessUniversalRankAttack.torsion2 E := by
  clean_close_scan 1 4000
audit_clean scan_control

theorem finite_generation_control (E : WeierstrassCurve ℚ) [E.IsElliptic] :
    Module.Finite ℤ E.toAffine.Point := by
  clean_close 2 4000
audit_clean finite_generation_control

-- The admitted original theorem must not count as a proof of itself.
example (E : WeierstrassCurve ℚ) [E.IsElliptic] : True := by
  fail_if_success
    have h : WeierstrassCurve.Affine.NumberField.WeakBSD E.toAffine := by
      clean_close 1 4000
    trivial
  trivial

namespace GPTControl
axiom poison : False
theorem poisoned : False := poison
end GPTControl

example : True := by
  fail_if_success
    have h : False := by clean_close 1 4000
    trivial
  trivial
