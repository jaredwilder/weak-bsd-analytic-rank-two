import FearlessMomentCapControls
import FearlessTwoSpectralTests
import FastSearch
/-! Unchanged full-target attempt through the fast path. -/
set_option maxHeartbeats 1500000
set_option maxRecDepth 10000
theorem fearless_harness_full :
    type_of% @WeierstrassCurve.Affine.Rat.weakBSD := by
  intro E hE
  fast_close 2 300
audit_full_bsd fearless_harness_full
