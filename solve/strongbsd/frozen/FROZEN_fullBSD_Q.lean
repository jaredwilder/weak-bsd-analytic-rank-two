import Pre

namespace WeierstrassCurve.Affine

/-- FROZEN 2026-12-11 (reactivated /solve): full strong BSD over ℚ, FormalConjectures definition. -/
theorem fullBSD_Q (E : Affine ℚ) [E.IsElliptic] : NumberField.StrongBSD E := by
  exact?
