import FormalConjectures.Millennium.BSD
open WeierstrassCurve WeierstrassCurve.Affine HasseWeil
-- /solve step 1 (/impossible) probes: what the frozen statement really rests on
#print axioms EllipticCurveRank.mordell_weil
#check @HasseWeil.HasMeromorphicContinuation.unique
#check @WeierstrassCurve.LSeries
#print WeierstrassCurve.LSeries
#print WeierstrassCurve.LFunction
#check @HasseWeil.exists_hasMeromorphicContinuation
-- the close itself, shot 1
theorem close_s1 (E : Affine ℚ) [E.IsElliptic] : NumberField.WeakBSD E := by
  aesop
