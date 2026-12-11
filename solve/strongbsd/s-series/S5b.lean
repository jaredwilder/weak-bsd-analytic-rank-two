import FormalConjectures.Millennium.BSD

namespace WeierstrassCurve.Affine

open HasseWeil

attribute [local instance] EllipticCurveRank.mordell_weil

theorem fullBSD_Q (E : Affine ℚ) [E.IsElliptic] : NumberField.StrongBSD E := by
  obtain ⟨L, hA⟩ := exists_hasAnalyticContinuation_rat (E : WeierstrassCurve ℚ)
  have hM := hA.hasMeromorphicContinuation
  refine ⟨L, hM, ?_, ?_, ?_⟩
  · have := hM.unique hM
    norm_num [meromorphicOrderAt]
  · infer_instance
  · norm_num [NumberField.bsdQuotient, meromorphicTrailingCoeffAt]

end WeierstrassCurve.Affine
