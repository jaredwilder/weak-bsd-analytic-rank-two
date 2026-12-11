
namespace WeierstrassCurve.Affine

open HasseWeil

attribute [local instance] mordell_weil_Q

theorem fullBSD_Q (E : Affine ℚ) [E.IsElliptic] : NumberField.StrongBSD E := by
  obtain ⟨L, hA⟩ := exists_hasAnalyticContinuation_rat (E : WeierstrassCurve ℚ)
  have hM : HasMeromorphicContinuation E L := hA.hasMeromorphicContinuation
  have hweak : NumberField.WeakBSD E :=
    weakBSD_rank_one_of_descent E ⟨L, hM, hA.1 1, ?ord⟩ ?pos ?T2 ?card ?tors ?desc
  obtain ⟨L', hM', hord'⟩ := hweak
  have hLL : meromorphicOrderAt L 1 = meromorphicOrderAt L' 1 := by
    exact meromorphicOrderAt_congr (HasMeromorphicContinuation.unique hM hM' 1)
  refine ⟨L, hM, hLL.trans hord', ?sha, ?coeff⟩
  case sha =>
    infer_instance
  case coeff =>
    unfold NumberField.bsdQuotient
    rw [meromorphicTrailingCoeffAt]
    simp

end WeierstrassCurve.Affine

#print axioms WeierstrassCurve.Affine.fullBSD_Q
