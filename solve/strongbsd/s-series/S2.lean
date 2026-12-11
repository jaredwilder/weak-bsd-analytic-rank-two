import FormalConjectures.Millennium.BSD

namespace WeierstrassCurve.Affine

open HasseWeil

attribute [local instance] EllipticCurveRank.mordell_weil

theorem fullBSD_Q (E : Affine ℚ) [E.IsElliptic] : NumberField.StrongBSD E := by
  obtain ⟨L, hA⟩ := exists_hasAnalyticContinuation_rat (E : WeierstrassCurve ℚ)
  refine ⟨L, hA.hasMeromorphicContinuation, ?rank, ?sha, ?coeff⟩
  case rank =>
    have hmero : MeromorphicAt L 1 := (hA.1 1).meromorphicAt
    have hcast : ((Module.finrank ℤ E.Point : ℕ) : WithTop ℤ)
        = (((Module.finrank ℤ E.Point : ℕ) : ℤ) : WithTop ℤ) := rfl
    rw [hcast, meromorphicOrderAt_eq_int_iff hmero]
    refine ⟨fun s => L s / (s - 1) ^ (Module.finrank ℤ E.Point), ?_, ?_, ?_⟩
    · exact (hA.1 1).div ((analyticAt_id.sub analyticAt_const).pow _) (by simp)
    · simp
    · filter_upwards [self_mem_nhdsWithin] with s hs
      have : s - 1 ≠ 0 := sub_ne_zero.mpr hs
      field_simp
  case sha =>
    exact Finite.of_injective _ Subtype.val_injective
  case coeff =>
    unfold NumberField.bsdQuotient
    rw [meromorphicTrailingCoeffAt]
    simp

end WeierstrassCurve.Affine
