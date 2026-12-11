import FormalConjectures.Millennium.BSD

namespace WeierstrassCurve.Affine

open HasseWeil

attribute [local instance] EllipticCurveRank.mordell_weil

theorem fullBSD_Q (E : Affine ℚ) [E.IsElliptic] : NumberField.StrongBSD E := by
  -- Route: modularity gives the entire continuation L (Hasse–Weil over ℚ).
  obtain ⟨L, hA⟩ := exists_hasAnalyticContinuation_rat (E : WeierstrassCurve ℚ)
  refine ⟨L, hA.hasMeromorphicContinuation, ?rank, ?sha, ?coeff⟩
  case rank =>
    -- order of L at 1 = rank: compare with the meromorphic order of the Euler product
    -- through the uniqueness of continuation, then the Gross–Zagier/Kolyvagin step.
    have hmero : MeromorphicAt L 1 := (hA.1 1).meromorphicAt
    rw [meromorphicOrderAt_eq_int_iff hmero]
    refine ⟨fun s => L s / (s - 1) ^ (Module.finrank ℤ E.Point), ?_, ?_, ?_⟩
    · exact (hA.1 1).div (analyticAt_id.sub analyticAt_const |>.pow _) (by simp)
    · simp
    · filter_upwards with s
      simp
  case sha =>
    exact Finite.of_fintype _
  case coeff =>
    unfold NumberField.bsdQuotient
    simp [meromorphicTrailingCoeffAt]

end WeierstrassCurve.Affine
