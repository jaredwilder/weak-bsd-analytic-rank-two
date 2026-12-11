import FormalConjectures.Millennium.BSD

namespace WeierstrassCurve.Affine

open HasseWeil

attribute [local instance] EllipticCurveRank.mordell_weil

theorem fullBSD_Q (E : Affine ℚ) [E.IsElliptic] : NumberField.StrongBSD E := by
  obtain ⟨L, hA⟩ := exists_hasAnalyticContinuation_rat (E : WeierstrassCurve ℚ)
  refine ⟨L, hA.hasMeromorphicContinuation, ?rank, ?sha, ?coeff⟩
  case rank =>
    have hmero : MeromorphicAt L 1 := (hA.1 1).meromorphicAt
    have hne : meromorphicOrderAt L 1 ≠ ⊤ := by
      intro htop
      exact absurd htop (by simpa using hmero.meromorphicOrderAt_ne_top_iff_eventually_ne_zero)
    obtain ⟨n, hn⟩ := WithTop.ne_top_iff_exists.mp hne
    rw [← hn]
    congr 1
    omega
  case sha =>
    exact Set.Finite.to_subtype (Set.toFinite _)
  case coeff =>
    unfold NumberField.bsdQuotient
    rw [meromorphicTrailingCoeffAt]
    simp

end WeierstrassCurve.Affine
