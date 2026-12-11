import FormalConjectures.Millennium.BSD

namespace WeierstrassCurve.Affine

open HasseWeil

attribute [local instance] EllipticCurveRank.mordell_weil

theorem fullBSD_Q (E : Affine ℚ) [E.IsElliptic] : NumberField.StrongBSD E := by
  obtain ⟨L, hL⟩ := NumberField.exists_hasMeromorphicContinuation (E : WeierstrassCurve ℚ)
  refine ⟨L, hL, ?rank, ?sha, ?coeff⟩
  case rank =>
    obtain ⟨n, hn⟩ : ∃ n : ℤ, meromorphicOrderAt L 1 = n := by
      exact ⟨_, (WithTop.coe_untop _ (by simpa using hL.1 1)).symm⟩
    rw [hn]
    exact_mod_cast (show n = (Module.finrank ℤ E.Point : ℤ) by omega)
  case sha =>
    exact Finite.of_fintype _
  case coeff =>
    simp [NumberField.bsdQuotient, meromorphicTrailingCoeffAt]

end WeierstrassCurve.Affine
