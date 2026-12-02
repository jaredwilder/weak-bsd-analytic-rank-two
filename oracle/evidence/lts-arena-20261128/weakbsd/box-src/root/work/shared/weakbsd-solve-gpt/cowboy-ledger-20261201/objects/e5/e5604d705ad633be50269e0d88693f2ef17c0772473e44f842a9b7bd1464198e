import FormalConjectures.Millennium.BSD

/-! /solve step 7, kbk rapid round 1: first rung of the bridge lemma.
Mathlib's elliptic LFunction file (89 lines) has NO lemmas. Rung 1: the good-reduction case of
`localPolynomial` unfolds to `1 - a T + q T^2` with `a = q + 1 - #W~(k)`. -/

open Polynomial Classical

namespace WeierstrassCurve

theorem localPolynomial_of_good (R : Type*) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K] (W : WeierstrassCurve K)
    (h : (W.minimal R).HasGoodReduction R) :
    W.localPolynomial R =
      1 - C ((Nat.card (IsLocalRing.ResidueField R) : ℤ) + 1
              - Nat.card ((W.minimal R).reduction R).toAffine.Point) * X
        + C (Nat.card (IsLocalRing.ResidueField R) : ℤ) * X ^ 2 := by
  unfold localPolynomial
  simp only [h, if_true]

end WeierstrassCurve
