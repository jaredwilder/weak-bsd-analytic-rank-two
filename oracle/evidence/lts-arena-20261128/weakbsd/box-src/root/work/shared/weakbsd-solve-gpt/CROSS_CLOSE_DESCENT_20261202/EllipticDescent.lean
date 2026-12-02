import EllipticKummer
import DescentRank
/-! Genuine rank bound for elliptic rational points under explicit
two-prime Euler-system data in their actual H¹ representation.
No unspecified Kummer injection is a hypothesis. -/
namespace CrossCloseElliptic
open WeierstrassCurve WeierstrassCurve.Affine CrossCloseKummerFp CrossCloseDescent
variable {k K : Type} [Field k] [Field K] [Algebra k K]
  [DecidableEq k] [DecidableEq K] [IsGalois k K]
variable (E : Affine k)

theorem elliptic_rank_le_one_of_descent [Module.Finite ℤ (E.baseChange k).Point]
    {p : ℕ} [Fact p.Prime] {W P : Type}
    [AddCommGroup W] [Module (ZMod p) W]
    (hdiv : ∀ P : fixed (K ≃ₐ[k] K) (E.baseChange K).Point,
      ∃ Q : (E.baseChange K).Point, p • Q = P.val)
    (D : DescentData (ZMod p) (H (K ≃ₐ[k] K) (E.baseChange K).Point p) W P)
    (hlocal : ∀ x, rationalKummer E p hdiv x ∈ D.S) :
    Module.finrank ℤ (E.baseChange k).Point ≤ 1 := by
  let f : quotientMod (E.baseChange k).Point p → D.S :=
    fun x => ⟨rationalKummer E p hdiv x,hlocal x⟩
  apply rank_le_one_of_descent _ D f
  intro x y he
  exact rationalKummer_injective E p hdiv (congrArg Subtype.val he)

#print axioms elliptic_rank_le_one_of_descent
end CrossCloseElliptic
