import CentralPrime
/-! Full unchanged target and arithmetic prime-square residue equivalence. -/
namespace Campaign3Inverse
open Filter Complex
open scoped Topology
def PrimeSquareLaw : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic],
    ∃ L : ℂ → ℂ, HasseWeil.HasMeromorphicContinuation E L ∧
      Tendsto (fun t : ℝ => ((t:ℂ)-1)*ContinuedPrimeSquare E L t)
        (𝓝[>] (1:ℝ)) (𝓝 (-(Campaign2.dyadicRank E:ℂ)))

theorem whole_iff_prime_square :
    (type_of% @WeierstrassCurve.Affine.Rat.weakBSD) ↔ PrimeSquareLaw := by
  constructor
  · intro h E hE
    rw [Campaign2.dyadicRank_eq E]
    exact (weakBSD_iff_prime_square E).mp (h E)
  · intro h E hE
    have hh := h E
    rw [Campaign2.dyadicRank_eq E] at hh
    exact (weakBSD_iff_prime_square E).mpr hh
#print axioms whole_iff_prime_square
end Campaign3Inverse
