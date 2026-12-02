import FearlessSquarefreeMoments
import FearlessE2605Rank
/-! An actual composite twist beyond rank two, with analytic continuation. -/
namespace FearlessFamilyRank3
open FearlessSquarefreeAnalytic
theorem curve :
    let E := FearlessE2605.E2605R.E
    3 ≤ Module.finrank ℤ E.Point ∧
      ∃ L : ℂ → ℂ, HasseWeil.HasAnalyticContinuation E L := by
  dsimp only
  refine ⟨FearlessE2605Rank.rank_at_least_three,?_⟩
  have hs : Squarefree (2605:ℕ) := by
    rw [show (2605:ℕ) = 5 * 521 by norm_num]
    have hp : Nat.Prime 521 := by norm_num
    have hq : Nat.Prime 5 := by norm_num
    exact (Nat.squarefree_mul_iff.mpr ⟨by decide,hq.squarefree,hp.squarefree⟩)
  exact continuation 2605 (by decide) (by decide) hs (by decide)
#print axioms curve
end FearlessFamilyRank3
