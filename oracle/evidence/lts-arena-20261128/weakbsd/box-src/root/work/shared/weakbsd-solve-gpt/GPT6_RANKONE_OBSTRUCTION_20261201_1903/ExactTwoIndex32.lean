import UniversalSelmerRankOneGate
import FearlessE2605Rank
import Mathlib
/-!
SHARP EXACT 2-DESCENT CARDINAL FOR E2605. The original 32 explicit
rational descent cosets plus the original bounded two-torsion are
combined with the *new* exact index formula to prove the precise
finite group cardinal |E2605(Q)/2E2605(Q)|=32, |E2605(Q)[2]|=4.
This is actual arithmetic, no BSD or analytic rank assumptions.
-/
namespace GPT6RankOneObstruction
open FearlessSquarefreeAnalytic FearlessUniversalRankAttack
open FearlessE2605.E2605R
set_option maxHeartbeats 10000000
set_option maxRecDepth 20000

private theorem model_eq : (W 2605).toAffine = FearlessE2605.E2605R.E := by
  change (⟨0,0,0,-((2605:ℚ)^2),0⟩ : WeierstrassCurve ℚ).toAffine =
    (⟨0,0,0,-6786025,0⟩ : WeierstrassCurve ℚ).toAffine
  norm_num

private theorem model_torsion2_le_four : torsion2 (W 2605) ≤ 4 := by
  unfold torsion2
  rw [model_eq]
  exact FearlessE2605Rank.torsion_two_card_le

private theorem model_index_ge_thirtytwo : 32 ≤ index2 (W 2605) := by
  unfold index2
  rw [model_eq]
  exact FearlessE2605Rank.quotient_card_lower

/-- The order-two kernel of the actual E2605 rational point group
has exactly four elements, not merely at most four. -/
theorem E2605_exact_two_torsion_card : torsion2 (W 2605) = 4 := by
  have hidx := model_index_ge_thirtytwo
  have ht := model_torsion2_le_four
  rw [E2605_two_index_is_eight_times_torsion] at hidx
  omega

/-- The actual Mordell-Weil 2-Selmer *quotient* (not the Selmer group)
contains exactly 32 cosets, fully Lean kernel certified. -/
theorem E2605_exact_twodivision_quotient_card : index2 (W 2605) = 32 := by
  rw [E2605_two_index_is_eight_times_torsion, E2605_exact_two_torsion_card]

/-- Strong explicit mismatch against rank-one image: |E/2E|=32,
while rank-one upper index bound is 2|E[2]|=8. -/
theorem E2605_rank_one_quotient_ceiling_is_eight :
    2*torsion2 (W 2605) = 8 ∧
    index2 (W 2605) = 32 := by
  constructor
  · simp [E2605_exact_two_torsion_card]
  · exact E2605_exact_twodivision_quotient_card

#print axioms E2605_exact_two_torsion_card
#print axioms E2605_exact_twodivision_quotient_card
#print axioms E2605_rank_one_quotient_ceiling_is_eight
end GPT6RankOneObstruction
