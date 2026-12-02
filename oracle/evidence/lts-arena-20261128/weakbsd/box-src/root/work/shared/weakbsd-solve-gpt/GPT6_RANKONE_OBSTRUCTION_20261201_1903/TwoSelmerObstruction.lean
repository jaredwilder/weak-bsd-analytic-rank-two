import CyclicQuotient
import FearlessUniversalRankAttack
import Mathlib
/-!
The rank-three E2605's 2-division quotient exceeds the maximum
rank-one Heegner/Kolyvagin bound by a factor FOUR. The algebraic
inequalities are UNCONDITIONAL and kernel-checked from the exact
Mordell--Weil rank3 theorem. The rank-one analytic => index bound
is NOT proved here: it is the missing Euler-system mathematics.

This produces an exact, small, finite-index target for an arithmetic
Euler-system formalizer without assuming the full GZK theorem.
-/
namespace GPT6RankOneObstruction
open FearlessSquarefreeAnalytic FearlessUniversalRankAttack
set_option maxHeartbeats 10000000

private instance : (W 2605).IsElliptic := by
  have he : W 2605 = (⟨0,0,0,-6786025,0⟩ : WeierstrassCurve ℚ) := by
    ext <;> norm_num [FearlessSquarefreeCoeff.EnQ]
  rw [he]
  infer_instance

/-- The actual two-division quotient for E2605(Q) is 8 times its
2-torsion kernel size. This is a genuine exact arithmetic identity. -/
theorem E2605_two_index_is_eight_times_torsion :
    index2 (W 2605) = 8 * torsion2 (W 2605) := by
  rw [index_formula, FearlessClose2605Final.rank_exact]
  norm_num

/-- Unconditional exclusion: the rank-one upper index bound is false
for the actual E2605 curve, by a factor four. -/
theorem E2605_two_index_exceeds_rankone_bound :
    2 * torsion2 (W 2605) < index2 (W 2605) := by
  rw [E2605_two_index_is_eight_times_torsion]
  have hp := torsion2_pos (W 2605)
  omega

/-- ONE finite arithmetic consequence of rank-one Euler-system methods
would force the actual Hasse-Weil first moment to vanish. The missing
input is EXPLICIT, and no numerical approximations are involved. -/
theorem E2605_first_moment_zero_of_rankone_two_index_bound
    (hEuler : FearlessExplicitClose.H 1 ≠ 0 →
       index2 (W 2605) ≤ 2 * torsion2 (W 2605)) :
    FearlessExplicitClose.H 1 = 0 := by
  by_contra hn
  have h := hEuler hn
  exact not_le.mpr E2605_two_index_exceeds_rankone_bound h

/-- The actual special E2605 BSD goal reduces to the ONE rank-one
2-division index implication, a concrete and potentially smaller
formalization target than the whole Gross--Zagier--Kolyvagin theorem.
It is still conditional and NOT a universal BSD proof. -/
theorem E2605_weakBSD_of_rankone_two_index_bound
    (hEuler : FearlessExplicitClose.H 1 ≠ 0 →
       index2 (W 2605) ≤ 2 * torsion2 (W 2605)) :
    WeierstrassCurve.Affine.NumberField.WeakBSD (W 2605).toAffine := by
  exact (GPT6HardClose.E2605_weakBSD_iff_exact_first_half_Mellin_moment_zero).mpr
    (E2605_first_moment_zero_of_rankone_two_index_bound hEuler)

#print axioms E2605_two_index_is_eight_times_torsion
#print axioms E2605_two_index_exceeds_rankone_bound
#print axioms E2605_first_moment_zero_of_rankone_two_index_bound
#print axioms E2605_weakBSD_of_rankone_two_index_bound
end GPT6RankOneObstruction
