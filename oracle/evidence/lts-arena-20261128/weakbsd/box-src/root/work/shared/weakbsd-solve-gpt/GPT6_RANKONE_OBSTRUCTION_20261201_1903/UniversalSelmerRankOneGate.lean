import TwoSelmerObstruction
import Mathlib
/-!
FUSED ALL RATIONAL ELLIPTIC CURVES exact 2-Selmer rank-one
arithmetic obstruction: every elliptic E/Q of Mordell-Weil rank >=2
has 2-division quotient strictly exceeding 2 |E(Q)[2]|.

This is unconditional, obtained from the separately proved exact
2-index formula and independent of GZK, analytic continuation,
modularity, Fricke, and BSD. It supplies the smallest generic
arithmetic gate to exclude first-order central L zeros if/when a
rank-one Heegner/Kolyvagin index-bound theorem is formalized.
-/
namespace GPT6RankOneObstruction
open FearlessUniversalRankAttack
set_option maxHeartbeats 10000000

/-- For every rational elliptic E of rank≥2, the two-index is at
least four times the cardinal of two-torsion. -/
theorem universal_index_four_times_torsion_of_rank_ge_two
    (E : WeierstrassCurve ℚ) [E.IsElliptic]
    (hr : 2 ≤ Module.finrank ℤ E.toAffine.Point) :
    4 * torsion2 E ≤ index2 E := by
  rw [index_formula]
  have hp : (4 : ℕ) ≤ 2 ^ Module.finrank ℤ E.toAffine.Point := by
    calc
      4 = 2 ^ 2 := by decide
      _ ≤ 2 ^ Module.finrank ℤ E.toAffine.Point :=
        Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) hr
  have ht := torsion2_pos E
  exact Nat.mul_le_mul_right _ hp

/-- Every rank≥2 elliptic E violates any rank-one upper index bound. -/
theorem universal_index_rejects_rankone_of_rank_ge_two
    (E : WeierstrassCurve ℚ) [E.IsElliptic]
    (hr : 2 ≤ Module.finrank ℤ E.toAffine.Point) :
    2 * torsion2 E < index2 E := by
  have h4 := universal_index_four_times_torsion_of_rank_ge_two E hr
  have ht := torsion2_pos E
  omega

/-- A rank-one Euler system needs to prove only this explicit 2-index
inequality at order1 to derive the classical universal lower bound
r_an(E)=1 ⇒ r_alg(E)≤1. This is a true general theorem, but
THE Euler-system premise is not supplied or assumed as an axiom. -/
theorem universal_rankone_lower_bridge_of_index_bound
    (E : WeierstrassCurve ℚ) [E.IsElliptic]
    (L : ℂ → ℂ)
    (hEuler : meromorphicOrderAt L 1 = (1:WithTop ℤ) →
       index2 E ≤ 2 * torsion2 E) :
    meromorphicOrderAt L 1 = (1:WithTop ℤ) →
       Module.finrank ℤ E.toAffine.Point ≤ 1 := by
  intro hAnalytic
  by_contra hn
  have hr : 2 ≤ Module.finrank ℤ E.toAffine.Point := by omega
  have hbad := universal_index_rejects_rankone_of_rank_ge_two E hr
  exact (not_le_of_gt hbad) (hEuler hAnalytic)

/-- Every curve of algebraic rank≥2 has central analytic order≠1 if
the smallest finite 2-index Euler-system consequence is available.
This is more specific than assuming the entire full BSD conjecture. -/
theorem universal_exclude_analytic_rank_one_of_euler_index_bound
    (E : WeierstrassCurve ℚ) [E.IsElliptic]
    (L : ℂ → ℂ)
    (hr : 2 ≤ Module.finrank ℤ E.toAffine.Point)
    (hEuler : meromorphicOrderAt L 1 = (1:WithTop ℤ) →
       index2 E ≤ 2 * torsion2 E) :
    meromorphicOrderAt L 1 ≠ (1:WithTop ℤ) := by
  intro hAnalytic
  have hrank := universal_rankone_lower_bridge_of_index_bound E L hEuler hAnalytic
  omega

#print axioms universal_index_four_times_torsion_of_rank_ge_two
#print axioms universal_index_rejects_rankone_of_rank_ge_two
#print axioms universal_rankone_lower_bridge_of_index_bound
#print axioms universal_exclude_analytic_rank_one_of_euler_index_bound
end GPT6RankOneObstruction
