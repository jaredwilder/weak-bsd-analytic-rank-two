import UniversalSelmerRankOneGate
import K5000FirstMomentOnly
import K5000OrderDichotomy
/-!
SOLVE campaign: DIRECT smallest arithmetic obstruction after the
UNCONDITIONAL E2605 K5000 128-panel third-Mellin-moment certificate.

For the ACTUAL E2605, the fully proved rank-three calculation implies
the 2-division quotient has index 8*|E[2]|. This is incompatible with
the 2*|E[2]| rank-one Euler-system upper index bound.

We rigorously compose this arithmetic obstruction with the NEW
analytic order dichotomy (actual order 1 OR 3), so proving just the
narrow rank-one 2-Selmer index consequence will establish E2605 weak
BSD. This is a much smaller arithmetic front than all Gross-Zagier-
Kolyvagin, but it is still an EXPLICIT unproved implication.

NO GZK axiom, no sorry, no floating numeric oracle.
-/
namespace GPT6EulerGate
open FearlessSquarefreeAnalytic FearlessClose2605Final
open FearlessUniversalRankAttack GPT6HardClose GPT6RankOneObstruction
open Complex

set_option maxHeartbeats 10000000
set_option maxRecDepth 20000

private theorem E2605_is_elliptic :
    (W 2605).IsElliptic := by
  change (⟨0,0,0,-((2605:ℚ)^2),0⟩ : WeierstrassCurve ℚ).IsElliptic
  infer_instance

theorem E2605_exact_twodivision_index :
    index2 (W 2605) = 8 * torsion2 (W 2605) := by
  letI : (W 2605).IsElliptic := E2605_is_elliptic
  rw [index_formula, FearlessClose2605Final.rank_exact]
  norm_num

theorem E2605_twodivision_index_excludes_rankone_ceiling :
    2 * torsion2 (W 2605) < index2 (W 2605) := by
  letI : (W 2605).IsElliptic := E2605_is_elliptic
  rw [E2605_exact_twodivision_index]
  have hp := torsion2_pos (W 2605)
  omega

/-- Focused open arithmetic target: central analytic order one must
imply |E(Q)/2E(Q)| <= 2|E(Q)[2]| for this ONE explicit curve. The
modern Gross-Zagier--Kolyvagin rank-one theory yields it, but it is
NOT currently a theorem in the pinned Lean environment. -/
def E2605RankOneEulerIndexBound : Prop :=
  meromorphicOrderAt FearlessExplicitClose.L 1 = (1:WithTop ℤ) →
    index2 (W 2605) ≤ 2 * torsion2 (W 2605)

/-- TRUE clean reduction to a ONE-SCALAR-ORDER, ONE-INDEX
Euler-system inequality. The entire E2605 genuine CM Fourier,
K5000 signed panels, positive third-moment analytic derivative,
and rank-three algebraic arithmetic are already discharged. -/
theorem E2605_weakBSD_of_rankone_Euler_index_bound
    (hEuler : E2605RankOneEulerIndexBound) :
    WeierstrassCurve.Affine.NumberField.WeakBSD (W 2605).toAffine := by
  letI : (W 2605).IsElliptic := E2605_is_elliptic
  have hRank : 2 ≤ Module.finrank ℤ (W 2605).toAffine.Point := by
    rw [FearlessClose2605Final.rank_exact]
    norm_num
  have hNotOne : meromorphicOrderAt FearlessExplicitClose.L 1 ≠
      (1:WithTop ℤ) :=
    universal_exclude_analytic_rank_one_of_euler_index_bound
      (W 2605) FearlessExplicitClose.L hRank hEuler
  obtain hOne | hThree :=
    GPT6HardClose.E2605_explicit_meromorphic_order_one_or_three
  · exact False.elim (hNotOne hOne)
  · refine ⟨FearlessExplicitClose.L,
      FearlessExplicitClose.continuation.hasMeromorphicContinuation, ?_⟩
    rw [FearlessClose2605Final.rank_exact]
    exact hThree

#print axioms E2605_exact_twodivision_index
#print axioms E2605_twodivision_index_excludes_rankone_ceiling
#print axioms E2605_weakBSD_of_rankone_Euler_index_bound
end GPT6EulerGate
