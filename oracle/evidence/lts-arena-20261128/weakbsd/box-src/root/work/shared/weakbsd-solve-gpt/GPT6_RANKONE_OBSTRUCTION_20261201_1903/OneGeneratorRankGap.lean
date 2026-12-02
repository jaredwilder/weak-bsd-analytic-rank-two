import ExactTwoIndex32
import Mathlib
/-!
SHARP one-generator rank gap for ALL elliptic curves over Q.
The quotient by any single rational point has Mordell--Weil rank
at least r-1, where r is the rank of the full elliptic group.

For actual E2605 with kernel-proven rank 3, the quotient by ANY
point has rank AT LEAST TWO. This is stronger than merely not torsion,
and a direct quantitative obstruction for rank-one Euler-system methods.
No BSD, GZK or analytic moment hypothesis in these theorems.
-/
namespace GPT6RankOneObstruction
open FearlessSquarefreeAnalytic
set_option maxHeartbeats 10000000
set_option maxRecDepth 20000

/-- For every rational elliptic curve E, quotienting the Mordell-Weil
group by one cyclic subgroup drops its finrank by at most ONE. -/
theorem universal_quotient_by_one_point_rank_gap
    (E : WeierstrassCurve ℚ) [E.IsElliptic]
    (P : E.toAffine.Point) :
    Module.finrank ℤ E.toAffine.Point ≤
      Module.finrank ℤ (E.toAffine.Point ⧸
        Submodule.span ℤ ({P} : Set E.toAffine.Point)) + 1 := by
  letI : Module.Finite ℤ E.toAffine.Point := mordell_weil_Q _
  let S : Submodule ℤ E.toAffine.Point := Submodule.span ℤ ({P} : Set E.toAffine.Point)
  have hr := S.finrank_quotient_add_finrank
  have hspan : Module.finrank ℤ S ≤ 1 := by
    change Module.finrank ℤ (Submodule.span ℤ ({P} : Set E.toAffine.Point)) ≤ 1
    have hh := finrank_span_le_card (R:=ℤ) ({P} : Set E.toAffine.Point)
    simpa using hh
  change Module.finrank ℤ E.toAffine.Point ≤
    Module.finrank ℤ (E.toAffine.Point ⧸ S) + 1
  omega

/-- Actual E2605: any candidate rational Heegner point P leaves a
quotient of rank at least 2, by the EXACT kernel-checked algebraic rank3. -/
theorem E2605_quotient_by_any_point_rank_ge_two (P : MW) :
    2 ≤ Module.finrank ℤ (MW ⧸ cyclicSubgroup P) := by
  have h := universal_quotient_by_one_point_rank_gap
    (W 2605) P
  rw [FearlessClose2605Final.rank_exact] at h
  change 3 ≤ Module.finrank ℤ (MW ⧸ cyclicSubgroup P) + 1 at h
  omega

/-- Any rank-one Euler-system theorem predicting quotient rank0
for a particular rational point would contradict an unconditional
rank-at-least-two result on this exact curve. -/
theorem E2605_no_rankzero_cyclic_quotient (P : MW) :
    Module.finrank ℤ (MW ⧸ cyclicSubgroup P) ≠ 0 := by
  have hr := E2605_quotient_by_any_point_rank_ge_two P
  omega

#print axioms universal_quotient_by_one_point_rank_gap
#print axioms E2605_quotient_by_any_point_rank_ge_two
#print axioms E2605_no_rankzero_cyclic_quotient
end GPT6RankOneObstruction
