import Negative29
import ClaudeRank29
/-! An actual rational elliptic curve refutes the proposed universal
rank-sized sign-crossing condition. It does NOT refute BSD. -/
namespace FearlessCrossingCounterexample
open FearlessSignVariation FearlessPrimeFamily FearlessExplicit29
open FearlessNegative29 FearlessUniversalMomentBound
open Complex
set_option maxHeartbeats 10000000

theorem E29_rank : Module.finrank ℤ (W 29).toAffine.Point = 1 :=
  E29_rank_one

theorem E29_BSD : WeierstrassCurve.Affine.NumberField.WeakBSD (W 29).toAffine :=
  E29_weakBSD

theorem reject_crossing_rank_law : ¬ CrossingRankLaw := by
  intro h
  haveI : (W 29).IsElliptic := by
    change (⟨0,0,0,-((29:ℚ)^2),0⟩ : WeierstrassCurve ℚ).IsElliptic
    infer_instance
  obtain ⟨p,roots,hp,hcert,hcap⟩ := h (W 29) C (-1) Cpos fricke
  rw [E29_rank] at hcap
  have hz : roots.card=0 := by omega
  have he : roots=∅ := Finset.card_eq_zero.mp hz
  have hh := hcert T T_gt
  rw [he,Finset.prod_empty,mul_one] at hh
  exact (not_le_of_gt negative_heat) hh

#print axioms E29_rank
#print axioms E29_BSD
#print axioms reject_crossing_rank_law
end FearlessCrossingCounterexample
