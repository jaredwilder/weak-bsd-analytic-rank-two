import FrickeRigidity
import CrossingCounterexample
/-! Global low-order arithmetic implications, explicitly conditional on
the formal analytic rank 0/1 theorem. Not a proof of Gross-Zagier-Kolyvagin. -/
namespace FearlessLowOrderLower
open FearlessUniversalCloseV3 FearlessUniversalFricke FearlessWallRoutes
open Complex
set_option maxHeartbeats 10000000

def LowOrderBridge : Prop :=
  ∀ (E:WeierstrassCurve ℚ) [E.IsElliptic] (L:ℂ→ℂ) (r:ℕ),
    HasseWeil.HasAnalyticContinuation E.toAffine L →
    meromorphicOrderAt L 1=r → r≤1 →
      Module.finrank ℤ E.toAffine.Point=r

theorem lower_through_one (hLow:LowOrderBridge)
    (E:WeierstrassCurve ℚ) [E.IsElliptic] (c:ℝ) (hc:0<c)
    (ε:ℂ) (hf:FrickeLaw E c ε) (j:ℕ)
    (hj:j≤1) (hr:j<Module.finrank ℤ E.toAffine.Point) :
    moment E c j=0 := by
  obtain ⟨L,r,hL,horder,_,hvan,hne⟩ :=
    fricke_finite_jets E c hc ε (scalar_nonzero E c hc ε hf) hf
  by_contra hn
  have hle : r≤j := by
    by_contra! h
    exact hn (hvan j h)
  have heq := hLow E L r hL horder (hle.trans hj)
  omega

theorem lower_rank_at_most_three (hLow:LowOrderBridge)
    (E:WeierstrassCurve ℚ) [E.IsElliptic] (c:ℝ) (hc:0<c)
    (ε:ℂ) (hf:FrickeLaw E c ε)
    (hr:Module.finrank ℤ E.toAffine.Point≤3)
    (hp:ε=(-1:ℂ)^(Module.finrank ℤ E.toAffine.Point)) :
    ∀ j<Module.finrank ℤ E.toAffine.Point,moment E c j=0 := by
  intro j hj
  by_cases h : j≤1
  · exact lower_through_one hLow E c hc ε hf j h hj
  · have hj2 : j=2 := by omega
    have hr3 : Module.finrank ℤ E.toAffine.Point=3 := by omega
    subst j
    apply moment_wrong_parity E c hc ε hf 2
    rw [hp,hr3]
    norm_num

theorem rank_three_closure (hLow:LowOrderBridge)
    (E:WeierstrassCurve ℚ) [E.IsElliptic] (c:ℝ) (hc:0<c)
    (hf:FrickeLaw E c (-1))
    (hr:Module.finrank ℤ E.toAffine.Point=3)
    (hn:moment E c 3≠0) :
    WeierstrassCurve.Affine.NumberField.WeakBSD E.toAffine := by
  apply rank_law_of_moments E c hc (-1) (by norm_num) hf
  · exact lower_rank_at_most_three hLow E c hc (-1) hf (by omega) (by rw [hr]; norm_num)
  · simpa only [hr] using hn

theorem crossing_route_impossible :
    ¬ (FrickeBare ∧ LowerCompatible ∧ FearlessSignVariation.CrossingRankLaw) :=
  fun h=>FearlessCrossingCounterexample.reject_crossing_rank_law h.2.2

#print axioms lower_through_one
#print axioms lower_rank_at_most_three
#print axioms rank_three_closure
#print axioms crossing_route_impossible
end FearlessLowOrderLower
