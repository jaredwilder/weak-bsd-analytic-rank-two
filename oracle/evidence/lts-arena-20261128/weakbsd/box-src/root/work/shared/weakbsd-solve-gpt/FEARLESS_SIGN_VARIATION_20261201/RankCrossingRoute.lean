import UniversalZeroCap
import AdaptiveDAG
/-! An upper-rank route via actual sign geometry. The universal rank-sized
crossing assertion is an explicit, unproved, sufficient condition. -/
namespace FearlessSignVariation
open FearlessUniversalCloseV3 FearlessUniversalFricke FearlessUniversalMomentBound
open FearlessWallRoutes Complex MeasureTheory Set Filter
set_option maxHeartbeats 10000000

def CrossingRankLaw : Prop :=
  ∀ (E:WeierstrassCurve ℚ) [E.IsElliptic] (c:ℝ) (ε:ℂ),
    0<c → FrickeLaw E c ε →
    ∃ (p:ℕ) (roots:Finset ℝ), ε=(-1:ℂ)^p ∧
      CrossingCertificate E c roots ∧ p+2*roots.card≤Module.finrank ℤ E.toAffine.Point

theorem upper_of_crossing_lower (hl:LowerCompatible) (hs:CrossingRankLaw) : Upper := by
  intro E hE c ε hc he h
  obtain ⟨p,roots,hp,hcross,hcap⟩ := hs E c ε hc h
  obtain ⟨K,k,hK,hk,hkb⟩ := crossing_cap E c hc ε h p hp roots hcross
  obtain ⟨L,r,hL,hr,hpar,hvan,hne⟩ := fricke_finite_jets E c hc ε he h
  have heq := meromorphicOrderAt_congr (hL.hasMeromorphicContinuation.unique hK.hasMeromorphicContinuation 1)
  rw [hr,hk] at heq
  have hrk : r=k := by exact_mod_cast heq
  have hle : r≤Module.finrank ℤ E.toAffine.Point := by rw [hrk]; exact hkb.trans hcap
  have hge : Module.finrank ℤ E.toAffine.Point≤r := by
    by_contra! hlt
    exact hne (hl E c ε hc h r hlt hpar)
  have heq' := le_antisymm hle hge
  rwa [← heq']

theorem crossing_route (hf:FrickeBare) (hl:LowerCompatible) (hs:CrossingRankLaw) :
    type_of% @WeierstrassCurve.Affine.Rat.weakBSD :=
  parity_pruned_route hf hl (upper_of_crossing_lower hl hs)

theorem large_scale_zero_control (E:WeierstrassCurve ℚ) (c:ℝ) (hc:64≤c) :
    zeroCount E c=0 := by
  haveI : IsEmpty {t:ℝ // 1<t ∧ F E c t=0} := ⟨fun t=>by
    have hc0 : 0<c := by linarith
    have ht0 : 0<t.val := by linarith [t.property.1]
    have hct : 64≤c*t.val := by nlinarith [mul_nonneg hc0.le (sub_nonneg.mpr t.property.1.le)]
    have hp := (half_pos (Real.exp_pos (-(c*t.val)))).trans_le
      (FearlessExplicitUniversalBound.F_lower E c t.val hc0 ht0 hct)
    exact (ne_of_gt hp) t.property.2⟩
  unfold zeroCount
  simp

theorem rank_zero_crossing_reject (E:WeierstrassCurve ℚ) [E.IsElliptic]
    (c:ℝ) (ε:ℂ) (hc:0<c) (h:FrickeLaw E c ε)
    (hr:Module.finrank ℤ E.toAffine.Point=0)
    (t:ℝ) (ht:1<t) (hn:F E c t<0) :
    ¬ CrossingRankLaw := by
  intro hs
  obtain ⟨p,roots,hp,hcert,hcap⟩ := hs E c ε hc h
  rw [hr] at hcap
  have hc0 : roots.card=0 := by omega
  have he : roots=∅ := Finset.card_eq_zero.mp hc0
  have hnon := hcert t ht
  rw [he,Finset.prod_empty,mul_one] at hnon
  linarith

theorem E2605_one_crossing_control
    (a:ℝ) (ha:1<a)
    (hn:∀ t∈Ioo 1 a, F (FearlessSquarefreeAnalytic.W 2605) FearlessExplicit2605.C t≤0)
    (hp:∀ t>a, 0≤F (FearlessSquarefreeAnalytic.W 2605) FearlessExplicit2605.C t) :
    ∃ (L:ℂ→ℂ) (r:ℕ), HasseWeil.HasAnalyticContinuation (FearlessSquarefreeAnalytic.W 2605).toAffine L ∧
      meromorphicOrderAt L 1=r ∧ r≤3 :=
  one_crossing_cap _ _ FearlessExplicit2605.Cpos (-1)
    FearlessUniversalFrickeControls.E2605_fricke 1 (by norm_num) a ha hn hp

#print axioms upper_of_crossing_lower
#print axioms crossing_route
#print axioms large_scale_zero_control
#print axioms rank_zero_crossing_reject
#print axioms E2605_one_crossing_control
end FearlessSignVariation
