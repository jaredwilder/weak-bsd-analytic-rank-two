import FearlessUniversalFricke
import FearlessUniversalRankAttack
/-! Full arbitrary-curve continuation and rank certificate, conditional
only on the explicit transformation or scalar Fricke identity, respectively,
and the genuinely open arithmetic-analytic comparison. -/
namespace FearlessUniversalCloseV3
open FearlessUniversalFricke FearlessUniversalRankAttack FearlessUniversalCuspBuild
open Complex Filter Set MeasureTheory
open scoped Topology
set_option maxHeartbeats 10000000

theorem continuation_of_slash (E : WeierstrassCurve ℚ) (N:ℕ) [NeZero N]
    (ht : Transformation E N) :
    ∃ (L:ℂ→ℂ) (r:ℕ), HasseWeil.HasAnalyticContinuation E.toAffine L ∧ meromorphicOrderAt L 1=r := by
  obtain ⟨P,h0,hg,hf,hm⟩ := pair_actual E N ht
    (FearlessCuspAuto.cusp_law_of_transformation E N ht)
  exact actual_continuation E P h0 hg hm

noncomputable def moment (E : WeierstrassCurve ℚ) (c:ℝ) (j:ℕ) : ℂ :=
  ∫ t in Ioi (0:ℝ), Real.log t^j • heat E c t

theorem fricke_finite_jets (E : WeierstrassCurve ℚ) (c:ℝ) (hc:0<c)
    (ε:ℂ) (he:ε≠0) (h:FrickeLaw E c ε) :
    ∃ (L:ℂ→ℂ) (r:ℕ), HasseWeil.HasAnalyticContinuation E.toAffine L ∧
      meromorphicOrderAt L 1=r ∧ ε=(-1:ℂ)^r ∧
      (∀ j<r, moment E c j=0) ∧ moment E c r≠0 := by
  let P := pair E c hc ε he h
  let G := Gnorm (Complex.log (c:ℂ))
  have hd : Differentiable ℂ P.Λ := fun s=>P.differentiableAt_Λ (Or.inr rfl) (Or.inr rfl)
  have hG : Differentiable ℂ G := Gnorm_differentiable _
  have hm := match_pair E c hc ε he h
  obtain ⟨r,hr⟩ := FearlessPrimeOrder.finite_order P rfl rfl E G hm
  obtain ⟨hv,hnv⟩ := (analyticOrderAt_eq_nat_iff_iteratedDeriv_eq_zero (hd.analyticAt 1)).mp hr
  have hp : ε=(-1:ℂ)^r := by
    by_contra hn
    exact hnv (FearlessClaudeJet.forced_parity_jet P rfl rfl rfl rfl r hn)
  refine ⟨G*P.Λ,r,⟨fun s=>((hG.mul hd).analyticAt s),?_⟩,?_,hp,?_,?_⟩
  · intro s hs
    simpa [Pi.mul_apply,mul_comm] using hm s hs
  · rw [meromorphicOrderAt_mul_of_ne_zero (hG.analyticAt 1)
      (Gnorm_one_ne_zero _),(hd.analyticAt 1).meromorphicOrderAt_eq,hr]
    rfl
  · intro j hj
    change (∫ t in Ioi (0:ℝ), Real.log t^j • P.f t) = 0
    rw [← FearlessClaudeJet.pair_central_jet P rfl rfl j]
    exact hv j hj
  · change (∫ t in Ioi (0:ℝ), Real.log t^r • P.f t) ≠ 0
    rw [← FearlessClaudeJet.pair_central_jet P rfl rfl r]
    exact hnv

theorem rank_law_of_moments (E:WeierstrassCurve ℚ) [E.IsElliptic]
    (c:ℝ) (hc:0<c) (ε:ℂ) (he:ε≠0) (h:FrickeLaw E c ε)
    (hvan : ∀ j<Module.finrank ℤ E.toAffine.Point, moment E c j=0)
    (hne : moment E c (Module.finrank ℤ E.toAffine.Point)≠0) :
    WeierstrassCurve.Affine.NumberField.WeakBSD E.toAffine := by
  let P := pair E c hc ε he h
  exact FearlessClaudeJet.close_all_rank E P (Gnorm (Complex.log (c:ℂ))) rfl rfl
    (Gnorm_differentiable _) (Gnorm_one_ne_zero _) (match_pair E c hc ε he h) hvan hne

theorem fricke_moments_iff_index (E:WeierstrassCurve ℚ) [E.IsElliptic]
    (c:ℝ) (hc:0<c) (ε:ℂ) (he:ε≠0) (h:FrickeLaw E c ε) :
    WeierstrassCurve.Affine.NumberField.WeakBSD E.toAffine ↔
      ∃ r:ℕ, (∀ j<r, moment E c j=0) ∧ moment E c r≠0 ∧ index2 E=2^r*torsion2 E := by
  obtain ⟨L,r,hL,hr,hp,hvan,hne⟩ := fricke_finite_jets E c hc ε he h
  constructor
  · intro hb
    have hrank := (FearlessPrimeOrder.order_unique E L r hL hr).mp hb
    exact ⟨r,hvan,hne,by rw [index_formula E,hrank]⟩
  · rintro ⟨k,hvk,hnk,hidx⟩
    have hk := rank_from_index E k hidx
    apply rank_law_of_moments E c hc ε he h
    · simpa only [hk] using hvk
    · simpa only [hk] using hnk

#print axioms continuation_of_slash
#print axioms fricke_finite_jets
#print axioms rank_law_of_moments
#print axioms fricke_moments_iff_index
end FearlessUniversalCloseV3
