import ParityPrunedRoutes
import FearlessMoment
/-! An actual sign-separator polynomial gives an upper bound on the central
order. No arithmetic-rank comparison is assumed by this theorem. -/
namespace FearlessSignVariation
open FearlessUniversalCloseV3 FearlessUniversalFricke FearlessUniversalMomentBound
open FearlessTailMomentDominance FearlessWallRoutes
open Complex MeasureTheory Set Filter Polynomial
open scoped BigOperators
set_option maxHeartbeats 10000000

noncomputable def separator (roots : Finset ℝ) : ℝ[X] :=
  ∏ a ∈ roots, (X - C a)

theorem separator_degree (roots : Finset ℝ) :
    (separator roots).natDegree ≤ roots.card := by
  unfold separator
  apply (Polynomial.natDegree_prod_le _ _).trans
  simp

theorem separator_eval (roots : Finset ℝ) (x : ℝ) :
    (separator roots).eval x = ∏ a ∈ roots, (x-a) := by
  simp [separator,Polynomial.eval_prod]

theorem polynomial_sum (P : ℝ[X]) (k p : ℕ) (hk : P.natDegree ≤ k)
    (u w : ℝ) :
    (∑ j ∈ Finset.range (k+1), P.coeff j * (w*u^(p+2*j))) =
      w*u^p*P.eval (u^2) := by
  rw [Polynomial.eval_eq_sum_range' (by omega : P.natDegree < k+1)]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j hj
  rw [pow_add,pow_mul]
  ring

theorem sign_polynomial_cap (E : WeierstrassCurve ℚ) (c : ℝ) (hc : 0<c)
    (ε : ℂ) (h : FrickeLaw E c ε) (p k : ℕ)
    (hp : ε=(-1:ℂ)^p) (P : ℝ[X]) (hk : P.natDegree ≤ k)
    (hn : ∀ t>1, 0 ≤ F E c t * (Real.log t)^p * P.eval ((Real.log t)^2))
    (hs : ∃ a b : ℝ, 1≤a ∧ a<b ∧
       ∀ t∈Ioo a b, 0 < F E c t * (Real.log t)^p * P.eval ((Real.log t)^2)) :
    ∃ (L:ℂ→ℂ) (r:ℕ), HasseWeil.HasAnalyticContinuation E.toAffine L ∧
      meromorphicOrderAt L 1=r ∧ r≤p+2*k := by
  have he := scalar_nonzero E c hc ε h
  let μ := volume.restrict (Ioi (1:ℝ))
  let w := F E c
  let u := Real.log
  have hi : ∀ j ∈ Finset.range (k+1), Integrable (fun t => w t * u t^(p+2*j)) μ := by
    intro j hj
    have hh := (integrable_moment E c hc ε he h (p+2*j)).mono_set
      (Ioi_subset_Ioi (by norm_num : (0:ℝ)≤1))
    simpa [μ,w,u,mul_comm,IntegrableOn] using hh
  have hsum (t : ℝ) : (∑ j ∈ Finset.range (k+1), P.coeff j*(w t*u t^(p+2*j))) =
      w t*u t^p*P.eval ((u t)^2) := polynomial_sum P k p hk _ _
  have hn' : 0 ≤ᵐ[μ] (fun t => ∑ j ∈ Finset.range (k+1), P.coeff j*(w t*u t^(p+2*j))) := by
    filter_upwards [ae_restrict_mem (μ:=volume) (measurableSet_Ioi (a:=(1:ℝ)))] with t ht
    change 0 ≤ _
    rw [hsum]
    exact hn t ht
  obtain ⟨a,b,ha,hab,hpos⟩ := hs
  have hsub : Ioo a b ⊆ Function.support (fun t =>
      ∑ j ∈ Finset.range (k+1), P.coeff j*(w t*u t^(p+2*j))) := by
    intro t ht
    apply ne_of_gt
    change 0 < ∑ j ∈ Finset.range (k+1), P.coeff j*(w t*u t^(p+2*j))
    rw [hsum]
    exact hpos t ht
  have hμ : 0 < μ (Ioo a b) := by
    unfold μ
    rw [Measure.restrict_apply measurableSet_Ioo,inter_eq_left.mpr
      (show Ioo a b ⊆ Ioi (1:ℝ) from fun t ht=>ha.trans_lt ht.1)]
    rw [Real.volume_Ioo]
    exact ENNReal.ofReal_pos.mpr (sub_pos.mpr hab)
  obtain ⟨j,hj,hne⟩ := FearlessMoment.separator_forces_moment μ w u p k P.coeff hi hn'
    (hμ.trans_le (measure_mono hsub))
  have hpar : ε=(-1:ℂ)^(p+2*j) := by
    rw [pow_add,pow_mul]
    norm_num
    exact hp
  have hreal := half_moment E c hc ε he h (p+2*j) hpar
  obtain ⟨L,r,hL,hr,_,hvan,_⟩ := fricke_finite_jets E c hc ε he h
  refine ⟨L,r,hL,hr,?_⟩
  by_contra! hlt
  have hz := congrArg Complex.re (hvan (p+2*j) (by omega))
  rw [hreal,Complex.zero_re] at hz
  apply hne
  change (∫ t in Ioi (1:ℝ), F E c t * Real.log t^(p+2*j))=0
  unfold H at hz
  rw [show (fun t:ℝ => F E c t * Real.log t^(p+2*j)) =
    (fun t:ℝ => Real.log t^(p+2*j)*F E c t) from funext (fun t=>mul_comm _ _)]
  linarith

#print axioms separator_degree
#print axioms separator_eval
#print axioms polynomial_sum
#print axioms sign_polynomial_cap
end FearlessSignVariation
