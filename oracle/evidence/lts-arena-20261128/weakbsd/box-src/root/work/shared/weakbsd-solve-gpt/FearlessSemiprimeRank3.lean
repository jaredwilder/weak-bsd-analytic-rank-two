import FearlessSemiprimePair
namespace FearlessSemiprimeRank3
open FearlessSquarefreeAnalytic FearlessSemiprimePair FearlessClose2605Final Complex MeasureTheory Set
set_option maxHeartbeats 10000000

noncomputable def moment (c : ℝ) (j : ℕ) : ℂ :=
  ∫ t in Ioi (0:ℝ), Real.log t ^ j • FearlessUniversalMellin.heat (W 2605) c t

theorem E2605_pair :
    ∃ (c:ℝ) (P : WeakFEPair ℂ), 0<c ∧ P.g=P.f ∧ P.f₀=0 ∧ P.g₀=0 ∧ P.k=2 ∧ P.ε=-1 ∧
      (∀ t:ℝ,0<t → P.f t=FearlessUniversalMellin.heat (W 2605) c t) ∧
      (∀ s:ℂ,3/2<s.re → P.Λ s * Gnorm (Complex.log (c:ℂ)) s=(W 2605).toAffine.LSeries s) := by
  apply family_pair 2605 (by decide) (by decide) squarefree_2605 (by decide)
  haveI : Fact (Nat.Prime 5) := ⟨by norm_num⟩
  haveI : Fact (Nat.Prime 521) := ⟨by norm_num⟩
  intro x hx
  exact FearlessSemiprimeFE.kernel_FE 5 521 (by decide) (by decide) (by decide) (by decide) hx

theorem E2605_odd_moments :
    ∃ c : ℝ, 0<c ∧ (∀ j:ℕ, Even j → moment c j=0) ∧
      (WeierstrassCurve.Affine.NumberField.WeakBSD (W 2605).toAffine ↔
        moment c 1=0 ∧ moment c 3≠0) := by
  obtain ⟨c,P,hc,hfg,h0,hg,hk,he,hf,hm⟩ := E2605_pair
  let G := Gnorm (Complex.log (c:ℂ))
  have hd : Differentiable ℂ P.Λ := fun s => P.differentiableAt_Λ (Or.inr h0) (Or.inr hg)
  have hG : Differentiable ℂ G := Gnorm_differentiable _
  have hG1 : G 1≠0 := Gnorm_one_ne_zero _
  have hL : HasseWeil.HasAnalyticContinuation (W 2605).toAffine (G*P.Λ) := by
    refine ⟨fun s => (hG.mul hd).analyticAt s,?_⟩
    intro s hs
    simpa [G,Pi.mul_apply,mul_comm] using hm s hs
  have hj (j:ℕ) : iteratedDeriv j P.Λ 1 = moment c j := by
    rw [FearlessClaudeJet.pair_central_jet P h0 hg j]
    unfold moment
    exact setIntegral_congr_fun measurableSet_Ioi (fun t ht => by rw [hf t ht])
  have hv (j:ℕ) (hj' : Even j) : moment c j=0 := by
    rw [← hj]
    apply FearlessClaudeJet.forced_parity_jet P hfg h0 hg hk j
    rw [he,hj'.neg_one_pow]
    norm_num
  refine ⟨c,hc,hv,?_⟩
  have ho' (r : ℕ) : meromorphicOrderAt (G*P.Λ) 1 = r ↔ analyticOrderAt P.Λ 1 = r := by
    rw [meromorphicOrderAt_mul_of_ne_zero (hG.analyticAt 1) hG1,
      (hd.analyticAt 1).meromorphicOrderAt_eq]
    cases h : analyticOrderAt P.Λ 1 <;> simp [h]
  have ho := ho' 3
  constructor
  · rintro ⟨K,hK,hKr⟩
    have hh := meromorphicOrderAt_congr (hL.hasMeromorphicContinuation.unique hK 1)
    rw [hKr,rank_exact] at hh
    obtain ⟨hvan,hne⟩ := (analyticOrderAt_eq_nat_iff_iteratedDeriv_eq_zero (hd.analyticAt 1)).mp (ho.mp hh)
    exact ⟨(hj 1).symm.trans (hvan 1 (by decide)),by rwa [← hj]⟩
  · rintro ⟨h1,h3⟩
    refine ⟨G*P.Λ,hL.hasMeromorphicContinuation,?_⟩
    rw [rank_exact]
    apply ho.mpr
    apply (analyticOrderAt_eq_nat_iff_iteratedDeriv_eq_zero (hd.analyticAt 1)).mpr
    refine ⟨?_,by rwa [hj]⟩
    intro j hlt
    rw [hj]
    interval_cases j
    · exact hv 0 (by decide)
    · exact h1
    · exact hv 2 (by decide)

#print axioms E2605_pair
#print axioms E2605_odd_moments
end FearlessSemiprimeRank3
