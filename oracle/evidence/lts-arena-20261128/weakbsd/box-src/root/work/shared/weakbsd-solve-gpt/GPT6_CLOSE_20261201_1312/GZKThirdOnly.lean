import GZKReduction
/-! E2605 analytic rank THREE follows from one nonzero third central heat
moment, conditional only on the classical Gross--Zagier--Kolyvagin rank-one
theorem being supplied as a valid Lean theorem. -/
namespace GPT6CloseRankThree
open FearlessSemiprimeRank3 FearlessSquarefreeAnalytic FearlessSemiprimePair
open FearlessClose2605Final Complex MeasureTheory Set
set_option maxHeartbeats 10000000

theorem E2605_iff_third_moment_of_gzk (hGZK : PublishedGZK2605) :
    ∃ c : ℝ, 0 < c ∧
      (∀ j : ℕ, Even j → moment c j = 0) ∧
      moment c 1 = 0 ∧
      (WeierstrassCurve.Affine.NumberField.WeakBSD (W 2605).toAffine ↔
        moment c 3 ≠ 0) := by
  obtain ⟨c, P, hc, hfg, h0, hg, hk, he, hf, hm⟩ :=
    FearlessSemiprimeRank3.E2605_pair
  let G : ℂ → ℂ := Gnorm (Complex.log (c : ℂ))
  have hd : Differentiable ℂ P.Λ :=
    fun s => P.differentiableAt_Λ (Or.inr h0) (Or.inr hg)
  have hG : Differentiable ℂ G := Gnorm_differentiable _
  have hG1 : G 1 ≠ 0 := Gnorm_one_ne_zero _
  have hL : HasseWeil.HasAnalyticContinuation (W 2605).toAffine (G * P.Λ) := by
    refine ⟨fun s => (hG.mul hd).analyticAt s, ?_⟩
    intro s hs
    simpa [G, Pi.mul_apply, mul_comm] using hm s hs
  have hj (j : ℕ) : iteratedDeriv j P.Λ 1 = moment c j := by
    rw [FearlessClaudeJet.pair_central_jet P h0 hg j]
    unfold moment
    exact setIntegral_congr_fun measurableSet_Ioi (fun t ht => by rw [hf t ht])
  have hv (j : ℕ) (hj' : Even j) : moment c j = 0 := by
    rw [← hj]
    apply FearlessClaudeJet.forced_parity_jet P hfg h0 hg hk j
    rw [he, hj'.neg_one_pow]
    norm_num
  have hfirst : moment c 1 = 0 := by
    by_contra hneq
    have hOrder : analyticOrderAt P.Λ 1 = 1 := by
      apply (analyticOrderAt_eq_nat_iff_iteratedDeriv_eq_zero (hd.analyticAt 1)).mpr
      refine ⟨?_, ?_⟩
      · intro j hlt
        have hj0 : j = 0 := by omega
        subst j
        simpa [hj] using hv 0 (by decide)
      · rwa [hj]
    have hOrdL : meromorphicOrderAt (G * P.Λ) 1 = (1 : WithTop ℤ) := by
      rw [meromorphicOrderAt_mul_of_ne_zero (hG.analyticAt 1) hG1,
        (hd.analyticAt 1).meromorphicOrderAt_eq, hOrder]
      rfl
    have hRank := hGZK (G * P.Λ) hL hOrdL
    rw [FearlessClose2605Final.rank_exact] at hRank
    norm_num at hRank
  have ho' (r : ℕ) : meromorphicOrderAt (G * P.Λ) 1 = r ↔
      analyticOrderAt P.Λ 1 = r := by
    rw [meromorphicOrderAt_mul_of_ne_zero (hG.analyticAt 1) hG1,
      (hd.analyticAt 1).meromorphicOrderAt_eq]
    cases h : analyticOrderAt P.Λ 1 <;> simp [h]
  have ho := ho' 3
  refine ⟨c, hc, hv, hfirst, ?_⟩
  constructor
  · rintro ⟨K, hK, hKr⟩
    have hh := meromorphicOrderAt_congr (hL.hasMeromorphicContinuation.unique hK 1)
    rw [hKr, FearlessClose2605Final.rank_exact] at hh
    obtain ⟨_, hne⟩ := (analyticOrderAt_eq_nat_iff_iteratedDeriv_eq_zero
      (hd.analyticAt 1)).mp (ho.mp hh)
    rwa [← hj]
  · intro h3
    refine ⟨G * P.Λ, hL.hasMeromorphicContinuation, ?_⟩
    rw [FearlessClose2605Final.rank_exact]
    apply ho.mpr
    apply (analyticOrderAt_eq_nat_iff_iteratedDeriv_eq_zero (hd.analyticAt 1)).mpr
    refine ⟨?_, by rwa [hj]⟩
    intro j hlt
    rw [hj]
    interval_cases j
    · exact hv 0 (by decide)
    · exact hfirst
    · exact hv 2 (by decide)

#print axioms E2605_iff_third_moment_of_gzk
end GPT6CloseRankThree
