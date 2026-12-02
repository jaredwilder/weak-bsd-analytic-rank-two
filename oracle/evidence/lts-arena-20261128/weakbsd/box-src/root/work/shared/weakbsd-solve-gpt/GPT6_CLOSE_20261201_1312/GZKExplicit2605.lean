import GZKReduction
import FearlessExplicit2605
/-!
Fixed, EXPLICIT normalization c=2π/√(2(4·2605)²), E2605 rank exactly 3:
conditionally on the classic GZK analytic-rank-one => algebraic-rank-one theorem,
WeakBSD for this curve is equivalent to ONE explicit nonzero 3rd heat moment.
This eliminates the existential scale c so a rigorous numerical interval
certificate can be connected to the Lean theorem without a scaling gap.
-/
namespace GPT6CloseRankThree
open FearlessExplicit2605 FearlessSemiprimeRank3 FearlessSquarefreeAnalytic
open FearlessClose2605Final Complex MeasureTheory Set
set_option maxHeartbeats 10000000

theorem E2605_explicit_third_only (hGZK : PublishedGZK2605) :
    WeierstrassCurve.Affine.NumberField.WeakBSD (W 2605).toAffine ↔
      FearlessSemiprimeRank3.moment FearlessExplicit2605.C 3 ≠ 0 := by
  let P := FearlessExplicit2605.P
  let G : ℂ → ℂ := Gnorm (Complex.log (FearlessExplicit2605.C : ℂ))
  have h0 : P.f₀ = 0 := rfl
  have hg : P.g₀ = 0 := rfl
  have hfg : P.g = P.f := rfl
  have hk : P.k = 2 := rfl
  have he : P.ε = (-1 : ℂ) := by
    norm_num [P, FearlessExplicit2605.P, FearlessPrimeFamily.pair]
  have hd : Differentiable ℂ P.Λ :=
    fun s => P.differentiableAt_Λ (Or.inr h0) (Or.inr hg)
  have hG : Differentiable ℂ G := Gnorm_differentiable _
  have hG1 : G 1 ≠ 0 := Gnorm_one_ne_zero _
  have hL : HasseWeil.HasAnalyticContinuation (W 2605).toAffine (G * P.Λ) := by
    refine ⟨fun s => (hG.mul hd).analyticAt s, ?_⟩
    intro s hs
    simpa [G, Pi.mul_apply, mul_comm] using FearlessExplicit2605.Pmatch s hs
  have hf (t : ℝ) (ht : 0 < t) :
      P.f t = FearlessUniversalMellin.heat (W 2605) FearlessExplicit2605.C t := by
    change (FearlessExplicit2605.F t : ℂ) = _
    exact (FearlessExplicit2605.heat_eq t).symm
  have hj (j : ℕ) : iteratedDeriv j P.Λ 1 =
      FearlessSemiprimeRank3.moment FearlessExplicit2605.C j := by
    rw [FearlessClaudeJet.pair_central_jet P h0 hg j]
    unfold FearlessSemiprimeRank3.moment
    exact setIntegral_congr_fun measurableSet_Ioi (fun t ht => by rw [hf t ht])
  have hv (j : ℕ) (hj' : Even j) :
      FearlessSemiprimeRank3.moment FearlessExplicit2605.C j = 0 := by
    rw [← hj]
    apply FearlessClaudeJet.forced_parity_jet P hfg h0 hg hk j
    rw [he, hj'.neg_one_pow]
    norm_num
  have hfirst : FearlessSemiprimeRank3.moment FearlessExplicit2605.C 1 = 0 := by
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

#print axioms E2605_explicit_third_only
end GPT6CloseRankThree
