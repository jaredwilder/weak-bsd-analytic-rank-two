import GZKPositiveHalf
import FearlessExplicitClose
/-!
EXACT NEW SINGLE-SCALAR ALTERNATIVE TO FORMALIZING THE ENTIRE
Gross-Zagier-Kolyvagin theorem for E2605.
The complete true elliptic E2605 analytic machinery + rank exactly 3
shows: if its FIRST central Mellin log moment vanishes EXACTLY,
and its THIRD central moment is nonzero, E2605 WeakBSD follows.
No GZK hypothesis or axiom is imported. Both scalar inputs explicit.
-/
namespace GPT6MomentOne
open FearlessExplicit2605 FearlessSemiprimeRank3
open FearlessSquarefreeAnalytic FearlessClose2605Final
open Complex MeasureTheory Set
set_option maxHeartbeats 100000000
set_option maxRecDepth 20000

theorem E2605_BSD_of_first_zero_and_third_nonzero
    (hfirst : FearlessSemiprimeRank3.moment FearlessExplicit2605.C 1 = 0)
    (hthird : FearlessSemiprimeRank3.moment FearlessExplicit2605.C 3 ≠ 0) :
    WeierstrassCurve.Affine.NumberField.WeakBSD (W 2605).toAffine := by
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
  have ho' (r : ℕ) : meromorphicOrderAt (G * P.Λ) 1 = r ↔
      analyticOrderAt P.Λ 1 = r := by
    rw [meromorphicOrderAt_mul_of_ne_zero (hG.analyticAt 1) hG1,
      (hd.analyticAt 1).meromorphicOrderAt_eq]
    cases h : analyticOrderAt P.Λ 1 <;> simp [h]
  have ho := ho' 3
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

theorem E2605_BSD_of_first_zero_and_positive_real_half
    (hfirst : FearlessSemiprimeRank3.moment FearlessExplicit2605.C 1 = 0)
    (hpositive : 0 < ∫ t in Ioi (1:ℝ),
        Real.log t ^ 3 * FearlessExplicit2605.F t) :
    WeierstrassCurve.Affine.NumberField.WeakBSD (W 2605).toAffine := by
  apply E2605_BSD_of_first_zero_and_third_nonzero hfirst
  rw [GPT6CloseRankThree.moment_three_eq_real_integral,
    FearlessOddMomentHalf.odd_moment_half 3 (by decide)
      FearlessExplicit2605.F FearlessExplicit2605.real_FE
      (FearlessExplicitClose.moment_integrable 3)]
  exact_mod_cast (ne_of_gt (mul_pos (by norm_num : (0:ℝ)<2) hpositive))

#print axioms E2605_BSD_of_first_zero_and_third_nonzero
#print axioms E2605_BSD_of_first_zero_and_positive_real_half
end GPT6MomentOne
