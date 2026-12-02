import FearlessOddMomentHalf
namespace FearlessExplicitClose
open FearlessExplicit2605 FearlessClose2605Final FearlessSquarefreeAnalytic MeasureTheory Set Complex Filter Asymptotics
set_option maxHeartbeats 10000000

noncomputable def H (j : ℕ) : ℝ := ∫ t in Ioi (1:ℝ), Real.log t ^ j * F t

theorem moment_integrable (j:ℕ) : IntegrableOn (fun t => Real.log t ^ j * F t) (Ioi 0) := by
  have hr := FearlessJet.jet_rapid P.f (FearlessClaudeJet.pair_rapid P rfl rfl) j
  have hi := mellinConvergent_of_isBigO_rpow (s:=1) hr.1 (hr.2.1 2) (by norm_num) (hr.2.2 0) (by norm_num)
  unfold MellinConvergent at hi
  simp only [sub_self,cpow_zero,one_smul,FearlessJet.jet_power] at hi
  have h := (Complex.reCLM.integrable_comp hi)
  simpa [IntegrableOn,P,FearlessPrimeFamily.pair,smul_eq_mul,← Complex.ofReal_pow] using h

theorem jet_half (j:ℕ) (hj:Odd j) : iteratedDeriv j P.Λ 1 = ((2*H j:ℝ):ℂ) := by
  rw [FearlessClaudeJet.pair_central_jet P rfl rfl]
  have h : (fun t : ℝ => Real.log t ^ j • P.f t) = fun t => ((Real.log t ^ j * F t:ℝ):ℂ) := by
    funext t
    change Real.log t ^ j • (F t:ℂ) = _
    simp [smul_eq_mul]
  rw [h,integral_complex_ofReal,FearlessOddMomentHalf.odd_moment_half j hj F real_FE (moment_integrable j)]
  rfl

theorem even_jet (j:ℕ) (hj:Even j) : iteratedDeriv j P.Λ 1=0 := by
  apply FearlessClaudeJet.forced_parity_jet P rfl rfl rfl rfl j
  have he : P.ε = (-1:ℂ) := by norm_num [P,FearlessPrimeFamily.pair]
  rw [he]
  rw [hj.neg_one_pow]
  norm_num

noncomputable def L : ℂ → ℂ := Gnorm (Complex.log (C:ℂ)) * P.Λ

theorem continuation : HasseWeil.HasAnalyticContinuation (W 2605).toAffine L := by
  have hd : Differentiable ℂ P.Λ := fun s => P.differentiableAt_Λ (Or.inr rfl) (Or.inr rfl)
  refine ⟨fun s => ((Gnorm_differentiable _).mul hd).analyticAt s,?_⟩
  intro s hs
  simpa [L,Pi.mul_apply,mul_comm] using Pmatch s hs

theorem order_iff (r : ℕ) : meromorphicOrderAt L 1 = r ↔ analyticOrderAt P.Λ 1 = r := by
  have hd : Differentiable ℂ P.Λ := fun s => P.differentiableAt_Λ (Or.inr rfl) (Or.inr rfl)
  unfold L
  rw [meromorphicOrderAt_mul_of_ne_zero ((Gnorm_differentiable _).analyticAt 1)
    (Gnorm_one_ne_zero _), (hd.analyticAt 1).meromorphicOrderAt_eq]
  cases h : analyticOrderAt P.Λ 1 <;> simp [h]

theorem rank3_of_first_third (h1:H 1=0) (h3:H 3≠0) :
    WeierstrassCurve.Affine.NumberField.WeakBSD (W 2605).toAffine := by
  refine ⟨L,continuation.hasMeromorphicContinuation,?_⟩
  rw [rank_exact]
  apply (order_iff 3).mpr
  have hd : Differentiable ℂ P.Λ := fun s => P.differentiableAt_Λ (Or.inr rfl) (Or.inr rfl)
  apply (analyticOrderAt_eq_nat_iff_iteratedDeriv_eq_zero (hd.analyticAt 1)).mpr
  refine ⟨?_,?_⟩
  · intro j hj
    interval_cases j
    · exact even_jet 0 (by decide)
    · rw [jet_half 1 (by decide),h1]; norm_num
    · exact even_jet 2 (by decide)
  · rw [jet_half 3 (by decide)]
    exact ofReal_ne_zero.mpr (mul_ne_zero (by norm_num) h3)

theorem order_one_if_first_nonzero (h1:H 1≠0) : meromorphicOrderAt L 1 = (1:ℕ) := by
  apply (order_iff 1).mpr
  have hd : Differentiable ℂ P.Λ := fun s => P.differentiableAt_Λ (Or.inr rfl) (Or.inr rfl)
  apply (analyticOrderAt_eq_nat_iff_iteratedDeriv_eq_zero (hd.analyticAt 1)).mpr
  refine ⟨?_,?_⟩
  · intro j hj
    interval_cases j
    exact even_jet 0 (by decide)
  · rw [jet_half 1 (by decide)]
    exact ofReal_ne_zero.mpr (mul_ne_zero (by norm_num) h1)

-- Explicitly conditional only on the classical analytic-rank-one implication
-- and a rigorous third-moment certificate. Neither is silently assumed.
theorem rank3_from_rank_one_theorem
    (hgzk : meromorphicOrderAt L 1 = (1:ℕ) → Module.finrank ℤ (W 2605).toAffine.Point = 1)
    (h3 : H 3 ≠ 0) :
    WeierstrassCurve.Affine.NumberField.WeakBSD (W 2605).toAffine := by
  apply rank3_of_first_third _ h3
  by_contra hn
  have hr := hgzk (order_one_if_first_nonzero hn)
  rw [rank_exact] at hr
  omega

#print axioms moment_integrable
#print axioms jet_half
#print axioms continuation
#print axioms rank3_of_first_third
#print axioms order_one_if_first_nonzero
#print axioms rank3_from_rank_one_theorem
end FearlessExplicitClose
