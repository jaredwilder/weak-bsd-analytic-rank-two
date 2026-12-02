import FearlessPrimeFamily
import FearlessRankCount
import Mathlib.NumberTheory.PrimesCongruentOne
/-! An exact finite-order parity and finite descent certificate on the entire
prime twist family. No central-rank equality is assumed in the analytic theorem. -/
namespace FearlessPrimeOrder
open FearlessPrimeFamily Filter Complex Set MeasureTheory
open scoped Topology
set_option maxHeartbeats 10000000

noncomputable def moment (n : ℕ) (c : ℝ) (j : ℕ) : ℂ :=
  ∫ t in Ioi (0:ℝ), Real.log t ^ j • FearlessUniversalMellin.heat (W n) c t

theorem finite_order (P : WeakFEPair ℂ) (h0 : P.f₀=0) (hg : P.g₀=0)
    (E : WeierstrassCurve ℚ) (G : ℂ → ℂ)
    (hm : ∀ s : ℂ, 3/2 < s.re → P.Λ s * G s = E.toAffine.LSeries s) :
    ∃ r : ℕ, analyticOrderAt P.Λ 1 = r := by
  have hd : Differentiable ℂ P.Λ := fun s => P.differentiableAt_Λ (Or.inr h0) (Or.inr hg)
  have hn : analyticOrderAt P.Λ 1 ≠ ⊤ := by
    intro ht
    have hz := (AnalyticOnNhd.analyticOrderAt_eq_top_iff_eq_zero 1 (fun z => hd.analyticAt z)).mp ht
    let a : ℕ → ℂ := fun n => (E.LFunction n:ℂ)
    have ha : a 1 = 1 := by
      unfold a
      rw [(WeierstrassCurve.LFunction_isMultiplicative E).map_one]
      norm_num
    have hS : LSeriesSummable a 2 := BSDResearch.LSeriesSummable_of_three_halves_lt_re E (by norm_num)
    have hab : LSeries.abscissaOfAbsConv a < ⊤ :=
      hS.abscissaOfAbsConv_le.trans_lt (by simp)
    have hev : (fun t : ℝ => LSeries a (t:ℂ)) =ᶠ[atTop] fun _ => 0 := by
      filter_upwards [eventually_gt_atTop (3/2:ℝ)] with t ht
      change E.toAffine.LSeries (t:ℂ) = 0
      rw [← hm (t:ℂ) (by simpa using ht),hz]; simp
    have hlim := LSeries.tendsto_atTop hab
    have hzero : Tendsto (fun t : ℝ => LSeries a (t:ℂ)) atTop (nhds 0) :=
      tendsto_const_nhds.congr' hev.symm
    have hbad := tendsto_nhds_unique hlim hzero
    rw [ha] at hbad
    norm_num at hbad
  cases h : analyticOrderAt P.Λ 1 with
  | top => exact False.elim (hn h)
  | coe r => exact ⟨r,rfl⟩

theorem jet_eq_moment (n : ℕ) (c : ℝ) (P : WeakFEPair ℂ)
    (h0 : P.f₀=0) (hg : P.g₀=0)
    (hf : ∀ t : ℝ, 0 < t → P.f t = FearlessUniversalMellin.heat (W n) c t) (j : ℕ) :
    iteratedDeriv j P.Λ 1 = moment n c j := by
  rw [FearlessClaudeJet.pair_central_jet P h0 hg j]
  unfold moment
  exact setIntegral_congr_fun measurableSet_Ioi (fun t ht => by rw [hf t ht])

theorem order_and_parity (n : ℕ) (hn : n.Prime) (h4 : n%4=1) :
    ∃ (L : ℂ → ℂ) (r : ℕ) (c : ℝ),
      HasseWeil.HasAnalyticContinuation (W n).toAffine L ∧ 0 < c ∧
      meromorphicOrderAt L 1 = r ∧ (sign n:ℂ)=(-1:ℂ)^r ∧
      (∀ j < r, moment n c j = 0) ∧ moment n c r ≠ 0 ∧
      (∀ j : ℕ, (sign n:ℂ) ≠ (-1:ℂ)^j → moment n c j = 0) := by
  obtain ⟨c,P,hc,hfg,h0,hg,hk,he,hf,hm⟩ := family_pair n hn h4
  let G := Gnorm (Complex.log (c:ℂ))
  have hd : Differentiable ℂ P.Λ := fun s => P.differentiableAt_Λ (Or.inr h0) (Or.inr hg)
  have hG : Differentiable ℂ G := Gnorm_differentiable _
  have hG1 : G 1 ≠ 0 := Gnorm_one_ne_zero _
  obtain ⟨r,hr⟩ := finite_order P h0 hg (W n) G hm
  obtain ⟨hv,hnv⟩ := (analyticOrderAt_eq_nat_iff_iteratedDeriv_eq_zero (hd.analyticAt 1)).mp hr
  have hpar : (sign n:ℂ)=(-1:ℂ)^r := by
    by_contra h
    exact hnv (FearlessClaudeJet.forced_parity_jet P hfg h0 hg hk r (by rwa [he]))
  refine ⟨G*P.Λ,r,c,⟨fun s => (hG.mul hd).analyticAt s,?_⟩,hc,?_,hpar,?_,?_,?_⟩
  · intro s hs
    simpa [Pi.mul_apply,mul_comm] using hm s hs
  · rw [meromorphicOrderAt_mul_of_ne_zero (hG.analyticAt 1) hG1,
      (hd.analyticAt 1).meromorphicOrderAt_eq,hr]
    rfl
  · intro j hj
    rw [← jet_eq_moment n c P h0 hg hf j]
    exact hv j hj
  · rwa [← jet_eq_moment n c P h0 hg hf r]
  · intro j hj
    rw [← jet_eq_moment n c P h0 hg hf j]
    exact FearlessClaudeJet.forced_parity_jet P hfg h0 hg hk j (by rwa [he])

theorem infinite_models_with_continuation :
    Set.Infinite {n : ℕ | n.Prime ∧ n%4=1 ∧
      ∃ L : ℂ → ℂ, HasseWeil.HasAnalyticContinuation (W n).toAffine L} := by
  apply (Nat.infinite_setOfPred_prime_modEq_one (k:=4) (by decide)).mono
  intro n hn
  change n.Prime ∧ n%4=1 at hn
  exact ⟨hn.1,hn.2,continuation n hn.1 hn.2⟩

theorem order_unique (E : WeierstrassCurve ℚ) (L : ℂ → ℂ) (r : ℕ)
    (hL : HasseWeil.HasAnalyticContinuation E.toAffine L) (hr : meromorphicOrderAt L 1 = r) :
    WeierstrassCurve.Affine.NumberField.WeakBSD E.toAffine ↔
      r = Module.finrank ℤ E.toAffine.Point := by
  constructor
  · rintro ⟨K,hK,hKr⟩
    have hh := meromorphicOrderAt_congr (hL.hasMeromorphicContinuation.unique hK 1)
    rw [hr,hKr] at hh
    exact_mod_cast hh
  · intro h
    exact ⟨L,hL.hasMeromorphicContinuation,by rw [hr,h]⟩

#print axioms finite_order
#print axioms jet_eq_moment
#print axioms order_and_parity
#print axioms infinite_models_with_continuation
#print axioms order_unique
end FearlessPrimeOrder
