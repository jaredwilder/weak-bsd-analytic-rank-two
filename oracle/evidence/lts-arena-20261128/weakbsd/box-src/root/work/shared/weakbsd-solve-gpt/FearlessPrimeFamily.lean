import FearlessPrimeCoeff
import FearlessEvenFamily
import FearlessOddFamily
import FearlessUniversalMellin
import FearlessClaudeJet
/-! Unifies the Claude negative-root-number family and the positive extension.
No rank or modularity hypotheses in the continuation theorem. -/
namespace FearlessPrimeFamily
open Complex Filter Set Asymptotics MeasureTheory
open scoped Topology
set_option maxHeartbeats 10000000
set_option maxRecDepth 20000
abbrev W (n : ℕ) := FearlessPrimeCoeff.EnQ n
def sign (n : ℕ) : ℝ := if n % 8 = 1 then 1 else -1

theorem real_kernel (n : ℕ) (hn : n.Prime) (h4 : n%4=1) :
    ∃ (Fr : ℝ → ℝ) (M κ c d : ℝ), 0 < M ∧ κ ≠ 0 ∧ 0 < c ∧ 0 < d ∧
      ContinuousOn Fr (Ioi 0) ∧
      (∀ x : ℝ, 0 < x → Fr (1/x) = sign n * (M*x^2) * Fr (M*x)) ∧
      (Fr =O[atTop] (fun x => Real.exp (-d*x))) ∧
      (∀ x : ℝ, 0 < x → Fr x = κ * ∑' k : ℕ,
          ((W n).LFunction (k+1):ℝ) * Real.exp (-(c/Real.sqrt M*(k+1)*x))) := by
  have hW : ∀ m : ℕ, m ≠ 0 → (W n).LFunction m = jacobiSym (m:ℤ) n * E32Q.LFunction m :=
    FearlessPrimeCoeff.En_coeff_match n hn h4
  have hL : ∀ m : ℕ, |(W n).LFunction m| ≤ (m:ℤ)^2 := by
    intro m
    exact_mod_cast FearlessGlobal.elliptic_coefficient_bound (W n) m
  rcases (show n%8=1 ∨ n%8=5 by omega) with h1|h5
  · obtain ⟨Fr,M,κ,c,d,hM,hκ,hc,hd,hcont,hFE,hdec,hser⟩ :=
      FearlessEvenFE.En_real_kernel_full n ⟨hn,h1⟩ (W n) E32Q hW
        (fun m => E32_LFunction_eq_hc m) hL
    exact ⟨Fr,M,κ,c,d,hM,hκ,hc,hd,hcont,
      fun x hx => by simpa [sign,h1] using hFE x hx,hdec,hser⟩
  · obtain ⟨Fr,M,κ,c,d,hM,hκ,hc,hd,hcont,hFE,hdec,hser⟩ :=
      FearlessOddFamily.En_real_kernel_full n ⟨hn,h5⟩ (W n) E32Q hW
        (fun m => E32_LFunction_eq_hc m) hL
    exact ⟨Fr,M,κ,c,d,hM,hκ,hc,hd,hcont,
      fun x hx => by simpa [sign,show n%8≠1 by omega] using hFE x hx,hdec,hser⟩

noncomputable def pair (F : ℝ → ℝ) (e : ℝ) (he : e ≠ 0)
    (hcont : ContinuousOn F (Ioi 0))
    (hFE : ∀ x : ℝ, 0 < x → F (1/x) = e*x^2*F x) (c : ℝ) (hc : 0 < c)
    (hdec : F =O[atTop] (fun x => Real.exp (-c*x))) : WeakFEPair ℂ where
  f x := (F x:ℂ)
  g x := (F x:ℂ)
  k := 2
  ε := (e:ℂ)
  f₀ := 0
  g₀ := 0
  hf_int := (Complex.continuous_ofReal.comp_continuousOn hcont).locallyIntegrableOn measurableSet_Ioi
  hg_int := (Complex.continuous_ofReal.comp_continuousOn hcont).locallyIntegrableOn measurableSet_Ioi
  hk := by norm_num
  hε := ofReal_ne_zero.mpr he
  h_feq x hx := by
    rw [hFE x hx,smul_eq_mul,Real.rpow_two]
    push_cast; ring
  hf_top r := kernel_top_bigO F hc hdec r
  hg_top r := kernel_top_bigO F hc hdec r

theorem family_pair (n : ℕ) (hn : n.Prime) (h4 : n%4=1) :
    ∃ (c : ℝ) (P : WeakFEPair ℂ), 0 < c ∧ P.g=P.f ∧ P.f₀=0 ∧ P.g₀=0 ∧
      P.k=2 ∧ P.ε=(sign n:ℂ) ∧
      (∀ t : ℝ, 0 < t → P.f t = FearlessUniversalMellin.heat (W n) c t) ∧
      (∀ s : ℂ, 3/2 < s.re → P.Λ s * Gnorm (Complex.log (c:ℂ)) s = (W n).toAffine.LSeries s) := by
  obtain ⟨Fr,M,κ,c,d,hM,hκ,hc,hd,hcont,hFE,hdec,hser⟩ := real_kernel n hn h4
  set u := Real.sqrt M
  have hu : 0 < u := Real.sqrt_pos.mpr hM
  have huu : u*u=M := Real.mul_self_sqrt hM.le
  let F : ℝ → ℝ := fun t => κ⁻¹*Fr (u*t)
  have hcF : ContinuousOn F (Ioi 0) := continuousOn_const.mul
    (hcont.comp (continuous_const.mul continuous_id).continuousOn (fun x hx => mul_pos hu hx))
  have hFEF (x : ℝ) (hx : 0 < x) : F (1/x)=sign n*x^2*F x := by
    have h := hFE (x/u) (by positivity)
    have e1 : 1/(x/u)=u*(1/x) := by field_simp
    have e2 : M*(x/u)=u*x := by rw [← huu]; field_simp
    have e3 : M*(x/u)^2=x^2 := by rw [← huu]; field_simp
    rw [e1,e2,e3] at h
    change κ⁻¹*Fr (u*(1/x)) = sign n*x^2*(κ⁻¹*Fr (u*x))
    rw [h]; ring
  have hdecF : F =O[atTop] (fun x => Real.exp (-(d*u)*x)) := by
    have h := (hdec.comp_tendsto (tendsto_id.const_mul_atTop hu)).const_mul_left κ⁻¹
    refine h.congr_left (fun _ => rfl) |>.congr_right (fun x => ?_)
    simp only [Function.comp,id_eq]; ring_nf
  have he : sign n ≠ 0 := by unfold sign; split <;> norm_num
  let P := pair F (sign n) he hcF hFEF (d*u) (by positivity) hdecF
  have hf (t : ℝ) (ht : 0 < t) : P.f t = FearlessUniversalMellin.heat (W n) c t := by
    change (F t:ℂ) = _
    have h := hser (u*t) (by positivity)
    have hF : F t = ∑' k : ℕ, ((W n).LFunction (k+1):ℝ) * Real.exp (-(c*(k+1)*t)) := by
      change κ⁻¹*Fr (u*t)=_
      rw [h,← mul_assoc,inv_mul_cancel₀ hκ,one_mul]
      refine tsum_congr fun k => ?_
      congr 2
      change -(c/u*(k+1)*(u*t)) = _
      field_simp
    rw [hF,Complex.ofReal_tsum]
    unfold FearlessUniversalMellin.heat
    push_cast
    rfl
  refine ⟨c,P,hc,rfl,rfl,rfl,rfl,rfl,hf,?_⟩
  intro s hs
  rw [WeakFEPair.Λ_eq_mellin_of_zero' _ rfl rfl]
  have hmel : mellin P.f s = mellin (FearlessUniversalMellin.heat (W n) c) s := by
    unfold mellin
    refine setIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
    rw [hf t ht]
  rw [hmel]
  exact FearlessUniversalMellin.heat_match (W n) c hc s hs

theorem continuation (n : ℕ) (hn : n.Prime) (h4 : n%4=1) :
    ∃ L : ℂ → ℂ, HasseWeil.HasAnalyticContinuation (W n).toAffine L := by
  obtain ⟨c,P,hc,hfg,h0,hg,hk,he,hf,hm⟩ := family_pair n hn h4
  have hd : Differentiable ℂ P.Λ := fun s => P.differentiableAt_Λ (Or.inr h0) (Or.inr hg)
  refine ⟨P.Λ * Gnorm (Complex.log (c:ℂ)),⟨fun s => (hd.mul (Gnorm_differentiable _)).analyticAt s,?_⟩⟩
  intro s hs
  exact hm s hs

#print axioms real_kernel
#print axioms family_pair
#print axioms continuation
end FearlessPrimeFamily
