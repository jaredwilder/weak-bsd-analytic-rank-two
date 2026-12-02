import FearlessE41Wire
import FearlessE41Close
namespace FearlessE41Final
open FearlessE41Wire FearlessE41Analytic FearlessE41Analytic.E41L E41T
open Set MeasureTheory Complex
set_option maxRecDepth 200000
set_option maxHeartbeats 10000000
noncomputable def G (s : ℂ) : ℂ :=
  (164:ℂ)⁻¹ * (Real.sqrt 53792 : ℂ)^s * ((26896:ℂ)^(-s) * G41 s)
theorem Gdiff : Differentiable ℂ G := by
  unfold G
  have hn : (Real.sqrt 53792 : ℂ) ≠ 0 := ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (by norm_num)).ne'
  exact ((differentiable_const _).mul (differentiable_id.const_cpow (Or.inl hn))).mul Gr41_diff
theorem Gnonzero : G 1 ≠ 0 := by
  unfold G
  rw [cpow_one]
  exact mul_ne_zero (mul_ne_zero (by norm_num) (ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (by norm_num)).ne')) Gr41_one
theorem mellin_match (s : ℂ) (hs : 3/2 < s.re) :
    mellin (fun t => (F t : ℂ)) s * G s = E41Q.toAffine.LSeries s := by
  have hu : 0 < Real.sqrt 53792 := Real.sqrt_pos.mpr (by norm_num)
  have huC : (Real.sqrt 53792 : ℂ) ≠ 0 := ofReal_ne_zero.mpr hu.ne'
  have hfun : (fun t => (F t : ℂ)) = fun t => (164:ℂ) • ((Fr41 (Real.sqrt 53792*t):ℝ):ℂ) := by
    funext t
    simp [F,smul_eq_mul]
  rw [hfun,mellin_const_smul,mellin_comp_mul_left (fun x => (Fr41 x : ℂ)) s hu]
  rw [← Fr41_match s hs]
  have hcp : (Real.sqrt 53792 : ℂ)^(-s) * (Real.sqrt 53792 : ℂ)^s = 1 := by
    rw [← cpow_add _ _ huC]; simp
  unfold G
  simp only [smul_eq_mul]
  calc _ = ((164:ℂ)*(164:ℂ)⁻¹) * ((Real.sqrt 53792:ℂ)^(-s)*(Real.sqrt 53792:ℂ)^s) *
      (mellin (fun x => (Fr41 x : ℂ)) s * ((26896:ℂ)^(-s)*G41 s)) := by ring
    _ = _ := by rw [mul_inv_cancel₀ (by norm_num),hcp]; ring
theorem even_kernel_certificate :
    ∃ (P : WeakFEPair ℂ), P.g = P.f ∧ P.f₀ = 0 ∧ P.g₀ = 0 ∧ P.k = 2 ∧ P.ε = 1 ∧
      (∀ t, P.f t = (F t : ℂ)) ∧
      (∀ s : ℂ, 3/2 < s.re → P.Λ s * G s = E41Q.toAffine.LSeries s) := by
  obtain ⟨c,hc,hd⟩ := F_decay
  refine ⟨evenPair c hc hd,rfl,rfl,rfl,rfl,rfl,fun _ => rfl,?_⟩
  intro s hs
  rw [WeakFEPair.Λ_eq_mellin_of_zero' _ rfl rfl]
  exact mellin_match s hs

theorem E41_weakBSD_of_two_moments
    (hzero : (∫ t in Ioi (0:ℝ), (F t : ℂ)) = 0)
    (hsecond : (∫ t in Ioi (0:ℝ), Real.log t ^ 2 • (F t : ℂ)) ≠ 0) :
    WeierstrassCurve.Affine.NumberField.WeakBSD E41Q.toAffine := by
  obtain ⟨P,hfg,h0,hg,hk,he,hf,hm⟩ := even_kernel_certificate
  apply FearlessE41Close.close P G hfg h0 hg hk he Gdiff Gnonzero hm
  · have hh := FearlessClaudeJet.pair_central_jet P h0 hg 0
    simp only [iteratedDeriv_zero,pow_zero,one_smul,hf] at hh
    rw [hh]
    exact hzero
  · simpa only [hf] using hsecond

#print axioms mellin_match
#print axioms even_kernel_certificate
#print axioms E41_weakBSD_of_two_moments
end FearlessE41Final
