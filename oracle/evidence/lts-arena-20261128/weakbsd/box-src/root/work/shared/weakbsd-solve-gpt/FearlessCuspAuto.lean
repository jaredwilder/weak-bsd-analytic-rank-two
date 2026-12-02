import FearlessCuspSlash
/-! An actual weight-two elliptic Fourier function satisfying the slash law
is automatically cuspidal. No separate cusp law or continuation assumed. -/
namespace FearlessCuspAuto
open Complex UpperHalfPlane Filter Set MeasureTheory Asymptotics
open Matrix SpecialLinearGroup ConjAct CongruenceSubgroup
open scoped Topology Manifold ModularForm CongruenceSubgroup MatrixGroups Pointwise
set_option maxHeartbeats 10000000
set_option maxRecDepth 20000

theorem strip_decay (E : WeierstrassCurve ℚ) (g : SL(2,ℤ)) (H : ℝ) (hH : 0≤H) :
    ∃ B:ℝ, 0≤B ∧ ∀ z:ℍ, |z.re|≤H → 1≤z.im →
      ‖(FearlessUniversalFourier.fourier E ∣[(2:ℤ)] g) z‖ ≤ B*z.im^(-1/4:ℝ) := by
  let G := mapGL ℝ g
  let K := |G 1 0| * (H+1)+|G 1 1|
  have hK : 0≤K := by unfold K; positivity
  refine ⟨FearlessCuspSlash.A E*K^(3/2:ℝ),mul_nonneg (FearlessCuspSlash.A_nonneg E) (Real.rpow_nonneg hK _),?_⟩
  intro z hx hy
  have h := FearlessCuspSlash.denom_strip G H hH z hx hy
  have hp := Real.rpow_le_rpow (norm_nonneg _) h (by norm_num : 0≤(3/2:ℝ))
  have hz := z.im_pos
  calc
    _ ≤ FearlessCuspSlash.A E*‖denom G z‖^(3/2:ℝ)/z.im^(7/4:ℝ) :=
      FearlessCuspSlash.slash_growth E g z
    _ ≤ FearlessCuspSlash.A E*(K*z.im)^(3/2:ℝ)/z.im^(7/4:ℝ) :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hp (FearlessCuspSlash.A_nonneg E)) (by positivity)
    _ = _ := by
      rw [Real.mul_rpow hK hz.le]
      simp only [mul_div_assoc]
      rw [← Real.rpow_sub hz]
      norm_num
      ring

noncomputable def slashBundle (E : WeierstrassCurve ℚ) (N:ℕ)
    (ht : FearlessUniversalCuspBuild.Transformation E N) : SlashInvariantForm (Gamma0 N) 2 where
  toFun := FearlessUniversalFourier.fourier E
  slash_action_eq' := ht

theorem slash_period (E : WeierstrassCurve ℚ) (N:ℕ) [NeZero N]
    (ht : FearlessUniversalCuspBuild.Transformation E N) (g : SL(2,ℤ)) :
    ∃ h:ℝ, 0<h ∧ Function.Periodic
      ((FearlessUniversalFourier.fourier E ∣[(2:ℤ)] g) ∘ ofComplex) (h:ℂ) := by
  let Γ : Subgroup (GL (Fin 2) ℝ) := Gamma0 N
  let Γ' := toConjAct (mapGL ℝ g)⁻¹ • Γ
  haveI : Γ'.IsArithmetic := by
    change ((toConjAct (mapGL ℝ g)⁻¹) • Γ).IsArithmetic
    simpa [(show Rat.castHom ℝ = algebraMap ℚ ℝ by rfl), map_inv, map_mapGL]
      using! Subgroup.IsArithmetic.conj Γ (mapGL ℚ g)⁻¹
  let f := SlashInvariantForm.translate (slashBundle E N ht) (mapGL ℝ g)
  refine ⟨Γ'.strictWidthInfty,Γ'.strictWidthInfty_pos,?_⟩
  have hp := SlashInvariantFormClass.periodic_comp_ofComplex f Γ'.strictWidthInfty_mem_strictPeriods
  exact hp

theorem slash_vanish (E : WeierstrassCurve ℚ) (N:ℕ) [NeZero N]
    (ht : FearlessUniversalCuspBuild.Transformation E N) (g : SL(2,ℤ)) :
    IsZeroAtImInfty (FearlessUniversalFourier.fourier E ∣[(2:ℤ)] g) := by
  obtain ⟨h,hh,hper⟩ := slash_period E N ht g
  obtain ⟨B,hB,hdec⟩ := strip_decay E g h hh.le
  let F := FearlessUniversalFourier.fourier E ∣[(2:ℤ)] g
  rw [UpperHalfPlane.isZeroAtImInfty_iff]
  intro ε hε
  have hlim : Tendsto (fun t:ℝ=>B*t^(-1/4:ℝ)) atTop (𝓝 0) := by
    have h := tendsto_rpow_neg_atTop (by norm_num : 0<(1/4:ℝ))
    simpa [neg_div] using h.const_mul B
  have hev : ∀ᶠ t:ℝ in atTop, B*t^(-1/4:ℝ) < ε :=
    hlim.eventually (gt_mem_nhds hε)
  obtain ⟨M,hM⟩ := eventually_atTop.1 hev
  refine ⟨max M 1,fun z hz=>?_⟩
  let k := ⌊z.re/h⌋
  let w : ℂ := (z:ℂ) - k • (h:ℂ)
  have hwim : w.im=z.im := by simp [w,zsmul_eq_mul]
  have hw : 0<w.im := hwim.symm ▸ z.im_pos
  let z' : ℍ := ⟨w,hw⟩
  have hzim : z'.im=z.im := hwim
  have hzre : z'.re=z.re-(k:ℝ)*h := by
    change w.re = _
    simp [w,zsmul_eq_mul]
  have hstrip : |z'.re| ≤ h := by
    rw [hzre,abs_of_nonneg (Int.sub_floor_div_mul_nonneg z.re hh)]
    exact (Int.sub_floor_div_mul_lt z.re hh).le
  have heq : F z'=F z := by
    have he := hper.sub_zsmul_eq (x:=(z:ℂ)) k
    change F (ofComplex w)=F (ofComplex (z:ℂ)) at he
    rw [ofComplex_apply_of_im_pos hw,ofComplex_apply] at he
    exact he
  change ‖F z‖ ≤ ε
  rw [← heq]
  exact (hdec z' hstrip (by rw [hzim];exact (le_max_right M 1).trans hz)).trans
    (by rw [hzim]; exact (hM z.im ((le_max_left M 1).trans hz)).le)

theorem cusp_law_of_transformation (E : WeierstrassCurve ℚ) (N : ℕ) [NeZero N]
    (ht : FearlessUniversalCuspBuild.Transformation E N) :
    FearlessUniversalCuspBuild.CuspLaw E N := by
  intro c hc
  have hc' :=
    (Subgroup.IsArithmetic.isCusp_iff_isCusp_SL2Z (Gamma0 N)).mp hc
  apply (OnePoint.isZeroAt_iff_forall_SL2Z hc').mpr
  intro g hg
  exact slash_vanish E N ht g

#print axioms strip_decay
#print axioms slash_period
#print axioms slash_vanish
#print axioms cusp_law_of_transformation
end FearlessCuspAuto
