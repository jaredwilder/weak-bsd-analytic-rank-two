import NativeGrowth
/-! Close all cusp-decay fields once the genuine modular transformation law
is supplied. No modular transformation law is assumed implicitly. -/
namespace BSDNative
open Complex UpperHalfPlane Filter Matrix.SpecialLinearGroup
open scoped Topology MatrixGroups ModularForm Pointwise
set_option maxHeartbeats 6000000

theorem strip_shift (G : UpperHalfPlane → ℂ) (h : ℝ) (hh : 0 < h)
    (hp : Function.Periodic (G ∘ UpperHalfPlane.ofComplex) (h:ℂ)) (z : UpperHalfPlane) :
    ∃ w : UpperHalfPlane, w.im = z.im ∧ 0 ≤ w.re ∧ w.re ≤ h ∧ G w = G z := by
  let k : ℤ := ⌊z.re/h⌋
  let v : ℂ := (z:ℂ) - (k:ℂ)*(h:ℂ)
  have hv : v.im = z.im := by simp [v, Complex.sub_im, Complex.mul_im, UpperHalfPlane.coe_im]
  have hv0 : 0 < v.im := hv.symm ▸ z.im_pos
  let w : UpperHalfPlane := ⟨v,hv0⟩
  have hre : w.re = z.re - (k:ℝ)*h := by
    change v.re = _
    simp [v, Complex.sub_re, Complex.mul_re, UpperHalfPlane.coe_re]
  have hk1 := Int.floor_le (z.re/h)
  have hk2 := Int.lt_floor_add_one (z.re/h)
  change (k:ℝ) ≤ z.re/h at hk1
  change z.re/h < (k:ℝ)+1 at hk2
  have hlo := (le_div_iff₀ hh).mp hk1
  have hhi := (div_lt_iff₀ hh).mp hk2
  have he := hp.sub_int_mul_eq (x := (z:ℂ)) k
  change G (UpperHalfPlane.ofComplex v) = G (UpperHalfPlane.ofComplex (z:ℂ)) at he
  rw [UpperHalfPlane.ofComplex_apply_of_im_pos hv0,UpperHalfPlane.ofComplex_apply_of_im_pos z.im_pos] at he
  exact ⟨w,hv,by rw [hre]; linarith,by rw [hre]; nlinarith,he⟩

theorem slash_strip_bound (E : WeierstrassCurve ℚ) (M : ℝ) (hM : 0 ≤ M)
    (hb : ∀ z : UpperHalfPlane, ‖F E z‖ ≤ M / z.im^(7/4:ℝ))
    (g : SL(2,ℤ)) (h : ℝ) (hh : 0 < h)
    (z : UpperHalfPlane) (hz0 : 0 ≤ z.re) (hzh : z.re ≤ h) (hy : 1 ≤ z.im) :
    ‖(F E ∣[(2:ℤ)] g) z‖ ≤
      (M * ((|((g 1 0 : ℤ):ℝ)| *(h+1) + |((g 1 1 : ℤ):ℝ)| + 1)^(3/2:ℝ))) *
        z.im^(-(1/4:ℝ)) := by
  let d : ℝ := ‖denom (g:GL (Fin 2) ℝ) z‖
  let B : ℝ := |((g 1 0 : ℤ):ℝ)| *(h+1)+|((g 1 1 : ℤ):ℝ)| +1
  have hd : 0 < d := norm_pos_iff.mpr (denom_ne_zero _ _)
  have hy0 := z.im_pos
  have hB : 0 < B := by dsimp [B]; positivity
  have hzn : ‖(z:ℂ)‖ ≤ (h+1)*z.im := by
    calc
      _ ≤ |(z:ℂ).re| + |(z:ℂ).im| := Complex.norm_le_abs_re_add_abs_im _
      _ ≤ _ := by
        rw [coe_re,coe_im,abs_of_nonneg hz0,abs_of_pos hy0]
        nlinarith [mul_nonneg hh.le (sub_nonneg.mpr hy)]
  have hdB : d ≤ B*z.im := by
    have hc : ‖((g 1 0 : ℤ):ℂ)‖ = |((g 1 0 : ℤ):ℝ)| := by simp [Complex.norm_intCast]
    have hd' : ‖((g 1 1 : ℤ):ℂ)‖ = |((g 1 1 : ℤ):ℝ)| := by simp [Complex.norm_intCast]
    have he : denom (g:GL (Fin 2) ℝ) z = ((g 1 0 : ℤ):ℂ)*(z:ℂ)+((g 1 1 : ℤ):ℂ) := by simp [denom]
    dsimp [d]
    rw [he]
    calc
      _ ≤ ‖((g 1 0 : ℤ):ℂ)*(z:ℂ)‖ + ‖((g 1 1 : ℤ):ℂ)‖ := norm_add_le _ _
      _ ≤ |((g 1 0 : ℤ):ℝ)| *((h+1)*z.im)+|((g 1 1 : ℤ):ℝ)| := by rw [norm_mul,hc,hd']; gcongr
      _ ≤ B*z.im := by
        dsimp [B]
        nlinarith [mul_nonneg (abs_nonneg ((g 1 1:ℤ):ℝ)) (sub_nonneg.mpr hy)]
  have him : (g • z).im = z.im / d^2 := by
    rw [show g • z = (g:GL (Fin 2) ℝ) • z from rfl, UpperHalfPlane.im_smul_eq_div_normSq, ← Complex.sq_norm]
    simp [d]
  have hs : ‖(F E ∣[(2:ℤ)] g) z‖ = ‖F E (g • z)‖ / d^2 := by
    rw [ModularForm.SL_slash_apply,norm_mul,norm_zpow]
    change ‖F E (g • z)‖ * d ^ (-(2:ℤ)) = _
    simp [zpow_neg,div_eq_mul_inv]
  rw [hs]
  calc
    _ ≤ (M / (g • z).im^(7/4:ℝ))/d^2 := div_le_div_of_nonneg_right (hb _) (sq_nonneg _)
    _ = (M / z.im^(7/4:ℝ))*d^(3/2:ℝ) := by
      rw [him,Real.div_rpow hy0.le (sq_nonneg d),← Real.rpow_natCast d 2,← Real.rpow_mul hd.le]
      norm_num only [Nat.cast_ofNat]
      have he : d^(7/2:ℝ) = d^(3/2:ℝ)*d^(2:ℝ) := by rw [← Real.rpow_add hd]; norm_num
      rw [he]
      field_simp
    _ ≤ (M / z.im^(7/4:ℝ))*(B*z.im)^(3/2:ℝ) :=
      mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hd.le hdB (by norm_num)) (by positivity)
    _ = _ := by
      rw [Real.mul_rpow hB.le hy0.le]
      have he : z.im^(3/2:ℝ) = z.im^(7/4:ℝ)*z.im^(-(1/4:ℝ)) := by rw [← Real.rpow_add hy0]; norm_num
      rw [he]
      field_simp
      rfl

theorem slash_zero_of_period (E : WeierstrassCurve ℚ) [E.IsElliptic] (g : SL(2,ℤ))
    (h : ℝ) (hh : 0 < h)
    (hp : Function.Periodic ((F E ∣[(2:ℤ)] g) ∘ UpperHalfPlane.ofComplex) (h:ℂ)) :
    IsZeroAtImInfty (F E ∣[(2:ℤ)] g) := by
  obtain ⟨M,hM,hb⟩ := subquadratic_growth E
  let B : ℝ := M*((|((g 1 0 : ℤ):ℝ)| *(h+1)+|((g 1 1 : ℤ):ℝ)| +1)^(3/2:ℝ))
  have hlim : Tendsto (fun y : ℝ => B*y^(-(1/4:ℝ))) atTop (𝓝 0) := by
    have ht := (tendsto_rpow_neg_atTop (by norm_num : (0:ℝ)<1/4)).const_mul B
    simpa using ht
  rw [isZeroAtImInfty_iff]
  intro ε hε
  have hev : ∀ᶠ y : ℝ in atTop, B*y^(-(1/4:ℝ)) ≤ ε := hlim.eventually (gt_mem_nhds hε) |>.mono (fun y hy => hy.le)
  obtain ⟨A,hA⟩ := eventually_atTop.mp hev
  refine ⟨max A 1, fun z hz => ?_⟩
  obtain ⟨w,hwim,hw0,hwh,hEq⟩ := strip_shift _ h hh hp z
  have hy : 1 ≤ w.im := by rw [hwim]; exact (le_max_right _ _).trans hz
  rw [← hEq]
  exact (slash_strip_bound E M hM hb g h hh w hw0 hwh hy).trans
    (hA w.im (by rw [hwim]; exact (le_max_left _ _).trans hz))

theorem all_cusps_of_invariance (E : WeierstrassCurve ℚ) [E.IsElliptic] (N : ℕ+)
    (hs : ∀ g ∈ Subgroup.map (mapGL ℝ) (CongruenceSubgroup.Gamma0 (N:ℕ)),
      F E ∣[(2:ℤ)] g = F E)
    {c : OnePoint ℝ} (hc : IsCusp c (Subgroup.map (mapGL ℝ) (CongruenceSubgroup.Gamma0 (N:ℕ)))) :
    c.IsZeroAt (F E) 2 := by
  let Γ := Subgroup.map (mapGL ℝ) (CongruenceSubgroup.Gamma0 (N:ℕ))
  let f : SlashInvariantForm Γ 2 := ⟨F E,hs⟩
  have hc' := (Subgroup.IsArithmetic.isCusp_iff_isCusp_SL2Z Γ).mp hc
  apply (OnePoint.isZeroAt_iff_forall_SL2Z hc').mpr
  intro g hg
  let Γ' := ConjAct.toConjAct (g:GL (Fin 2) ℝ)⁻¹ • Γ
  have hAr : Γ'.IsArithmetic := by
    dsimp [Γ']
    simpa [(show Rat.castHom ℝ = algebraMap ℚ ℝ by rfl), map_inv, map_mapGL]
      using! Subgroup.IsArithmetic.conj Γ (mapGL ℚ g)⁻¹
  letI : Γ'.IsArithmetic := hAr
  let h := Γ'.strictWidthInfty
  have hh : 0 < h := Γ'.strictWidthInfty_pos
  have hp := SlashInvariantFormClass.periodic_comp_ofComplex (SlashInvariantForm.translate f (g:GL (Fin 2) ℝ)) Γ'.strictWidthInfty_mem_strictPeriods
  apply slash_zero_of_period E g h hh
  exact hp

#print axioms strip_shift
#print axioms slash_strip_bound
#print axioms slash_zero_of_period
#print axioms all_cusps_of_invariance
end BSDNative
