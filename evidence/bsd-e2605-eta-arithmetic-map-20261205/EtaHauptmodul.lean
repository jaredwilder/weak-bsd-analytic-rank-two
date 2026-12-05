import Ramanujan
/-! Genuine level-two Hauptmodul identities from the exact lattice two-isogeny. -/
namespace BSDArith
open Complex PeriodPair BSDCM UpperHalfPlane EisensteinSeries ModularForm
noncomputable section
set_option maxHeartbeats 10000000
def L (z:UpperHalfPlane) : PeriodPair where
  ω₁ := z
  ω₂ := 1
  indep := by
    rw [LinearIndependent.pair_iff]
    intro a b h
    change (a:ℂ)*(z:ℂ)+(b:ℂ)*1=0 at h
    have H := congrArg Complex.im h
    simp [Complex.mul_im] at H
    have ha : a=0 := H.resolve_right z.im_pos.ne'
    subst a
    simpa using h
def twice (z:UpperHalfPlane) : UpperHalfPlane := ⟨2*(z:ℂ),by simp; linarith [z.im_pos]⟩
theorem L_double (z:UpperHalfPlane) : L (twice z)=double (L z) := by rfl
theorem G_eis (z:UpperHalfPlane) (n:ℕ) : (L z).G n=∑' v:Fin 2→ℤ,eisSummand (n:ℤ) v z := by
  unfold PeriodPair.G
  let e := (finTwoArrowEquiv ℤ).trans (L z).latticeEquivProd.symm.toEquiv
  rw [←e.tsum_eq (fun l:(L z).lattice=>((l:ℂ)^n)⁻¹)]
  apply tsum_congr
  intro v
  change ((((L z).latticeEquivProd.symm (v 0,v 1):(L z).lattice):ℂ)^n)⁻¹=_
  rw [(L z).latticeEquiv_symm_apply]
  simp [L,eisSummand,zpow_natCast]
theorem G_E (z:UpperHalfPlane) (n:ℕ) (hn:3≤n) :
    (L z).G n = 2*riemannZeta n*E hn z := by
  rw [G_eis,tsum_eisSummand_eq_riemannZeta_mul_eisensteinSeries hn]
  have he : E hn z=(1/2:ℂ)*eisensteinSeries (N:=1) 0 n z := by
    rw [show E hn z = (1/2:ℂ) • eisensteinSeriesSIF (N:=1) 0 n z from rfl,
      eisensteinSeriesSIF_apply]
    rfl
  rw [he]
  ring
theorem g2_E4 (z:UpperHalfPlane) : (L z).g₂=(4/3:ℂ)*(Real.pi:ℂ)^4*E₄ z := by
  unfold PeriodPair.g₂
  rw [G_E z 4 (by decide)]
  norm_num only [Nat.cast_ofNat]
  rw [riemannZeta_four]
  ring
theorem g3_E6 (z:UpperHalfPlane) : (L z).g₃=(8/27:ℂ)*(Real.pi:ℂ)^6*E₆ z := by
  unfold PeriodPair.g₃
  rw [G_E z 6 (by decide)]
  norm_num only [Nat.cast_ofNat]
  rw [BSDClass.zeta6]
  ring
theorem disc_Delta (z:UpperHalfPlane) :
    (L z).g₂^3-27*(L z).g₃^2=4096*(Real.pi:ℂ)^12*discriminant z := by
  rw [g2_E4,g3_E6,discriminant_eq_E₄_cube_sub_E₆_sq]
  ring
theorem j_E (z:UpperHalfPlane) : j (L z)=E₄ z^3/discriminant z := by
  unfold j
  rw [disc_Delta,g2_E4]
  field_simp [discriminant_ne_zero z,ofReal_ne_zero.mpr Real.pi_ne_zero]
  <;> ring
def h (z:UpperHalfPlane) : ℂ := discriminant z/discriminant (twice z)
theorem h_ne (z:UpperHalfPlane) : h z≠0 := div_ne_zero (discriminant_ne_zero z) (discriminant_ne_zero (twice z))
theorem h_disc (z:UpperHalfPlane) :
    h z=((L z).g₂^3-27*(L z).g₃^2)/((L (twice z)).g₂^3-27*(L (twice z)).g₃^2) := by
  rw [disc_Delta,disc_Delta]
  unfold h
  rw [mul_div_mul_left _ _ (mul_ne_zero (by norm_num) (pow_ne_zero _ (ofReal_ne_zero.mpr Real.pi_ne_zero)))]
theorem two_formula (z:UpperHalfPlane) :
    j (L z)=(h z+256)^3/(h z)^2 ∧ j (L (twice z))=(h z+16)^3/h z := by
  let M := double (L z)
  let e := M.weierstrassP (L z).ω₁
  let a := M.g₂
  obtain ⟨h3,h2',h3'⟩:=transform (L z)
  change M.g₃=4*e^3-a*e at h3
  change (L z).g₂=60*e^2-4*a at h2'
  change (L z).g₃=88*e^3-8*a*e at h3'
  have hn := disc_ne (L z)
  have hm := disc_ne M
  rw [h2',h3'] at hn
  change a^3-27*M.g₃^2≠0 at hm
  rw [h3] at hm
  have H1 : a^3-27*(4*e^3-a*e)^2=(a-12*e^2)^2*(a-3*e^2) := by ring
  have H2 : (60*e^2-4*a)^3-27*(88*e^3-8*a*e)^2= -64*(a-12*e^2)*(a-3*e^2)^2 := by ring
  have hn1 : a-12*e^2≠0 := by intro hh; rw [H1,hh,zero_pow (by decide),zero_mul] at hm; exact hm rfl
  have hn2 : a-3*e^2≠0 := by intro hh; rw [H1,hh,mul_zero] at hm; exact hm rfl
  have hh : h z= -64*(a-3*e^2)/(a-12*e^2) := by
    rw [h_disc,L_double,h2',h3']
    change _ = _ -- expose M
    change _ / (a^3-27*M.g₃^2)=_
    rw [h3,H1,H2]
    field_simp [hn1,hn2]
  have hL : j (L z)=1728*(60*e^2-4*a)^3/(-64*(a-12*e^2)*(a-3*e^2)^2) := by unfold j; rw [h2',h3',H2]
  have hM : j M=1728*a^3/((a-12*e^2)^2*(a-3*e^2)) := by unfold j; change 1728*a^3/(a^3-27*M.g₃^2)=_; rw [h3,H1]
  have hh256' : h z+256= -48*(60*e^2-4*a)/(a-12*e^2) := by
    apply (eq_div_iff hn1).mpr
    rw [hh,add_mul,div_mul_cancel₀ _ hn1]
    ring
  have hh16 : h z+16= -48*a/(a-12*e^2) := by
    apply (eq_div_iff hn1).mpr
    rw [hh,add_mul,div_mul_cancel₀ _ hn1]
    ring
  constructor
  · rw [hL,hh256',hh]
    generalize hu:a-12*e^2=u at *
    generalize hv:a-3*e^2=v at *
    field_simp [hn1,hn2]
    <;> ring
  · rw [L_double,hM,hh16,hh]
    generalize hu:a-12*e^2=u at *
    generalize hv:a-3*e^2=v at *
    field_simp [hn1,hn2]
    <;> ring
theorem h_algebraic (z:UpperHalfPlane) (hj:IsAlgebraic ℚ (j (L z))) : IsAlgebraic ℚ (h z) := by
  let K := integralClosure ℚ ℂ
  let J : K := ⟨j (L z),hj.isIntegral⟩
  let p : Polynomial K := Polynomial.X^3+Polynomial.C (768-J)*Polynomial.X^2+
      Polynomial.C 196608*Polynomial.X+Polynomial.C 16777216
  have hmon : p.Monic := by
    apply Polynomial.monic_of_natDegree_le_of_coeff_eq_one 3
    · unfold p; compute_degree
    · unfold p
      rw [Polynomial.coeff_add,Polynomial.coeff_add,Polynomial.coeff_add,Polynomial.coeff_C_mul_X_pow,Polynomial.coeff_X_pow]
      norm_num [Polynomial.coeff_C_mul,Polynomial.coeff_C,Polynomial.coeff_X]
  have ha : IsIntegral K (h z) := by
    refine ⟨p,hmon,?_⟩
    change Polynomial.aeval (h z) p=0
    unfold p
    simp only [map_add,map_sub,map_mul,map_pow,Polynomial.aeval_X,Polynomial.aeval_C,map_ofNat]
    have hJ : algebraMap K ℂ J=j (L z) := rfl
    rw [hJ]
    have H := (eq_div_iff (pow_ne_zero 2 (h_ne z))).mp (two_formula z).1
    linear_combination -H
  exact (isIntegral_trans (R:=ℚ) (h z) ha).isAlgebraic
#print axioms j_E
#print axioms two_formula
#print axioms h_algebraic
end
end BSDArith
