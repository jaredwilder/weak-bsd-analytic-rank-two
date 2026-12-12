import TwistedPeriods
import HeegnerPointTrace
namespace BSDTwist
open Complex DirichletCharacter GPT6HardGZK FearlessGeometry
noncomputable section
set_option maxHeartbeats 8000000
abbrev gauss := gaussSum χ2605 ZMod.stdAddChar
def C : ℂ := 4*gauss/(2*Real.pi*I)
theorem C_ne : C≠0 := by
  unfold C
  exact div_ne_zero (mul_ne_zero (by norm_num) actual_E2605_gauss_sum_ne_zero)
    (mul_ne_zero (mul_ne_zero (by norm_num) (ofReal_ne_zero.mpr Real.pi_ne_zero)) I_ne_zero)
theorem U_deriv (z:ℂ) (hz:0<z.im) :
    HasDerivAt U (4*gauss*FearlessUniversalFourier.disk E (Function.Periodic.qParam 1 z)) z := by
  have H (r:ZMod 2605) : HasDerivAt (fun w:ℂ=>χ2605 r*J (w+(r.val:ℂ)/((2605:ℕ):ℂ)))
       (χ2605 r*(4*f32 (z+(r.val:ℂ)/((2605:ℕ):ℂ)))) z := by
    have him : 0 < (z+(r.val:ℂ)/((2605:ℕ):ℂ)).im := by
      simpa only [Complex.add_im,Complex.div_im,Complex.natCast_im,zero_mul,mul_zero,sub_zero,zero_div,add_zero] using hz
    have h := ((J_deriv _ him).comp z ((hasDerivAt_id z).add_const ((r.val:ℂ)/((2605:ℕ):ℂ)))).const_mul (χ2605 r)
    simpa only [Function.comp_def,id_eq,mul_one] using h
  have h := HasDerivAt.fun_sum (u:=Finset.univ) (fun r _=>H r)
  have he : (∑ r:ZMod 2605, χ2605 r*(4*f32 (z+(r.val:ℂ)/((2605:ℕ):ℂ)))) =
       4*twistForm 2605 χ2605 z := by
    unfold twistForm
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro r hr
    ring
  rw [he,exact_twist z hz,←mul_assoc] at h
  exact h
theorem U_log_diff (z w:ℂ) (hz:0<z.im) (hw:0<w.im) :
    U z-U w = C*(qlog E z-qlog E w) := by
  set S : Set ℂ := {z:ℂ | 0<z.im}
  have hSo : IsOpen S := isOpen_lt continuous_const Complex.continuous_im
  have hSc : IsPreconnected S := (convex_halfSpace_im_gt 0).isPreconnected
  have hg : ∀ z∈S, HasDerivAt (fun w:ℂ=>U w-C*qlog E w) 0 z := by
    intro z hz
    have H := (U_deriv z hz).sub ((qlog_deriv E z hz).const_mul C)
    have hc : 2*(Real.pi:ℂ)*I≠0 := mul_ne_zero (mul_ne_zero (by norm_num) (ofReal_ne_zero.mpr Real.pi_ne_zero)) I_ne_zero
    have he : 4*gauss*FearlessUniversalFourier.disk E (Function.Periodic.qParam 1 z) -
       C*(2*(Real.pi:ℂ)*I*FearlessUniversalFourier.disk E (Function.Periodic.qParam 1 z))=0 := by
      unfold C
      rw [←mul_assoc (4*gauss/(2*(Real.pi:ℂ)*I)) _ _,div_mul_cancel₀ _ hc]
      ring
    rw [he] at H
    exact H
  have hd : DifferentiableOn ℂ (fun w:ℂ=>U w-C*qlog E w) S :=
    fun z hz => (hg z hz).differentiableAt.differentiableWithinAt
  have he : S.EqOn (deriv (fun w:ℂ=>U w-C*qlog E w)) 0 := fun z hz => (hg z hz).deriv
  have H := hSo.is_const_of_deriv_eq_zero hSc hd he hz hw
  linear_combination H
theorem actual_qlog_period (a b c d:ℤ) (hd:a*d-b*c=1) (hc:(217152800:ℤ)∣c)
    (z:ℂ) (hz:0<z.im) :
    GP (C*(qlog E ((a*z+b)/(c*z+d))-qlog E z)) := by
  rw [←U_log_diff _ _ (PeriodConst.mob_im_pos a b c d hd z hz) hz]
  exact U_period a b c d hd hc z hz
theorem exists_scale : ∃ m:ℂ, m≠0 ∧ ∀ x:ℂ, GP (C*x) →
    scale 2605 (by decide)*m*x∈square.lattice := by
  by_cases hp : P=0
  · refine ⟨1,one_ne_zero,fun x hx=>?_⟩
    obtain ⟨a,b,h⟩:=hx
    rw [hp,mul_zero] at h
    have hx0 := (mul_eq_zero.mp h).resolve_left C_ne
    rw [hx0,mul_zero]
    exact zero_mem _
  · let m := C/(scale 2605 (by decide)*P)
    refine ⟨m,div_ne_zero C_ne (mul_ne_zero (scale_ne 2605 (by decide)) hp),fun x hx=>?_⟩
    obtain ⟨a,b,h⟩:=hx
    apply PeriodPair.mem_lattice.mpr
    refine ⟨a,b,?_⟩
    simp only [square, zsmul_eq_mul, mul_one]
    dsimp [m]
    have hs := scale_ne 2605 (by decide)
    field_simp
    linear_combination -h
theorem actual_point_invariant : ∃ m:ℂ, m≠0 ∧ ∀ a b c d:ℤ, a*d-b*c=1 →
    (217152800:ℤ)∣c → ∀ z:ℂ,0<z.im →
    phi 2605 (by decide) m ((a*z+b)/(c*z+d))=phi 2605 (by decide) m z := by
  obtain ⟨m,hm,hscale⟩:=exists_scale
  refine ⟨m,hm,fun a b c d hd hc z hz=>?_⟩
  let f := GPT62Night.logMap 2605 (by decide) m
  have hl := hscale _ (actual_qlog_period a b c d hd hc z hz)
  have h0 : f (qlog E ((a*z+b)/(c*z+d))-qlog E z)=0 := by
    change point 2605 (by decide) (scale 2605 (by decide)*m*(qlog E ((a*z+b)/(c*z+d))-qlog E z))=0
    exact (point_zero_iff _ _ _).mpr hl
  rw [map_sub,sub_eq_zero] at h0
  exact h0
#print axioms U_deriv
#print axioms U_log_diff
#print axioms actual_qlog_period
#print axioms exists_scale
#print axioms actual_point_invariant
end
end BSDTwist
