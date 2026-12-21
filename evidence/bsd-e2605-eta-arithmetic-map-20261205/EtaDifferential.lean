import EtaHauptmodul
/-! Exact derivative law of the actual eta-quotient Hauptmodul. -/
namespace BSDArith
open Complex hiding eta
open UpperHalfPlane hiding I
open PeriodPair BSDCM EisensteinSeries ModularForm Filter
open scoped Topology Manifold ModularForm
noncomputable section
set_option maxHeartbeats 10000000
def hRaw (z:ℂ) := eta z^24 / eta (2*z)^24
def B (z:UpperHalfPlane) := E2 z-2*E2 (twice z)
theorem h_raw (z:UpperHalfPlane) : hRaw z=h z := rfl
theorem eta_deriv (z:UpperHalfPlane) :
    HasDerivAt eta ((Real.pi*I/12)*E2 z*eta z) (z:ℂ) := by
  have H := logDeriv_eta_eq_E2 z
  rw [logDeriv_apply] at H
  exact ((differentiableAt_eta_of_mem_upperHalfPlaneSet z.im_pos).hasDerivAt.congr_deriv
    ((div_eq_iff (eta_ne_zero z.im_pos)).mp H))
theorem delta_raw_deriv (z:UpperHalfPlane) :
    HasDerivAt (fun w:ℂ=>eta w^24) (2*(Real.pi:ℂ)*I*E2 z*discriminant z) (z:ℂ) := by
  have H := (eta_deriv z).pow 24
  apply H.congr_deriv
  unfold discriminant
  ring
theorem h_deriv (z:UpperHalfPlane) :
    HasDerivAt hRaw (2*(Real.pi:ℂ)*I*B z*h z) (z:ℂ) := by
  have H2 : HasDerivAt (fun w:ℂ=>eta (2*w)^24)
      ((2*(Real.pi:ℂ)*I*E2 (twice z)*discriminant (twice z))*2) (z:ℂ) :=
    by simpa only [Function.comp_def,id_eq,mul_one] using (delta_raw_deriv (twice z)).comp (z:ℂ) ((hasDerivAt_id (z:ℂ)).const_mul 2)
  have hn : eta (2*(z:ℂ))^24≠0 := discriminant_ne_zero (twice z)
  have H := (delta_raw_deriv z).div H2 hn
  apply H.congr_deriv
  change _ = 2*(Real.pi:ℂ)*I*B z*h z
  unfold B h
  change (2*(Real.pi:ℂ)*I*E2 z*discriminant z*discriminant (twice z) -
     discriminant z*(2*(Real.pi:ℂ)*I*E2 (twice z)*discriminant (twice z)*2)) /
       discriminant (twice z)^2 = _
  field_simp [discriminant_ne_zero (twice z)]
  <;> ring
def jRaw (w:ℂ) := (E₄ (ofComplex w))^3/eta w^24
theorem E4_deriv (z:UpperHalfPlane) :
    HasDerivAt (E₄ ∘ ofComplex) (2*(Real.pi:ℂ)*I*((E2 z*E₄ z-E₆ z)/3)) (z:ℂ) := by
  have hd := UpperHalfPlane.mdifferentiableAt_iff.mp (E₄.holo' z)
  have he := serre4 z
  unfold Derivative.normalizedDerivOfComplex at he
  have hn := two_pi_I_ne_zero
  have he' : deriv (E₄ ∘ ofComplex) (z:ℂ)=2*(Real.pi:ℂ)*I*((E2 z*E₄ z-E₆ z)/3) := by
    calc
      _ = (2*(Real.pi:ℂ)*I)*((2*(Real.pi:ℂ)*I)⁻¹*deriv (E₄ ∘ ofComplex) (z:ℂ)) := by rw [←mul_assoc,mul_inv_cancel₀ hn,one_mul]
      _ = _ := by rw [he]
  rw [←he']
  exact hd.hasDerivAt
theorem j_deriv (z:UpperHalfPlane) :
    HasDerivAt jRaw (-(2*(Real.pi:ℂ)*I)*E₄ z^2*E₆ z/discriminant z) (z:ℂ) := by
  have H := ((E4_deriv z).pow 3).div (delta_raw_deriv z) (pow_ne_zero _ (eta_ne_zero z.im_pos))
  apply H.congr_deriv
  simp only [Function.comp_apply,ofComplex_apply_of_im_pos z.im_pos,Pi.pow_apply]
  change (3*(E₄ z)^2*(2*(Real.pi:ℂ)*I*((E2 z*E₄ z-E₆ z)/3))*discriminant z-
      (E₄ z)^3*(2*(Real.pi:ℂ)*I*E2 z*discriminant z))/(discriminant z)^2 = _
  field_simp [discriminant_ne_zero z]
  <;> ring
theorem j1_diff (z:UpperHalfPlane) :
    (h z-512)*(h z+256)^2*B z = -E₄ z^2*E₆ z*(h z)^2/discriminant z := by
  have H := (j_deriv z)
  have H' := (((h_deriv z).add_const 256).pow 3).div ((h_deriv z).pow 2) (pow_ne_zero _ (h_ne z))
  have he : jRaw =ᶠ[nhds (z:ℂ)] (fun w=> (hRaw w+256)^3/(hRaw w)^2) := by
    filter_upwards [isOpen_upperHalfPlaneSet.mem_nhds z.im_pos] with w hw
    let u : UpperHalfPlane := ⟨w,hw⟩
    have hh := (two_formula u).1
    rw [j_E] at hh
    simpa [jRaw,ofComplex_apply_of_im_pos hw,hRaw,h,discriminant,twice,u] using hh
  have heq := (H.congr_of_eventuallyEq he.symm).unique H'
  simp only [Pi.pow_apply,h_raw,Nat.cast_ofNat,Nat.reduceSub,pow_one,mul_one] at heq
  have hn := h_ne z
  have hc := two_pi_I_ne_zero
  apply mul_left_cancel₀ hc
  -- avoid expanding inverses by normalizing the derivative in an intermediate equation
  calc
    _ = ((3*(h z+256)^2*(2*(Real.pi:ℂ)*I*B z*h z))*(h z)^2-
      (h z+256)^3*(2*h z*(2*(Real.pi:ℂ)*I*B z*h z)))/((h z)^2)^2*(h z)^2 := by
      field_simp [hn]
      <;> ring
    _ = _ := by
      have hh := congrArg (fun w:ℂ=>w*(h z)^2) heq
      rw [←hh]
      ring
theorem j2_diff (z:UpperHalfPlane) :
    (h z-8)*(h z+16)^2*B z = -E₄ (twice z)^2*E₆ (twice z)*h z/discriminant (twice z) := by
  have H := (j_deriv (twice z)).comp (z:ℂ) ((hasDerivAt_id (z:ℂ)).const_mul 2)
  have H' := (((h_deriv z).add_const 16).pow 3).div (h_deriv z) (h_ne z)
  have he : (fun w=>jRaw (2*w)) =ᶠ[nhds (z:ℂ)] (fun w=> (hRaw w+16)^3/hRaw w) := by
    filter_upwards [isOpen_upperHalfPlaneSet.mem_nhds z.im_pos] with w hw
    let u : UpperHalfPlane := ⟨w,hw⟩
    have hh := (two_formula u).2
    rw [j_E] at hh
    have ht : 0<(2*w).im := by simp; linarith
    simpa [jRaw,ofComplex_apply_of_im_pos ht,twice,hRaw,h,discriminant] using hh
  have heq := (H.congr_of_eventuallyEq he.symm).unique H'
  simp only [Pi.pow_apply,h_raw,Nat.cast_ofNat,Nat.reduceSub,pow_one,mul_one] at heq
  have hn := h_ne z
  have hc : 2*(2*(Real.pi:ℂ)*I)≠0 := mul_ne_zero (by norm_num) two_pi_I_ne_zero
  apply mul_left_cancel₀ hc
  calc
    _ = ((3*(h z+16)^2*(2*(Real.pi:ℂ)*I*B z*h z))*h z-
      (h z+16)^3*(2*(Real.pi:ℂ)*I*B z*h z))/(h z)^2*h z := by
      field_simp [hn]
      <;> ring
    _ = _ := by
      have hh := congrArg (fun w:ℂ=>w*h z) heq
      rw [←hh]
      ring
#print axioms h_deriv
#print axioms j_deriv
#print axioms j1_diff
#print axioms j2_diff
end
end BSDArith
