import EtaDifferential
/-! Exact eta-quotient differential equation, with exceptional j-values discharged. -/
namespace BSDArith
open Complex hiding eta
open UpperHalfPlane hiding I
open BSDCM ModularForm EisensteinSeries
noncomputable section
set_option maxHeartbeats 10000000
theorem E4_relation (z:UpperHalfPlane) :
    E₄ z^3*(h z)^2=discriminant z*(h z+256)^3 := by
  have H := (two_formula z).1
  rw [j_E] at H
  have hn := h_ne z
  have hd := discriminant_ne_zero z
  field_simp [hn,hd] at H
  linear_combination H
theorem E4_relation2 (z:UpperHalfPlane) :
    E₄ (twice z)^3*h z=discriminant (twice z)*(h z+16)^3 := by
  have H := (two_formula z).2
  rw [j_E] at H
  have hn := h_ne z
  have hd := discriminant_ne_zero (twice z)
  field_simp [hn,hd] at H
  linear_combination H
theorem E6_relation (z:UpperHalfPlane) :
    E₆ z^2*(h z)^2=discriminant z*(h z-512)^2*(h z+64) := by
  have H := discriminant_eq_E₄_cube_sub_E₆_sq z
  have H' := E4_relation z
  linear_combination H' + 1728*(h z)^2*H
theorem E6_relation2 (z:UpperHalfPlane) :
    E₆ (twice z)^2*h z=discriminant (twice z)*(h z-8)^2*(h z+64) := by
  have H := discriminant_eq_E₄_cube_sub_E₆_sq (twice z)
  have H' := E4_relation2 z
  linear_combination H' + 1728*(h z)*H
theorem B_square1 (z:UpperHalfPlane) (hn:h z+256≠0) (hn':h z-512≠0) :
    (h z+256)*B z^2=E₄ z*(h z+64) := by
  have he := j1_diff z
  have hd := discriminant_ne_zero z
  have hD := (eq_div_iff hd).mp he
  have H := congrArg (fun w:ℂ=>w^2) hD
  have H' : (discriminant z)^2*(h z-512)^2*(h z+256)^3*
      ((h z+256)*B z^2-E₄ z*(h z+64))=0 := by
    linear_combination H + E₄ z*(E₆ z^2*(h z)^2)*E4_relation z +
      E₄ z*discriminant z*(h z+256)^3*E6_relation z
  exact sub_eq_zero.mp ((mul_eq_zero.mp H').resolve_left
    (mul_ne_zero (mul_ne_zero (pow_ne_zero _ hd) (pow_ne_zero _ hn')) (pow_ne_zero _ hn)))
theorem B_square2 (z:UpperHalfPlane) (hn:h z+16≠0) (hn':h z-8≠0) :
    (h z+16)*B z^2=E₄ (twice z)*(h z+64) := by
  have he := j2_diff z
  have hd := discriminant_ne_zero (twice z)
  have hD := (eq_div_iff hd).mp he
  have H := congrArg (fun w:ℂ=>w^2) hD
  have H' : (discriminant (twice z))^2*(h z-8)^2*(h z+16)^3*
      ((h z+16)*B z^2-E₄ (twice z)*(h z+64))=0 := by
    linear_combination H + E₄ (twice z)*(E₆ (twice z)^2*h z)*E4_relation2 z +
      E₄ (twice z)*discriminant (twice z)*(h z+16)^3*E6_relation2 z
  exact sub_eq_zero.mp ((mul_eq_zero.mp H').resolve_left
    (mul_ne_zero (mul_ne_zero (pow_ne_zero _ hd) (pow_ne_zero _ hn')) (pow_ne_zero _ hn)))
theorem B_six (z:UpperHalfPlane) :
    B z^6*h z=discriminant (twice z)*(h z+64)^3 := by
  have hD : discriminant z=h z*discriminant (twice z) := by
    unfold h
    rw [div_mul_cancel₀ _ (discriminant_ne_zero _)]
  by_cases h1:h z+16=0
  · have hn:h z+256≠0 := by
      intro hh
      have H : (240:ℂ)=0 := by linear_combination hh-h1
      norm_num at H
    have hn':h z-512≠0 := by
      intro hh
      have H : (528:ℂ)=0 := by linear_combination h1-hh
      norm_num at H
    have H := congrArg (fun w:ℂ=>w^3) (B_square1 z hn hn')
    have H' : (h z+256)^3*h z*(B z^6*h z-discriminant (twice z)*(h z+64)^3)=0 := by
      linear_combination (h z)^2*H+(h z+64)^3*E4_relation z+
        (h z+256)^3*(h z+64)^3*hD
    exact sub_eq_zero.mp ((mul_eq_zero.mp H').resolve_left (mul_ne_zero (pow_ne_zero _ hn) (h_ne z)))
  · by_cases h2:h z-8=0
    · have hn:h z+256≠0 := by
        intro hh
        have H : (264:ℂ)=0 := by linear_combination hh-h2
        norm_num at H
      have hn':h z-512≠0 := by
        intro hh
        have H : (504:ℂ)=0 := by linear_combination h2-hh
        norm_num at H
      have H := congrArg (fun w:ℂ=>w^3) (B_square1 z hn hn')
      have H' : (h z+256)^3*h z*(B z^6*h z-discriminant (twice z)*(h z+64)^3)=0 := by
        linear_combination (h z)^2*H+(h z+64)^3*E4_relation z+
          (h z+256)^3*(h z+64)^3*hD
      exact sub_eq_zero.mp ((mul_eq_zero.mp H').resolve_left (mul_ne_zero (pow_ne_zero _ hn) (h_ne z)))
    · have H := congrArg (fun w:ℂ=>w^3) (B_square2 z h1 h2)
      have H' : (h z+16)^3*(B z^6*h z-discriminant (twice z)*(h z+64)^3)=0 := by
        linear_combination h z*H+(h z+64)^3*E4_relation2 z
      exact sub_eq_zero.mp ((mul_eq_zero.mp H').resolve_left (pow_ne_zero _ h1))
theorem g2_nonzero (z:UpperHalfPlane) : g2 z≠0 := by
  unfold g2
  exact mul_ne_zero (pow_ne_zero _ (eta_ne_zero z.im_pos)) (pow_ne_zero _ (eta_ne_zero (twice z).im_pos))
theorem g2_power (z:UpperHalfPlane) :
    g2 z^12=discriminant z*discriminant (twice z) := by
  unfold g2 discriminant
  change (eta z^2*eta (2*(z:ℂ))^2)^12=eta z^24*eta (2*(z:ℂ))^24
  ring
theorem B_twelve (z:UpperHalfPlane) :
    B z^12*h z^3=g2 z^12*(h z+64)^6 := by
  have H := congrArg (fun w:ℂ=>w^2) (B_six z)
  have hD : discriminant z=h z*discriminant (twice z) := by
    unfold h
    rw [div_mul_cancel₀ _ (discriminant_ne_zero _)]
  linear_combination h z*H-(h z+64)^6*g2_power z-
    discriminant (twice z)*(h z+64)^6*hD
#print axioms B_square1
#print axioms B_square2
#print axioms B_six
#print axioms B_twelve
end
end BSDArith
