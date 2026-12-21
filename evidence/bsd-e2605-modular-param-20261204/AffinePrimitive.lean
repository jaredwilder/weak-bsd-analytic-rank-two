import Cusp2605
namespace BSDTwist
open Complex
noncomputable section
set_option maxHeartbeats 6000000
def G0 (z:ℂ) : ℂ := 4 * F32 (z/4)
theorem G0_deriv (z:ℂ) (hz:0<z.im) : HasDerivAt G0 (g2 z) z := by
  have hp : 0 < (z/4).im := by rw [show (4:ℂ) = (4:ℝ) from rfl, Complex.div_ofReal_im]; positivity
  have h := ((F32_hasDerivAt (z/4) hp).comp z ((hasDerivAt_id z).div_const 4)).const_mul 4
  have he : 4 * (f32 (z/4) * (1/4)) = g2 z := by rw [f32_eq_g2,show 4*(z/4)=z by ring]; ring
  rw [he] at h
  exact h
theorem affine_const (f F : ℂ → ℂ) (a b c d : ℤ) (hdet : a*d-b*c=1) (u:ℂ)
    (hF : ∀ z:ℂ, 0<z.im → HasDerivAt F (f z) z)
    (hm : ∀ z:ℂ, 0<z.im → f ((a*z+b)/(c*z+d))=u*(c*z+d)^2*f z) :
    ∃ P:ℂ, ∀ z:ℂ, 0<z.im → F ((a*z+b)/(c*z+d))=u*F z+P := by
  set S : Set ℂ := {z:ℂ | 0<z.im}
  have hSo : IsOpen S := isOpen_lt continuous_const Complex.continuous_im
  have hSc : IsPreconnected S := (convex_halfSpace_im_gt 0).isPreconnected
  have hg : ∀ z∈S, HasDerivAt (fun w:ℂ => F ((a*w+b)/(c*w+d))-u*F w) 0 z := by
    intro z hz
    have H := ((hF _ (PeriodConst.mob_im_pos a b c d hdet z hz)).comp z (PeriodConst.mob_hasDeriv a b c d hdet z hz)).sub ((hF z hz).const_mul u)
    have hden := PeriodConst.den_ne a b c d hdet z hz
    have he : f ((a*z+b)/(c*z+d))*(1/((c:ℂ)*z+d)^2)-u*f z=0 := by
      rw [hm z hz]
      field_simp
      <;> ring
    rw [he] at H
    exact H
  have hd : DifferentiableOn ℂ (fun w:ℂ => F ((a*w+b)/(c*w+d))-u*F w) S :=
    fun z hz => (hg z hz).differentiableAt.differentiableWithinAt
  have he : S.EqOn (deriv (fun w:ℂ => F ((a*w+b)/(c*w+d))-u*F w)) 0 := fun z hz => (hg z hz).deriv
  have hI : I∈S := by show 0<I.im; simp
  refine ⟨F ((a*I+b)/(c*I+d))-u*F I, fun z hz => ?_⟩
  have H := hSo.is_const_of_deriv_eq_zero hSc hd he hz hI
  linear_combination H
theorem exists_normalized : ∃ G:ℂ→ℂ, (∀ z:ℂ,0<z.im → HasDerivAt G (g2 z) z) ∧
    (∀ z:ℂ,0<z.im → G (z+1)=I*G z) := by
  have H := affine_const g2 G0 1 1 0 1 (by norm_num) I G0_deriv
    (by intro z hz; simpa using g2_T z)
  obtain ⟨P,hP⟩:=H
  let k := P/(I-1)
  have hk : (I-1)*k=P := by dsimp [k]; field_simp [show I-1≠0 by intro h; have := congrArg Complex.im h; simp at this]
  refine ⟨fun z=>G0 z+k,fun z hz=>(G0_deriv z hz).add_const k,?_⟩
  intro z hz
  have h := hP z hz
  push_cast at h
  simp at h
  dsimp
  rw [h]
  linear_combination -hk
def G := Classical.choose exists_normalized
theorem G_deriv : ∀ z:ℂ,0<z.im → HasDerivAt G (g2 z) z := (Classical.choose_spec exists_normalized).1
theorem G_T : ∀ z:ℂ,0<z.im → G (z+1)=I*G z := (Classical.choose_spec exists_normalized).2
theorem exists_L : ∃ P:ℂ, ∀ z:ℂ,0<z.im → G (z/(2*z+1)) = -I*G z+P := by
  obtain ⟨P,hP⟩:=affine_const g2 G 1 0 2 1 (by norm_num) (-I) G_deriv
    (by intro z hz; simpa using g2_L z hz)
  exact ⟨P,by intro z hz; simpa using hP z hz⟩
def P := Classical.choose exists_L
theorem G_L : ∀ z:ℂ,0<z.im → G (z/(2*z+1)) = -I*G z+P := Classical.choose_spec exists_L
#print axioms G_T
#print axioms G_L
end
end BSDTwist
