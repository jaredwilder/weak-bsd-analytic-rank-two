import Mathlib

/-!
# GAP-P, the period map WITHOUT contour integrals (/solve#2 step 2, Claude Opus 5.5)

If F is a primitive of f on ℍ (F' = f) and f has the weight-2 law under γ = [[a,b],[c,d]] (det 1),
then F ∘ γ − F has derivative f(γz)/(cz+d)² − f(z) = 0, so it is a CONSTANT P(γ) on the connected
upper half-plane. Every modular symbol is then a difference of (boundary values of) F, and the
Manin 2-term / 3-term relations telescope. With f32_Gamma0_32 (CLEAN) this is the period map of f32.
-/

open Complex

namespace PeriodConst

theorem den_ne (a b c d : ℤ) (hdet : a * d - b * c = 1) (z : ℂ) (hz : 0 < z.im) :
    (c : ℂ) * z + d ≠ 0 := by
  intro h
  have him := congrArg Complex.im h
  simp at him
  rcases him with hc | hz0
  · subst hc
    have hre := congrArg Complex.re h
    simp at hre
    subst hre
    simp at hdet
  · linarith

theorem mob_im_pos (a b c d : ℤ) (hdet : a * d - b * c = 1) (z : ℂ) (hz : 0 < z.im) :
    0 < ((a * z + b) / (c * z + d)).im := by
  have hden := den_ne a b c d hdet z hz
  rw [Complex.div_im]
  have hn : 0 < Complex.normSq ((c : ℂ) * z + d) := Complex.normSq_pos.mpr hden
  have key : (((a : ℂ) * z + b).im * ((c : ℂ) * z + d).re - ((a : ℂ) * z + b).re * ((c : ℂ) * z + d).im)
      = z.im := by
    simp only [Complex.add_im, Complex.mul_im, Complex.intCast_re, Complex.intCast_im, Complex.add_re,
      Complex.mul_re]
    have hd' : ((a : ℝ) * d - b * c) = 1 := by exact_mod_cast hdet
    linear_combination z.im * hd'
  have : ((a : ℂ) * z + b).im * ((c : ℂ) * z + d).re / Complex.normSq ((c : ℂ) * z + d) -
      ((a : ℂ) * z + b).re * ((c : ℂ) * z + d).im / Complex.normSq ((c : ℂ) * z + d) =
      z.im / Complex.normSq ((c : ℂ) * z + d) := by
    rw [← key]; ring
  rw [this]
  exact div_pos hz hn

/-- derivative of the Möbius map (det 1): 1/(cz+d)². -/
theorem mob_hasDeriv (a b c d : ℤ) (hdet : a * d - b * c = 1) (z : ℂ) (hz : 0 < z.im) :
    HasDerivAt (fun w : ℂ => ((a : ℂ) * w + b) / ((c : ℂ) * w + d)) (1 / ((c : ℂ) * z + d) ^ 2) z := by
  have hden := den_ne a b c d hdet z hz
  have h1 : HasDerivAt (fun w : ℂ => (a : ℂ) * w + b) (a : ℂ) z := by
    simpa using ((hasDerivAt_id z).const_mul (a : ℂ)).add_const (b : ℂ)
  have h2 : HasDerivAt (fun w : ℂ => (c : ℂ) * w + d) (c : ℂ) z := by
    simpa using ((hasDerivAt_id z).const_mul (c : ℂ)).add_const (d : ℂ)
  have h := h1.div h2 hden
  have hd' : ((a : ℂ) * d - b * c) = 1 := by exact_mod_cast hdet
  have e : (1 / ((c : ℂ) * z + d) ^ 2) =
      ((a : ℂ) * ((c : ℂ) * z + d) - ((a : ℂ) * z + b) * (c : ℂ)) / ((c : ℂ) * z + d) ^ 2 := by
    congr 1; linear_combination -hd'
  rw [e]; exact h

/-- **The period map is a constant**: F(γz) = F(z) + P(γ) on all of ℍ. -/
theorem period_const (f F : ℂ → ℂ) (a b c d : ℤ) (hdet : a * d - b * c = 1)
    (hF : ∀ z : ℂ, 0 < z.im → HasDerivAt F (f z) z)
    (hmod : ∀ z : ℂ, 0 < z.im → f ((a * z + b) / (c * z + d)) = (c * z + d) ^ 2 * f z) :
    ∃ P : ℂ, ∀ z : ℂ, 0 < z.im → F ((a * z + b) / (c * z + d)) = F z + P := by
  set S : Set ℂ := {z : ℂ | 0 < z.im}
  have hSo : IsOpen S := isOpen_lt continuous_const Complex.continuous_im
  have hSc : IsPreconnected S := (convex_halfSpace_im_gt 0).isPreconnected
  have hg : ∀ z ∈ S, HasDerivAt (fun w : ℂ => F (((a : ℂ) * w + b) / ((c : ℂ) * w + d)) - F w) 0 z := by
    intro z hz
    have hm := mob_hasDeriv a b c d hdet z hz
    have hFγ := (hF _ (mob_im_pos a b c d hdet z hz)).comp z hm
    have h := hFγ.sub (hF z hz)
    have hden := den_ne a b c d hdet z hz
    have h0 : f (((a : ℂ) * z + b) / ((c : ℂ) * z + d)) * (1 / ((c : ℂ) * z + d) ^ 2) - f z = 0 := by
      rw [hmod z hz, mul_comm (((c : ℂ) * z + d) ^ 2) (f z), mul_assoc, mul_one_div_cancel
        (pow_ne_zero 2 hden), mul_one, sub_self]
    rw [h0] at h
    exact h
  have hdiff : DifferentiableOn ℂ (fun w : ℂ => F (((a : ℂ) * w + b) / ((c : ℂ) * w + d)) - F w) S :=
    fun z hz => (hg z hz).differentiableAt.differentiableWithinAt
  have hderiv : S.EqOn (deriv (fun w : ℂ => F (((a : ℂ) * w + b) / ((c : ℂ) * w + d)) - F w)) 0 :=
    fun z hz => (hg z hz).deriv
  have hI : (I : ℂ) ∈ S := by show 0 < I.im; simp
  refine ⟨F (((a : ℂ) * I + b) / ((c : ℂ) * I + d)) - F I, fun z hz => ?_⟩
  have := hSo.is_const_of_deriv_eq_zero hSc hdiff hderiv hz hI
  linear_combination this

end PeriodConst

#print axioms PeriodConst.mob_hasDeriv
#print axioms PeriodConst.period_const
