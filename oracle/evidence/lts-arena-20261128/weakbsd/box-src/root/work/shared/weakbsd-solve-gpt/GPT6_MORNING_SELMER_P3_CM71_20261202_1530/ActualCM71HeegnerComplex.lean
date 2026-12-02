import ActualSevenLevelHeegner71
import InfiniteTrueHeegnerPointNorm
import Mathlib
/-!
The genuine seven full-conductor discriminant -71 Heegner quadratic
points, not their seven reduced-form proxies, inside the upper half
plane. Needed to feed the actual E2605 qlog and elliptic point-group
Hecke norm into the correct CM71 p=3 descent campaign.
No claim of rationality or Galois action.
-/
namespace MorningCM71Selection
open Complex GPT6AlternateCM71
set_option maxHeartbeats 10000000
set_option maxRecDepth 20000

noncomputable def tau71 (i:Fin 7) : ℂ :=
  (-(heegnerB71 i:ℂ) + (Real.sqrt 71:ℂ)*I) /
      (2*(heegnerA71 i:ℂ))

private theorem hA (i:Fin 7) : 0<heegnerA71 i :=
 (all_seven_actual_level_Heegner71_form_certificates i).1

private theorem tau71_im (i:Fin 7) :
  (tau71 i).im=Real.sqrt 71/(2*(heegnerA71 i:ℝ)) := by
  unfold tau71
  have he : (2*(heegnerA71 i:ℂ))=((2*(heegnerA71 i:ℝ)):ℂ) := by push_cast; rfl
  rw [Complex.div_im]
  simp [Complex.mul_im,Complex.mul_re,Complex.normSq_apply]
  have hAn : (heegnerA71 i:ℝ)≠0 := by exact_mod_cast (hA i).ne'
  field_simp [hAn]

/-- Actual seven conductor-N Heegner parameters all in Im z>0. -/
theorem true_CM71_seven_tau_upper_half (i:Fin 7) :
   0 < (tau71 i).im := by
  rw [tau71_im]
  have hh := hA i
  positivity

/-- Unconditional true quadratic equation of ALL seven real level-N
Heegner points. Requires true b²−4ac=−71, not a proxy root. -/
theorem true_CM71_seven_tau_quadratic (i:Fin 7) :
 (heegnerA71 i:ℂ)*(tau71 i)^2 + (heegnerB71 i:ℂ)*tau71 i +
   (heegnerC71 i:ℂ)=0 := by
  have ha : (heegnerA71 i:ℂ)≠0 := by exact_mod_cast (hA i).ne'
  have hd := (all_seven_actual_level_Heegner71_form_certificates i).2.2.1
  have hdC : (heegnerB71 i:ℂ)^2 -
      4*(heegnerA71 i:ℂ)*(heegnerC71 i:ℂ)= -71 := by
    exact_mod_cast hd
  have hs : (Real.sqrt 71:ℂ)^2=71 := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  have hsI : ((Real.sqrt 71:ℂ)*I)^2= -71 := by
    rw [mul_pow,hs,Complex.I_sq]
    ring
  unfold tau71
  field_simp [ha]
  linear_combination hsI-hdC

#print axioms true_CM71_seven_tau_upper_half
#print axioms true_CM71_seven_tau_quadratic
end MorningCM71Selection
