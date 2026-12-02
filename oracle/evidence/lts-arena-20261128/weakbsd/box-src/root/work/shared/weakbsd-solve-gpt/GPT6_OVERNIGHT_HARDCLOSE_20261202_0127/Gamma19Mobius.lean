import CM19GammaMatrices
import Mathlib
/-!
Full Möbius (not just cross-multiplied) CM relations of two distinct
Hecke-prime correspondences 7 and 19 at true conductor N.
Denominators are proved nonzero from Im(tau0)>0.
-/
namespace GPT6HardTrace
open Complex
set_option maxHeartbeats 10000000

private theorem denom_nonzero_of_im_pos (z:ℂ) (hz:0<z.im) (c d:ℝ) (hc:c≠0):
   (c:ℂ)*z+(d:ℂ)≠0 := by
  intro h
  have him := congrArg Complex.im h
  have hcim : c*z.im=0 := by
    simpa [Complex.add_im,Complex.mul_im] using him
  exact (mul_ne_zero hc (ne_of_gt hz)) hcim

theorem true_CM31_p19_root8_is_Gamma0N_of_tau1 :
  ((-368509017:ℂ)*(tau (0:Fin 3)/7)+3198956) /
      ((-868611200:ℂ)*(tau (0:Fin 3)/7)+7540247) =
   (tau (0:Fin 3)+8)/19 := by
  have hpos := true_CM31_tau_in_upper_half_plane (0:Fin 3)
  have hz : 0<(tau (0:Fin 3)/7).im := by
    rw [Complex.div_im]
    norm_num [Complex.normSq_apply]
    exact hpos
  have hden := denom_nonzero_of_im_pos (tau (0:Fin 3)/7)
      hz (-868611200) 7540247 (by norm_num)
  have hcross := gamma19_a_CM_tau_cross
  have hden' : (-868611200:ℂ)*(tau (0:Fin 3)/7)+7540247 ≠ 0 := by
    convert hden using 1 <;> norm_num
  rw [div_eq_div_iff hden' (by norm_num : (19:ℂ) ≠ 0)]
  calc
    ((-368509017:ℂ)*(tau (0:Fin 3)/7)+3198956)*(19:ℂ) =
        (19:ℂ)*((-368509017:ℂ)*tau (0:Fin 3)+7*3198956)/7 := by ring
    _ = (tau (0:Fin 3)+8)*((-868611200:ℂ)*tau (0:Fin 3)+7*7540247)/7 := by rw [hcross]
    _ = (tau (0:Fin 3)+8)*((-868611200:ℂ)*(tau (0:Fin 3)/7)+7540247) := by ring

theorem true_CM31_p19_root14_is_Gamma0N_of_tau7b3 :
  ((-642807291:ℂ)*((tau (0:Fin 3)+3)/7)+281068925) /
      ((-868611200:ℂ)*((tau (0:Fin 3)+3)/7)+379802189) =
   (tau (0:Fin 3)+14)/19 := by
  have hpos := true_CM31_tau_in_upper_half_plane (0:Fin 3)
  have hz : 0<(((tau (0:Fin 3)+3)/7)).im := by
    rw [Complex.div_im]
    norm_num [Complex.normSq_apply]
    exact hpos
  have hden := denom_nonzero_of_im_pos ((tau (0:Fin 3)+3)/7)
      hz (-868611200) 379802189 (by norm_num)
  have hcross := gamma19_b_CM_tau_cross
  have hden' : (-868611200:ℂ)*((tau (0:Fin 3)+3)/7)+379802189 ≠ 0 := by
    convert hden using 1 <;> norm_num
  rw [div_eq_div_iff hden' (by norm_num : (19:ℂ) ≠ 0)]
  calc
    ((-642807291:ℂ)*((tau (0:Fin 3)+3)/7)+281068925)*(19:ℂ) =
        (19:ℂ)*((-642807291:ℂ)*(tau (0:Fin 3)+3)+7*281068925)/7 := by ring
    _ = (tau (0:Fin 3)+14)*((-868611200:ℂ)*(tau (0:Fin 3)+3)+7*379802189)/7 := by rw [hcross]
    _ = (tau (0:Fin 3)+14)*((-868611200:ℂ)*((tau (0:Fin 3)+3)/7)+379802189) := by ring

#print axioms true_CM31_p19_root8_is_Gamma0N_of_tau1
#print axioms true_CM31_p19_root14_is_Gamma0N_of_tau7b3
end GPT6HardTrace
