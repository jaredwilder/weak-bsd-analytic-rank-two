import Hecke19ActualFullLog
import Mathlib
/-!
CONCRETE E2605 ACTUAL HEEGNER HECKE-19 OPERATOR on upper-half-plane
elliptic LOG: for every Im z>0,
  Q(19z)+sum_{b=0..6} Q((z+b)/19)=0.
Full q-series identity now lifted with exact mathematical exponent
translations. No modular parametrization nor GZ height assumption.
-/
namespace GPT6HardTrace
open Complex GPT6HardGZK
set_option maxHeartbeats 100000000
set_option maxRecDepth 20000

/-- The actual b/19 root-of-unity periodic shift of q param. -/
theorem true_qParam_translate_nineteen (z:ℂ) (b:ZMod 19) :
  Function.Periodic.qParam 1 ((z+(b.val:ℝ):ℂ)/19) =
  Function.Periodic.qParam 1 (z/19) * ZMod.stdAddChar b := by
  have he : (z+(b.val:ℝ):ℂ)/19 =
      z/19 + (((b.val:ℝ)/19:ℝ):ℂ) := by push_cast; ring
  rw [he]
  unfold Function.Periodic.qParam
  simp only [Complex.ofReal_one,div_one]
  rw [show 2*Real.pi*I*(z/19+(((b.val:ℝ)/19:ℝ):ℂ)) =
           2*Real.pi*I*(z/19) + 2*Real.pi*I*(((b.val:ℝ)/19:ℝ):ℂ) by ring]
  rw [Complex.exp_add]
  congr 1
  rw [ZMod.stdAddChar_apply, ZMod.toCircle_apply]
  congr 1
  push_cast
  ring

/-- The dilation 19z is exactly q↦q^361 in the b/19 Fourier variable. -/
theorem true_qParam_dilate_nineteen (z:ℂ) :
   (Function.Periodic.qParam 1 (z/19))^361 =
      Function.Periodic.qParam 1 (19*z) := by
  unfold Function.Periodic.qParam
  simp only [Complex.ofReal_one,div_one]
  rw [←Complex.exp_nat_mul]
  congr 1
  push_cast
  ring

private theorem imaginary_nineteen_div_positive (z:ℂ) (hz:0<z.im) :
   0<(z/19).im := by
   rw [Complex.div_im]
   norm_num [Complex.normSq_apply]
   exact hz

/-- Strongest full Hecke19 analytic theorem: TRUE E2605 qlog at
nineteen geometric 19-isogenous upper-half-plane points sums to the
negative logarithm at the dual 19z isogeny, with eigenvalue a19=0. -/
theorem actual_E2605_Hecke19_qlog_geometric
    (z:ℂ) (hz:0<z.im) :
  (∑ b:ZMod 19, qlog (FearlessSquarefreeAnalytic.W 2605)
      ((z+(b.val:ℝ):ℂ)/19)) +
     qlog (FearlessSquarefreeAnalytic.W 2605) (19*z) = 0 := by
  have hsmall : ‖Function.Periodic.qParam 1 (z/19)‖<1 :=
    Function.Periodic.norm_qParam_lt_one (by norm_num)
      (imaginary_nineteen_div_positive z hz)
  have hh := actual_E2605_Hecke19_logarithm_qseries
      (Function.Periodic.qParam 1 (z/19)) hsmall
  rw [true_qParam_dilate_nineteen] at hh
  have hsum :
    (∑ b:ZMod 19, qlog (FearlessSquarefreeAnalytic.W 2605)
       ((z+(b.val:ℝ):ℂ)/19)) =
    (∑ b:ZMod 19,
       exactEichlerLog (FearlessSquarefreeAnalytic.W 2605)
       (Function.Periodic.qParam 1 (z/19)*ZMod.stdAddChar b)) := by
    apply Finset.sum_congr rfl
    intro b hb
    simp only [qlog,true_qParam_translate_nineteen]
  rw [hsum]
  exact hh

#print axioms true_qParam_translate_nineteen
#print axioms true_qParam_dilate_nineteen
#print axioms actual_E2605_Hecke19_qlog_geometric
end GPT6HardTrace
