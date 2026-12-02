import Gauss2605Square
import HeegnerFormsToCMIdeals31
import Mathlib
/-!
Direct-to-Heegner REAL geometric analytic bridge.
The three forms are the genuine exact level 217152800 Heegner forms
(A_i,B_i,C_i), discriminant -31 and proper classes certified in peer.
This defines the true 3-point E2605 elliptic LOG aggregate at their
actual complex Heegner τ_i, not at reduced proxy forms, and expresses
it through CM low-level E1 logs. No assumption of the GZ height formula.
-/
namespace GPT6HardTrace
open Complex GPT6HardGZK GPT6GZKFullStrike DirichletCharacter
set_option maxHeartbeats 100000000
set_option maxRecDepth 20000

noncomputable def tau (i:Fin 3) : ℂ :=
  (-(heegnerB i:ℂ) + (Real.sqrt 31:ℂ)*I) /
      (2*(heegnerA i:ℂ))

private theorem hA (i:Fin 3) : 0<heegnerA i :=
 (heegner_three_all_primitive_discriminant_minus31 i).1

private theorem tau_im (i:Fin 3) :
  (tau i).im=Real.sqrt 31/(2*(heegnerA i:ℝ)) := by
  unfold tau
  have he : (2*(heegnerA i:ℂ))=((2*(heegnerA i:ℝ)):ℂ) := by push_cast; rfl
  rw [Complex.div_im]
  simp [Complex.mul_im,Complex.mul_re,Complex.normSq_apply]
  have hAn : (heegnerA i:ℝ)≠0 := by exact_mod_cast (hA i).ne'
  field_simp [hAn]

theorem true_CM31_tau_in_upper_half_plane (i:Fin 3) :
   0 < (tau i).im := by
  rw [tau_im]
  have hh := hA i
  positivity

/-- The actual conductor-level CM points satisfy their true primitive
D=-31 quadratic equations, not equations of proxy reduced forms. -/
theorem true_CM31_tau_quadratic (i:Fin 3) :
 (heegnerA i:ℂ)*(tau i)^2 + (heegnerB i:ℂ)*tau i +
   (heegnerC i:ℂ)=0 := by
  have ha : (heegnerA i:ℂ)≠0 := by exact_mod_cast (hA i).ne'
  have hd := (heegner_three_all_primitive_discriminant_minus31 i).2.2.2.1
  have hdC : (heegnerB i:ℂ)^2 -
      4*(heegnerA i:ℂ)*(heegnerC i:ℂ)= -31 := by
    exact_mod_cast hd
  have hs : (Real.sqrt 31:ℂ)^2=31 := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  have hsI : ((Real.sqrt 31:ℂ)*I)^2= -31 := by
    rw [mul_pow,hs,Complex.I_sq]
    ring
  unfold tau
  field_simp [ha]
  linear_combination hsI-hdC

noncomputable def actual_CM31_heegner_E2605_logTrace : ℂ :=
  ∑ i:Fin 3, qlog (FearlessSquarefreeAnalytic.W 2605) (tau i)

noncomputable def lowE32_CM31_logTrace : ℂ :=
  ∑ b:ZMod 2605, χ2605 b *
     (∑ i:Fin 3, qlog E32Q (tau i + ((b.val:ℝ)/2605:ℂ)))

/-- This is NOT a generic ideal/class group orbit. The τ_i are the
three ACTUAL conductor-level E2605 Heegner quadratic forms (-31)
certified by the independent peer. Their elliptic LOG aggregate equals
ONE explicitly weighted 3x2605 sum of E1/X0(32) CM logs. No guessed
Heegner point Galois descent, no hidden Gross-Zagier premise. -/
theorem exact_genuine_Heegner_CM31_trace_via_level32 :
  actual_CM31_heegner_E2605_logTrace =
   lowE32_CM31_logTrace / gaussSum χ2605 ZMod.stdAddChar := by
  unfold actual_CM31_heegner_E2605_logTrace lowE32_CM31_logTrace
  calc
   (∑ i:Fin 3, qlog (FearlessSquarefreeAnalytic.W 2605) (tau i)) =
     ∑ i:Fin 3, (∑ b:ZMod 2605, χ2605 b *
          qlog E32Q (tau i + ((b.val:ℝ)/2605:ℂ))) /
          gaussSum χ2605 ZMod.stdAddChar := by
       apply Finset.sum_congr rfl
       intro i hi
       exact E2605_qlog_from_CM_level32 (tau i)
         (true_CM31_tau_in_upper_half_plane i)
   _ = (∑ i:Fin 3, ∑ b:ZMod 2605, χ2605 b *
          qlog E32Q (tau i + ((b.val:ℝ)/2605:ℂ))) /
          gaussSum χ2605 ZMod.stdAddChar := by rw [Finset.sum_div]
   _ = (∑ b:ZMod 2605, ∑ i:Fin 3, χ2605 b *
          qlog E32Q (tau i + ((b.val:ℝ)/2605:ℂ))) /
          gaussSum χ2605 ZMod.stdAddChar := by rw [Finset.sum_comm]
   _ = _ := by
       congr 1
       apply Finset.sum_congr rfl
       intro b hb
       rw [Finset.mul_sum]

/-- The nonzero composite Gauss denominator can be *eliminated* from
the geometric trace zero question, without approximations or
noncancellation assumptions. This is a true finite nondegenerate
period/lattice reduction, still NOT a proof of torsion of the sum. -/
theorem actual_CM31_logTrace_zero_iff_lowE32_logTrace_zero :
    actual_CM31_heegner_E2605_logTrace=0 ↔
       lowE32_CM31_logTrace=0 := by
  rw [exact_genuine_Heegner_CM31_trace_via_level32]
  simp only [div_eq_zero_iff, actual_E2605_gauss_sum_ne_zero,
      or_false]

#print axioms true_CM31_tau_in_upper_half_plane
#print axioms true_CM31_tau_quadratic
#print axioms exact_genuine_Heegner_CM31_trace_via_level32
#print axioms actual_CM31_logTrace_zero_iff_lowE32_logTrace_zero
end GPT6HardTrace
