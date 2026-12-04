import PointConj
import E2605GeometricRelease
namespace BSDReal
open Complex FearlessGeometry GPT6GZKFullStrike
noncomputable section
set_option maxHeartbeats 10000000
def perm : Equiv.Perm (Fin 3) := Equiv.swap 1 2
def ma (i:Fin 3) : ℤ := ![-3958629127,36660675839,36660675839] i
def mb (i:Fin 3) : ℤ := ![-300,19448,-300] i
def mc (i:Fin 3) : ℤ := ![65145840000,65145840000,-4223187654400] i
def md (i:Fin 3) : ℤ := ![4937,34559,34559] i
theorem mat_det (i:Fin 3) : ma i*md i-mb i*mc i=1 := by fin_cases i <;> decide
theorem mat_level (i:Fin 3) : (217152800:ℤ)∣mc i := by fin_cases i <;> decide
def fr (z:ℂ) : ℂ := -1/(217152800*z)
theorem fr_pos (z:ℂ) (hz:0<z.im) : 0<(fr z).im := by
  have hn : (217152800:ℂ)*z≠0 := mul_ne_zero (by norm_num) (by intro h; rw [h] at hz; simp at hz)
  unfold fr
  rw [Complex.div_im]
  have hi : ((217152800:ℂ)*z).im=217152800*z.im := by norm_num [Complex.mul_im]
  rw [hi]
  simp only [neg_im,one_im,neg_zero,zero_mul,neg_re,one_re,neg_mul,one_mul,sub_neg_eq_add,zero_add]
  rw [zero_div,zero_sub,neg_div,neg_neg]
  exact div_pos (mul_pos (by norm_num) hz) (Complex.normSq_pos.mpr hn)
def D : ℂ := (Real.sqrt 31:ℂ)*I
theorem D_sq : D^2 = -31 := by
  unfold D
  rw [mul_pow,←Complex.ofReal_pow,Real.sq_sqrt (by norm_num),I_sq]
  norm_num
theorem D_conj : cj D = -D := by simp [D,map_mul,Complex.conj_I]
theorem tau_expr (i:Fin 3) : tau i = (-(heegnerB i:ℂ)+D)/(2*(heegnerA i:ℂ)) := rfl
theorem tau_conj_expr (i:Fin 3) : -cj (tau i) = ((heegnerB i:ℂ)+D)/(2*(heegnerA i:ℂ)) := by
  rw [tau_expr,map_div₀,map_add,map_neg,map_intCast,D_conj,map_mul,map_natCast,show cj (2:ℂ)=2 from map_natCast cj 2]
  ring
theorem fr_tau (i:Fin 3) : fr (tau i) = ((heegnerB i:ℂ)+D)/(2*217152800*(heegnerC i:ℂ)) := by
  have hz:=tau_pos i
  have hn : tau i≠0 := by intro h; rw [h] at hz; simp at hz
  have hA : (heegnerA i:ℂ)≠0 := Nat.cast_ne_zero.mpr (ne_of_gt (A_pos i))
  have hC : (heegnerC i:ℂ)≠0 := by fin_cases i <;> norm_num [heegnerC]
  have hdisc : (heegnerB i:ℂ)^2-4*(heegnerA i:ℂ)*(heegnerC i:ℂ)= -31 := by
    fin_cases i <;> norm_num [heegnerA,heegnerB,heegnerC]
  unfold fr
  apply (div_eq_div_iff (mul_ne_zero (by norm_num) hn) (mul_ne_zero (by norm_num) hC)).2
  rw [tau_expr]
  field_simp
  linear_combination hdisc-D_sq
theorem matrix_action (i:Fin 3) :
    ((ma i:ℂ)*fr (tau i)+mb i)/((mc i:ℂ)*fr (tau i)+md i) = -cj (tau (perm i)) := by
  have hden := PeriodConst.den_ne (ma i) (mb i) (mc i) (md i) (mat_det i) _ (fr_pos _ (tau_pos i))
  apply (div_eq_iff hden).2
  rw [fr_tau,tau_conj_expr]
  have hpA : heegnerA (perm i) = ![217152800,1520069600,1520069600] i := by fin_cases i <;> decide
  have hpB : heegnerB (perm i) = ![-26390863,1710831537,-26390863] i := by fin_cases i <;> decide
  rw [hpA,hpB]
  fin_cases i <;> norm_num [ma,mb,mc,md,heegnerA,heegnerB,heegnerC] <;> ring_nf <;> rw [D_sq] <;> ring
theorem cm_conj_perm (m:ℂ) (hm:cj m=m) (hp:periodOK m) (i:Fin 3) :
    conjPoint (cmPoint m (perm i))=cmPoint m i := by
  unfold cmPoint
  rw [phi_conj m hm,←matrix_action i]
  rw [phi_period hp _ _ _ _ (mat_det i) (mat_level i) _ (fr_pos _ (tau_pos i))]
  exact E2605_phi_fricke m _ (tau_pos i)
theorem cm_trace_real (m:ℂ) (hm:cj m=m) (hp:periodOK m) :
    conjPoint (cmSum m)=cmSum m := by
  unfold cmSum
  rw [map_sum]
  calc
    _ = ∑ i:Fin 3, conjPoint (cmPoint m (perm i)) := by
      exact (Fintype.sum_equiv perm _ _ (fun i=>rfl)).symm
    _ = _ := Finset.sum_congr rfl (fun i _=>cm_conj_perm m hm hp i)
#print axioms mat_det
#print axioms mat_level
#print axioms matrix_action
#print axioms cm_conj_perm
#print axioms cm_trace_real
end
end BSDReal
