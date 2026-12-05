import Homothety
/-! Exact class-polynomial membership of the literal conductor-level CM periods. -/
namespace BSDClass
open Complex PeriodPair BSDCM FearlessGeometry GPT6GZKFullStrike
noncomputable section
set_option maxHeartbeats 15000000
def s0 : ℂ := 4937*t-7784
def s1 : ℂ := 7027*t-55064
def s2 : ℂ := 70632-16901*t
theorem s0_ne : s0≠0 := by
  intro h
  have H := congrArg Complex.im h
  norm_num [s0,Complex.mul_im] at H
  linarith [t_pos]
theorem s1_ne : s1≠0 := by
  intro h
  have H := congrArg Complex.im h
  norm_num [s1,Complex.mul_im] at H
  linarith [t_pos]
theorem s2_ne : s2≠0 := by
  intro h
  have H := congrArg Complex.im h
  norm_num [s2,Complex.mul_im] at H
  linarith [t_pos]
theorem actual0_eq : j (actual 0)=j base := by
  symm
  apply j_homothety (actual 0) base s0 s0_ne
  intro x
  apply lattice_scaled (actual 0) base s0 (-473) 300 (-7784) 4937 (by decide)
  · simp only [actual,base,L1,L2,double,Int.cast_neg,Int.cast_ofNat]
    rw [BSDReal.tau_expr]
    unfold s0 t
    norm_num [heegnerA,heegnerB]
    ring_nf
    rw [BSDReal.D_sq]
    ring
  · simp only [actual,base,L1,L2,double,Int.cast_neg,Int.cast_ofNat]
    unfold s0
    ring
theorem actual1_eq : j (actual 1)=j L1 := by
  symm
  apply j_homothety (actual 1) L1 s1 s1_ne
  intro x
  apply lattice_scaled (actual 1) L1 s1 (-239) 61 (-27532) 7027 (by decide)
  · simp only [actual,base,L1,L2,double,Int.cast_neg,Int.cast_ofNat]
    rw [BSDReal.tau_expr]
    unfold s1 t
    norm_num [heegnerA,heegnerB]
    ring_nf
    rw [BSDReal.D_sq]
    ring
  · simp only [actual,base,L1,L2,double,Int.cast_neg,Int.cast_ofNat]
    unfold s1
    ring
theorem actual2_eq : j (actual 2)=j L2 := by
  symm
  apply j_homothety (actual 2) L2 s2 s2_ne
  intro x
  apply lattice_scaled (actual 2) L2 s2 (-9937) 9511 17658 (-16901) (by decide)
  · simp only [actual,base,L1,L2,double,Int.cast_neg,Int.cast_ofNat]
    rw [BSDReal.tau_expr]
    unfold s2 t
    rw [show heegnerA 2=1520069600 by decide,show heegnerB 2=1710831537 by decide]
    norm_num
    ring_nf
    rw [BSDReal.D_sq]
    ring
  · simp only [actual,base,L1,L2,double,Int.cast_neg,Int.cast_ofNat]
    unfold s2
    ring
theorem all_actual_H31 (i:Fin 3) : H31 (j (actual i))=0 := by
  fin_cases i
  · change H31 (j (actual 0))=0
    rw [actual0_eq]; exact J_H31
  · change H31 (j (actual 1))=0
    rw [actual1_eq]; exact L1_H31
  · change H31 (j (actual 2))=0
    rw [actual2_eq]; exact L2_H31
theorem all_actual_P31 (i:Fin 3) : Polynomial.aeval (j (actual i)) P31=0 := by
  have h:=all_actual_H31 i
  unfold P31 H31 at *
  simpa only [map_add,map_sub,map_mul,map_pow,Polynomial.aeval_X,Polynomial.aeval_C,map_ofNat] using h
#print axioms actual0_eq
#print axioms actual1_eq
#print axioms actual2_eq
#print axioms all_actual_P31
end
end BSDClass
