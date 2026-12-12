import PrincipalRoot
/-! Exact propagation of the class polynomial to both neighbors of the principal lattice. -/
namespace BSDClass
open BSDCM
noncomputable section
set_option maxHeartbeats 15000000
def Q (x y:ℂ) := y^2+(x+39491307)*y+(x^2+39491307*x-58682638134)
def bigNeighbor (x:ℂ) := x^2-1487*x+39653307
theorem phi_factor (x y:ℂ) (hx:H31 x=0) :
    Phi x y=(y-bigNeighbor x)*Q x y := by
  unfold Phi bigNeighbor Q H31 at *
  linear_combination (y+x-1486)*hx
theorem cubic_neighbor (x y:ℂ) (hx:H31 x=0) (hy:Q x y=0) : H31 y=0 := by
  unfold H31 Q at *
  linear_combination hx+(y-x)*hy
theorem bigNeighbor_excluded (x:ℝ) (hx:x < -4000000) :
    annihilator (bigNeighbor (x:ℂ))≠0 := by
  let y : ℝ := x^2-1487*x+39653307
  have H := mul_pos_of_neg_of_neg (show x<0 by linarith) (show x+4000000<0 by linarith)
  have hy : 100000000 < y := by dsimp [y]; nlinarith
  have he : bigNeighbor (x:ℂ)=(y:ℂ) := by unfold bigNeighbor y; push_cast; ring
  rw [he]
  intro hz
  unfold annihilator H15 H23 H31 at hz
  have hz' : (y-16581375)^2*(y-287496)^2*(y-8000)^5*(y-1728)^5*(y+3375)^12*
      (y^2-52250000*y+12167000000)*
      (y^3+3491750*y^2-5151296875*y+12771880859375)^2*
      (y^3+39491307*y^2-58682638134*y+1566028350940383)^2=0 := by exact_mod_cast hz
  have h15 : 0<y^2-52250000*y+12167000000 := by
    nlinarith [mul_pos (show 0<y by linarith) (show 0<y-52250000 by linarith)]
  have h23 : 0<y^3+3491750*y^2-5151296875*y+12771880859375 := by
    have H := mul_pos (show 0<y by linarith) (show 0<y^2-5151296875 by nlinarith [mul_pos (show 0<y by linarith) (show 0<y-100000000 by linarith)])
    nlinarith [sq_nonneg y]
  have h31 : 0<y^3+39491307*y^2-58682638134*y+1566028350940383 := by
    have H := mul_pos (show 0<y by linarith) (show 0<y^2-58682638134 by nlinarith [mul_pos (show 0<y by linarith) (show 0<y-100000000 by linarith)])
    nlinarith [sq_nonneg y]
  simp only [mul_eq_zero,pow_eq_zero_iff (by decide : (2:ℕ)≠0),pow_eq_zero_iff (by decide : (5:ℕ)≠0),pow_eq_zero_iff (by decide : (12:ℕ)≠0)] at hz'
  rcases hz' with (((((((h|h)|h)|h)|h)|h)|h)|h) <;> linarith
theorem principal_neighbor (y:ℂ) (hp:Phi (j base) y=0) (ha:annihilator y=0) : H31 y=0 := by
  have h := phi_factor (j base) y J_H31
  rw [hp,eq_comm,mul_eq_zero] at h
  rcases h with h|h
  · have hy := sub_eq_zero.mp h
    rw [hy,J_eq] at ha
    exact False.elim (bigNeighbor_excluded J J_low ha)
  · exact cubic_neighbor _ _ J_H31 h
theorem L1_H31 : H31 (j L1)=0 := by
  apply principal_neighbor _ CM31_triangle.1
  apply triangle_annihilator _ (j L2) (j base)
  · exact CM31_triangle.2.1
  · exact CM31_triangle.2.2
  · exact CM31_triangle.1
theorem L2_H31 : H31 (j L2)=0 := by
  apply principal_neighbor
  · rw [Phi_symm]; exact CM31_triangle.2.2
  · exact triangle_annihilator _ _ _ CM31_triangle.2.2 CM31_triangle.1 CM31_triangle.2.1
#print axioms principal_neighbor
#print axioms L1_H31
#print axioms L2_H31
end
end BSDClass
