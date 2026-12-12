import PrincipalBound
/-! Isolation of the principal CM invariant by strict rational inequalities. -/
namespace BSDClass
open Complex PeriodPair BSDCM
noncomputable section
set_option maxHeartbeats 8000000
def u : ℝ := 1+240*S 3
def v : ℝ := 1-504*S 5
def J : ℝ := 1728*u^3/(u^3-v^2)
theorem u_bounds : 1-480*q≤u ∧ u≤1-120*q := by
  unfold u
  obtain ⟨hl,hu⟩:=series_bounds 3 (by decide)
  constructor <;> linarith
theorem v_bounds : 1+252*q≤v ∧ v≤1+1008*q := by
  unfold v
  obtain ⟨hl,hu⟩:=series_bounds 5 (by decide)
  constructor <;> linarith
theorem u_pos : 0<u := by linarith [u_bounds.1,q_small]
theorem u_lt : u<1 := by linarith [u_bounds.2,q_pos]
theorem v_gt : 1<v := by linarith [v_bounds.1,q_pos]
theorem denominator_pos : 0<v^2-u^3 := by
  have h1 : u^3≤1 := by calc
    _ ≤ (1:ℝ)^3 := pow_le_pow_left₀ u_pos.le u_lt.le _
    _ = _ := by norm_num
  have h2 : (1:ℝ)^2<v^2 := pow_lt_pow_left₀ v_gt zero_le_one (by decide)
  linarith
theorem u_cube_lower : 1-1440*q≤u^3 := by
  have h := mul_nonneg (sq_nonneg (u-1)) (show 0≤u+2 by linarith [u_pos])
  nlinarith [u_bounds.1]
theorem denominator_upper : v^2-u^3≤4000*q := by
  have hv : v^2≤(1+1008*q)^2 :=
    pow_le_pow_left₀ (by linarith [v_gt]) v_bounds.2 _
  have hq : q^2≤q/10000000 := by
    have H := mul_nonneg q_pos.le (sub_nonneg.mpr q_small.le)
    nlinarith
  nlinarith [u_cube_lower]
theorem J_low : J < -4000000 := by
  have hc : u^3-v^2<0 := by linarith [denominator_pos]
  unfold J
  apply (div_lt_iff_of_neg hc).mpr
  have hden := denominator_upper
  have hu := u_cube_lower
  linarith [q_small]
theorem J_eq : j base=(J:ℂ) := by
  unfold j J
  push_cast
  rw [g2_series,g3_series]
  have hu : (u:ℂ)=1+240*(S 3:ℂ) := by unfold u;push_cast;ring
  have hv : (v:ℂ)=1-504*(S 5:ℂ) := by unfold v;push_cast;ring
  rw [←hu,←hv]
  have hp : (Real.pi:ℂ)≠0 := ofReal_ne_zero.mpr Real.pi_ne_zero
  have hd : (u:ℂ)^3-(v:ℂ)^2≠0 := by
    exact_mod_cast (show u^3-v^2≠0 by linarith [denominator_pos])
  let k : ℂ := (64/27)*(Real.pi:ℂ)^12
  have hk : k≠0 := mul_ne_zero (by norm_num) (pow_ne_zero _ hp)
  have hn : 1728*(4/3*(Real.pi:ℂ)^4*(u:ℂ))^3 = k*(1728*(u:ℂ)^3) := by unfold k; ring
  have hD : (4/3*(Real.pi:ℂ)^4*(u:ℂ))^3-27*(8/27*(Real.pi:ℂ)^6*(v:ℂ))^2 = k*((u:ℂ)^3-(v:ℂ)^2) := by unfold k; ring
  rw [hn,hD,mul_div_mul_left _ _ hk]
theorem J_H31 : H31 (j base)=0 := by
  have h := triangle_annihilator _ _ _ CM31_triangle.1 CM31_triangle.2.1 CM31_triangle.2.2
  rw [J_eq] at h ⊢
  unfold annihilator H15 H23 H31 at h
  unfold H31
  have h' : (J-16581375)^2*(J-287496)^2*(J-8000)^5*(J-1728)^5*(J+3375)^12*
      (J^2-52250000*J+12167000000)*
      (J^3+3491750*J^2-5151296875*J+12771880859375)^2*
      (J^3+39491307*J^2-58682638134*J+1566028350940383)^2=0 := by exact_mod_cast h
  have h15 : J^2-52250000*J+12167000000>0 := by nlinarith [J_low,sq_nonneg J]
  have h23 : J^3+3491750*J^2-5151296875*J+12771880859375<0 := by
    let x := -J-4000000
    have hx : 0<x := by unfold x; linarith [J_low]
    have he : J= -x-4000000 := by unfold x; ring
    rw [he]
    have hx3 : 0≤x^3 := pow_nonneg hx.le _
    nlinarith [sq_nonneg x]
  have he : J^3+39491307*J^2-58682638134*J+1566028350940383=0 := by
    simp only [mul_eq_zero,pow_eq_zero_iff (by decide : (2:ℕ)≠0),pow_eq_zero_iff (by decide : (5:ℕ)≠0),pow_eq_zero_iff (by decide : (12:ℕ)≠0)] at h'
    rcases h' with (((((((h|h)|h)|h)|h)|h)|h)|h)
    all_goals first | exact h | linarith [J_low] | exact False.elim (h15.ne' h) | exact False.elim (h23.ne h)
  exact_mod_cast he
#print axioms J_low
#print axioms J_eq
#print axioms J_H31
end
end BSDClass
