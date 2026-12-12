import RealScale
namespace BSDReal
open Complex FearlessGeometry
noncomputable section
set_option maxHeartbeats 6000000
def unitEquiv (u:ℂ) (hu:u^4=1) : square.lattice ≃ square.lattice where
  toFun x := ⟨u*x,lattice_unit u x hu x.property⟩
  invFun x := ⟨u⁻¹*x,lattice_unit u⁻¹ x (by rw [inv_pow,hu,inv_one]) x.property⟩
  left_inv x := by
    have hn:u≠0 := by intro h; simp [h] at hu
    apply Subtype.ext
    change u⁻¹*(u*(x:ℂ))=x
    rw [←mul_assoc,inv_mul_cancel₀ hn,one_mul]
  right_inv x := by
    have hn:u≠0 := by intro h; simp [h] at hu
    apply Subtype.ext
    change u*(u⁻¹*(x:ℂ))=x
    rw [←mul_assoc,mul_inv_cancel₀ hn,one_mul]
theorem unit_mem_iff (u z:ℂ) (hu:u^4=1) : u*z∈square.lattice ↔ z∈square.lattice := by
  constructor
  · intro h
    have H := lattice_unit u⁻¹ _ (by rw [inv_pow,hu,inv_one]) h
    have hn:u≠0 := by intro hh; simp [hh] at hu
    rw [←mul_assoc,inv_mul_cancel₀ hn,one_mul] at H
    exact H
  · exact lattice_unit u z hu
theorem wp_unit (u z:ℂ) (hu:u^4=1) :
    square.weierstrassP (u*z)=(u^2)⁻¹*square.weierstrassP z := by
  have hn:u≠0 := by intro h; simp [h] at hu
  unfold PeriodPair.weierstrassP
  rw [←(unitEquiv u hu).tsum_eq (fun l:square.lattice=>1/(u*z-(l:ℂ))^2-1/(l:ℂ)^2),←tsum_mul_left]
  apply tsum_congr
  intro l
  change 1/(u*z-u*(l:ℂ))^2-1/(u*(l:ℂ))^2=(u^2)⁻¹*(1/(z-(l:ℂ))^2-1/(l:ℂ)^2)
  rw [←mul_sub,mul_pow,mul_pow]
  simp only [one_div,mul_inv_rev]
  ring
theorem wpd_unit (u z:ℂ) (hu:u^4=1) :
    square.derivWeierstrassP (u*z)=(u^3)⁻¹*square.derivWeierstrassP z := by
  unfold PeriodPair.derivWeierstrassP
  rw [mul_neg,←(unitEquiv u hu).tsum_eq (fun l:square.lattice=>2/(u*z-(l:ℂ))^3),←tsum_mul_left]
  congr 1
  apply tsum_congr
  intro l
  change 2/(u*z-u*(l:ℂ))^3=(u^3)⁻¹*(2/(z-(l:ℂ))^3)
  rw [←mul_sub,mul_pow]
  simp only [div_eq_mul_inv,mul_inv_rev]
  ring
#print axioms wp_unit
#print axioms wpd_unit
end
end BSDReal
