import Actual2605Jacobi
import Mathlib
namespace GPT6HardGZK
open DirichletCharacter Complex
set_option maxHeartbeats 100000000
set_option maxRecDepth 10000
private instance : Fact (Nat.Prime 5) := ⟨by norm_num⟩
private instance : Fact (Nat.Prime 521) := ⟨by norm_num⟩

private theorem chi_five_quadratic : χ5^2=(1:DirichletCharacter ℂ 5) := by
  exact ((quadraticChar_isQuadratic (ZMod 5)).comp
    (Int.castRingHom ℂ)).sq_eq_one

private theorem chi_521_quadratic : χ521^2=(1:DirichletCharacter ℂ 521) := by
  exact ((quadraticChar_isQuadratic (ZMod 521)).comp
    (Int.castRingHom ℂ)).sq_eq_one

theorem actual_twist_character_square_one : χ2605^2=1 := by
  change ((DirichletCharacter.changeLevel (by decide : 5 ∣ 2605) χ5) *
     (DirichletCharacter.changeLevel (by decide : 521 ∣ 2605) χ521)) ^ 2 = 1
  rw [mul_pow,←map_pow,←map_pow,chi_five_quadratic,chi_521_quadratic,
      map_one,map_one,mul_one]

theorem actual_twist_character_inverse_eq_self : χ2605⁻¹=χ2605 := by
  apply inv_eq_of_mul_eq_one_right
  simpa only [←pow_two] using actual_twist_character_square_one

#print axioms actual_twist_character_square_one
#print axioms actual_twist_character_inverse_eq_self
end GPT6HardGZK
