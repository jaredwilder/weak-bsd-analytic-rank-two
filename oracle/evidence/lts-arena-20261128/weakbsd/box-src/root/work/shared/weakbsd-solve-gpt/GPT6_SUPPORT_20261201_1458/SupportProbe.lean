import FearlessSquarefreeCoeff
import E2605Prefix17
import Mathlib
set_option maxHeartbeats 10000000
namespace GPT6CM
private theorem odd_even_sq_mod4 (a b : ℤ) (ha : a % 2 = 1) (hb : b % 2 = 0) :
    (a^2+b^2)%4=1 := by
  have hax : a % 4 = 1 ∨ a % 4 = 3 := by omega
  have hbx : b % 4 = 0 ∨ b % 4 = 2 := by omega
  have hmod : (a^2+b^2)%4 = ((a%4)^2+(b%4)^2)%4 := by
    simp [Int.add_emod, pow_two, Int.mul_emod]
  rw [hmod]
  rcases hax with hax|hax <;> rcases hbx with hbx|hbx <;> simp [hax,hbx]
#print axioms odd_even_sq_mod4
end GPT6CM
