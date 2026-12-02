import RawCMPeriod
import Mathlib
/-!
Negative control: character projection alone cannot imply cancellation.
On the holomorphic test function f(q)=q, the same finite character
projection equals q*G, and G≠0.  Real elliptic Fourier coefficient
structure, not formal character symmetry, is essential to H1=0.
-/
namespace GPT6CompositeGauss
open GPT6HardGZK DirichletCharacter Complex
set_option maxHeartbeats 10000000

theorem character_projector_of_linear_q (q : ℂ) :
  (∑ b : ZMod 2605, χ2605 b * (q * ZMod.stdAddChar b)) =
    q * gaussSum χ2605 ZMod.stdAddChar := by
  unfold gaussSum
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro b hb
  ring

theorem character_projector_not_identically_zero :
    (∑ b : ZMod 2605,
      χ2605 b * ((1:ℂ) * ZMod.stdAddChar b)) ≠ 0 := by
  rw [character_projector_of_linear_q]
  simpa only [one_mul] using actual_E2605_gauss_sum_ne_zero

#print axioms character_projector_of_linear_q
#print axioms character_projector_not_identically_zero
end GPT6CompositeGauss
