import OneDimensionalCM
import E2605FastAllCoefficients
import Mathlib
/-!
SOLVE campaign: explicit, kernel-correct, O(sqrt(n))-work integer
formula for the ACTUAL E2605 elliptic Euler coefficient a_n
for EVERY positive n. Fully eliminates the O(n²) original Gaussian
lattice evaluation and O(n) peer sqrt×sqrt intermediate.
This formula is suitable for the 100000-term sparse Horner witness.
-/
namespace GPT6FastE2605
open FearlessSquarefreeAnalytic GPT6CM
set_option maxHeartbeats 10000000
set_option maxRecDepth 20000

def fastE2605Coeff1D (n : ℕ) : ℤ :=
  (FearlessSquarefreeCoeff.χJ 2605) n * hcOneDimSqrt n

theorem actual_E2605_coefficient_equals_1D_sqrt_certificate
    (n : ℕ) (hn : n ≠ 0) :
    (W 2605).LFunction n = fastE2605Coeff1D n := by
  rw [true_E2605_LFunction_equals_sqrt_lattice_sum n hn]
  unfold fastE2605Coefficient fastE2605Coeff1D hcOneDimSqrt
  rw [hcF_eq_hcOneDim]

/-- Every n in the original 100000 cutoff: the genuine elliptic
coefficient used by the panel is this executable 1D expression. -/
theorem actual_100000_euler_coefficient_equals_1D_sqrt_certificate
    (n : ℕ) (hn : n ∈ GPT6CloseActualEuler.selected 100000) :
    GPT6CloseActualEuler.a n = fastE2605Coeff1D n := by
  have hn0 : n ≠ 0 := by
    intro he
    subst n
    simp [GPT6CloseActualEuler.selected] at hn
  exact actual_E2605_coefficient_equals_1D_sqrt_certificate n hn0

#print axioms actual_E2605_coefficient_equals_1D_sqrt_certificate
#print axioms actual_100000_euler_coefficient_equals_1D_sqrt_certificate
end GPT6FastE2605
