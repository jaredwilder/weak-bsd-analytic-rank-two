import Mathlib
/-!
A general Lean kernel for nonnegative-coefficient fixed-point Horner evaluation,
using exact Nat division. This supplies soundness of the Python-style
outward-rounding arithmetic used in E2605 rational exponential Fourier nodes.
No statement about one actual node is asserted without the required input data.
-/
namespace GPT6FixedPoint
open Real

def mulFloor (S a b : ℕ) : ℕ := a*b/S
def mulUpper (S a b : ℕ) : ℕ := (a*b+S-1)/S

theorem floor_natural (S a b : ℕ) (hS : 0 < S) :
    (mulFloor S a b)*S ≤ a*b := by
  unfold mulFloor
  exact Nat.div_mul_le_self (a*b) S

theorem upper_natural (S a b : ℕ) (hS : 0 < S) :
    a*b ≤ (mulUpper S a b)*S := by
  unfold mulUpper
  let x := a*b
  change x ≤ ((x+S-1)/S)*S
  by_cases hx : x = 0
  · rw [hx]
    exact Nat.zero_le _
  · have hp : 0 < x := Nat.pos_of_ne_zero hx
    have he : x+S-1 = (x-1)+S := by omega
    rw [he, Nat.add_div_right _ hS]
    have hlt : x-1 < ((x-1)/S+1)*S := by
      simpa only [Nat.mul_comm] using (Nat.lt_mul_div_succ (x-1) hS)
    omega

theorem floor_real (S a b : ℕ) (hS : 0 < S) :
    ((mulFloor S a b : ℕ):ℝ) / S ≤ ((a:ℝ)/S)*((b:ℝ)/S) := by
  have hs : (0:ℝ) < S := by exact_mod_cast hS
  have hn := floor_natural S a b hS
  have hr : ((mulFloor S a b : ℕ):ℝ) * (S:ℝ) ≤ (a:ℝ)*(b:ℝ) := by
    exact_mod_cast hn
  apply (div_le_iff₀ hs).mpr
  rw [div_mul_eq_mul_div, mul_div_assoc]
  have hnonzero : (S:ℝ) ≠ 0 := ne_of_gt hs
  field_simp
  nlinarith [hr]

theorem upper_real (S a b : ℕ) (hS : 0 < S) :
    ((a:ℝ)/S)*((b:ℝ)/S) ≤ ((mulUpper S a b : ℕ):ℝ) / S := by
  have hs : (0:ℝ) < S := by exact_mod_cast hS
  have hn := upper_natural S a b hS
  have hr : (a:ℝ)*(b:ℝ) ≤ ((mulUpper S a b : ℕ):ℝ)*(S:ℝ) := by
    exact_mod_cast hn
  have hnonzero : (S:ℝ) ≠ 0 := ne_of_gt hs
  field_simp
  nlinarith [hr]

#print axioms floor_natural
#print axioms upper_natural
#print axioms floor_real
#print axioms upper_real
end GPT6FixedPoint
