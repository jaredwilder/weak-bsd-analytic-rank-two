import E2605FastOneDimAllCoefficients
import Mathlib
/-!
SOLVE process speedup: reduce the one-coordinate Gaussian CM coefficient
enumerator to O(√n/2) ODD x entries, since x-even contributions
are mathematically zero. The expensive integer square root of n-x²
is never evaluated for x-even terms. Exact all-n equality is
proved by the Lean kernel, no external data, no native_decide.
-/
namespace GPT6FastHarness
open Finset GPT6FastE2605
set_option maxHeartbeats 10000000
set_option maxRecDepth 20000

def cmOneTerm (n m:ℕ) (x:ℤ) : ℤ :=
  let y := GPT6FastE2605.rootAt n x
  (if y ∈ Finset.Icc (-(m:ℤ)) m then
       GPT6FastE2605.cmPointContribution n x y else 0) +
  (if y ≠ 0 ∧ -y ∈ Finset.Icc (-(m:ℤ)) m then
       GPT6FastE2605.cmPointContribution n x (-y) else 0)

def cmOddOneDim (n m : ℕ) : ℤ :=
  ∑ x ∈ (Finset.Icc (-(m:ℤ)) m).filter (fun x:ℤ => x%2=1),
    cmOneTerm n m x

private theorem cmOneTerm_even_zero (n m:ℕ) (x:ℤ)
    (hx : x%2 ≠ 1) : cmOneTerm n m x = 0 := by
  have hpoint (y:ℤ) :
      GPT6FastE2605.cmPointContribution n x y = 0 := by
    simp [GPT6FastE2605.cmPointContribution,
      GPT6FastE2605.validCMpoint,hx]
  unfold cmOneTerm
  simp only [hpoint, ite_self, zero_add]

theorem hcOneDim_odd_only_exact (n m:ℕ) :
    GPT6FastE2605.hcOneDim n m = cmOddOneDim n m := by
  change (∑ x ∈ Finset.Icc (-(m:ℤ)) m, cmOneTerm n m x) =
      ∑ x ∈ (Finset.Icc (-(m:ℤ)) m).filter (fun x:ℤ => x%2=1),
        cmOneTerm n m x
  rw [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro x hx
  by_cases hodd : x%2=1
  · simp only [if_pos hodd]
  · simp only [if_neg hodd, cmOneTerm_even_zero n m x hodd]

def fastE2605CoeffOdd (n:ℕ) : ℤ :=
  (FearlessSquarefreeCoeff.χJ 2605) n *
    cmOddOneDim n (Nat.sqrt n)

theorem true_E2605_LFunction_equals_odd_1D_sqrt_certificate
    (n:ℕ) (hn:n≠0) :
    (FearlessSquarefreeAnalytic.W 2605).LFunction n =
       fastE2605CoeffOdd n := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate n hn]
  unfold fastE2605CoeffOdd GPT6FastE2605.fastE2605Coeff1D
     GPT6FastE2605.hcOneDimSqrt
  rw [hcOneDim_odd_only_exact]

#print axioms hcOneDim_odd_only_exact
#print axioms true_E2605_LFunction_equals_odd_1D_sqrt_certificate
end GPT6FastHarness
