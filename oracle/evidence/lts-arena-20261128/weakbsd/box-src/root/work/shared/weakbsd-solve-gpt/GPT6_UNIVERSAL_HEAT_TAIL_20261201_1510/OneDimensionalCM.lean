import TwoRootSum
import E13D
import Mathlib
/-!
SOLVE campaign: formal reduction of the existing E13Cert.hcF
Gaussian lattice sum from TWO-DIMENSIONAL (2 sqrt n+1)^2 search to
ONE-DIMENSIONAL (2 sqrt n+1) search, plus just TWO integer square-root
checks per x. This is the EXACT number-theoretic coefficient and is
therefore suitable for 100000-point E2605 certificate computation.

Unlike an external Python speed-up, this mathematical equality is
proved by the Lean kernel for ALL natural n,m.
-/
namespace GPT6FastE2605
open Finset
set_option maxHeartbeats 10000000
set_option maxRecDepth 20000

def validCMpoint (n:ℕ) (x y:ℤ) : Prop :=
  x^2+y^2=(n:ℤ) ∧ x%2=1 ∧ y%2=0 ∧ (x+y)%4=1

instance (n:ℕ) (x y:ℤ) : Decidable (validCMpoint n x y) := by
  unfold validCMpoint; infer_instance

def cmPointContribution (n:ℕ) (x y:ℤ) : ℤ :=
  if validCMpoint n x y then x else 0

def hcOneDim (n m:ℕ) : ℤ :=
  ∑ x ∈ Finset.Icc (-(m:ℤ)) m,
    let y := rootAt n x
    (if y ∈ Finset.Icc (-(m:ℤ)) m then
       cmPointContribution n x y else 0) +
    (if y ≠ 0 ∧ -y ∈ Finset.Icc (-(m:ℤ)) m then
       cmPointContribution n x (-y) else 0)

private theorem innerGaussianSum_eq_twoRoots (n m:ℕ) (x:ℤ) :
    (∑ y ∈ Finset.Icc (-(m:ℤ)) m,
         cmPointContribution n x y) =
    (let y := rootAt n x
     (if y ∈ Finset.Icc (-(m:ℤ)) m then
       cmPointContribution n x y else 0) +
     (if y ≠ 0 ∧ -y ∈ Finset.Icc (-(m:ℤ)) m then
       cmPointContribution n x (-y) else 0)) := by
  have hs : ∀ y ∈ Finset.Icc (-(m:ℤ)) m,
      cmPointContribution n x y ≠ 0 →
      y = rootAt n x ∨ y = -(rootAt n x) := by
    intro y hy hc
    have hv : validCMpoint n x y := by
      by_contra hn
      simp [cmPointContribution,hn] at hc
    exact roots_have_only_two_signs n x y hv.1
  simpa only [] using
    finite_sum_supported_at_two_signs
      (Finset.Icc (-(m:ℤ)) m)
      (cmPointContribution n x) (rootAt n x) hs

theorem hcF_eq_hcOneDim (n m : ℕ) :
    E13Cert.hcF n m = hcOneDim n m := by
  unfold E13Cert.hcF hcOneDim
  rw [Finset.sum_filter, Finset.sum_product]
  apply Finset.sum_congr rfl
  intro x hx
  change
    (∑ y ∈ Finset.Icc (-(m:ℤ)) m,
       cmPointContribution n x y) =
    (let y := rootAt n x
     (if y ∈ Finset.Icc (-(m:ℤ)) m then
       cmPointContribution n x y else 0) +
     (if y ≠ 0 ∧ -y ∈ Finset.Icc (-(m:ℤ)) m then
       cmPointContribution n x (-y) else 0))
  exact innerGaussianSum_eq_twoRoots n m x

/-- Entire elliptic CM trace n evaluated with O(sqrt(n)) candidate
    x integers, rather than O(n) two-dimensional lattice cells. -/
def hcOneDimSqrt (n : ℕ) : ℤ := hcOneDim n (Nat.sqrt n)

theorem true_original_hc_equals_one_dimensional (n : ℕ) :
    hc n = hcOneDimSqrt n := by
  rw [E13Cert.hc_eq_hcF n (Nat.sqrt n)
        (Nat.sqrt_le_self n) (Nat.lt_succ_sqrt' n)]
  exact hcF_eq_hcOneDim n (Nat.sqrt n)

#print axioms hcF_eq_hcOneDim
#print axioms true_original_hc_equals_one_dimensional
end GPT6FastE2605
