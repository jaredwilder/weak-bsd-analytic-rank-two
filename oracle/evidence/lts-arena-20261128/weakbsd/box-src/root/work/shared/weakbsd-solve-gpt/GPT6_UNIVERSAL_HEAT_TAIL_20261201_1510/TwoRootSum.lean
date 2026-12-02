import SingleCoordinateRoot
import Mathlib
/-!
SOLVE campaign: a generic kernel-clean two-candidate support sum, used
to collapse the E2605 two-dimensional lattice coefficient evaluation
to a single axis with exact integer square roots.
-/
namespace GPT6FastE2605
open Finset
set_option maxHeartbeats 10000000
set_option maxRecDepth 20000

theorem finite_sum_supported_at_two_signs
    (s : Finset ℤ) (f : ℤ → ℤ) (z : ℤ)
    (hs : ∀ y ∈ s, f y ≠ 0 → y = z ∨ y = -z) :
    (∑ y ∈ s, f y) =
      (if z ∈ s then f z else 0) +
      (if z ≠ 0 ∧ -z ∈ s then f (-z) else 0) := by
  let g : ℤ → ℤ := fun y => if y ∈ s then f y else 0
  have heq : (∑ y ∈ s, f y) = ∑ y ∈ s, g y := by
    apply Finset.sum_congr rfl
    intro y hy
    simp [g,hy]
  have hzero (y:ℤ) (hy:y∈s) (hz:y≠z) (hn:y≠-z) : g y = 0 := by
    have hf : f y = 0 := by
      by_contra hh
      obtain hyes | hno := hs y hy hh
      · exact hz hyes
      · exact hn hno
    simp [g,hy,hf]
  rw [heq]
  by_cases hz0 : z=0
  · subst z
    have hsingle : (∑ y ∈ s, g y) = g 0 := by
      apply Finset.sum_eq_single 0
      · intro y hy hne
        exact hzero y hy hne (by simpa using hne)
      · intro hn
        simp [g,hn]
    rw [hsingle]
    simp [g]
  · have hpair : (∑ y ∈ s, g y) = g z + g (-z) := by
      apply Finset.sum_eq_add z (-z)
      · intro hh
        have h : (2:ℤ)*z=0 := by omega
        omega
      · intro y hy hne
        exact hzero y hy hne.1 hne.2
      · intro hn
        simp [g,hn]
      · intro hn
        simp [g,hn]
    rw [hpair]
    simp [g,hz0]

#print axioms finite_sum_supported_at_two_signs
end GPT6FastE2605
