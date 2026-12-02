import TunnellAll_A
import TunnellAll_B
import TunnellRepresentationSound
import Mathlib
/-!
EXACT certified nonzero ternary-form discrepancy for squarefree
n=80755=5*31*521, the congruent-number twist of E2605 by -31.

Genuine integer representation counts:
   A= #{2x²+y²+8z²=80755}  =576
   B= #{2x²+y²+32z²=80755}=320
   A-2B= -64, NONZERO.
All 152 exact z≥0 row enumerations (101 A, 51 B) are
verified by Lean decide +kernel using integer sqrt and sign
multiplicity. Their weighted sums and the exact discrepancy pass
the normal Lean kernel with standard axioms only.

Published classical Tunnell/Waldspurger relates nonzero A-2B to
nonzero central L(E80755,1). This theorem is STILL NOT in Mathlib;
we DO NOT assume it or assert any proved analytic rank or BSD.
-/
namespace GPT6GZKFullStrike
set_option maxHeartbeats 100000000
set_option maxRecDepth 20000

theorem E80755_Tunnell_exact_counts :
    tunnellWeightedCount 80755 8 = 576 ∧
    tunnellWeightedCount 80755 32 = 320 :=
  ⟨tunnell_A_weighted_total,tunnell_B_weighted_total⟩

theorem E80755_Tunnell_signed_discrepancy :
    (tunnellWeightedCount 80755 8:ℤ) -
      2*(tunnellWeightedCount 80755 32:ℤ) = -64 := by
  rw [tunnell_A_weighted_total,tunnell_B_weighted_total]
  norm_num

theorem E80755_Tunnell_discrepancy_nonzero :
    (tunnellWeightedCount 80755 8:ℤ) ≠
      2*(tunnellWeightedCount 80755 32:ℤ) := by
  intro h
  have hh := E80755_Tunnell_signed_discrepancy
  rw [h] at hh
  norm_num at hh

theorem E80755_squarefree_and_odd :
    Odd 80755 ∧ Squarefree (80755:ℕ) := by
  constructor
  · decide
  · rw [Nat.squarefree_iff_nodup_primeFactorsList]
    · decide +kernel
    · norm_num
  
#print axioms E80755_Tunnell_exact_counts
#print axioms E80755_Tunnell_signed_discrepancy
#print axioms E80755_Tunnell_discrepancy_nonzero
#print axioms E80755_squarefree_and_odd
end GPT6GZKFullStrike
