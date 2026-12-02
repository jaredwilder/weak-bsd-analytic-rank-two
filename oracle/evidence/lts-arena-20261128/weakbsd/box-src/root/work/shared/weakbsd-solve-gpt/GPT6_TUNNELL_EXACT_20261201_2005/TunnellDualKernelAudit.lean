import TunnellExactCardinality
import TunnellExactSolutionCard
import Mathlib
/-!
INDEPENDENT CROSS-AGENT VALIDATION: two separate Lean-kernel
proof developments of the Tunnell 80755 finite signed integer triple
count use the exact same mathematical solution set (definitional
identity), and independently derive general positive-c semantic
completeness and true cardinal equality, without conflating the
still unformalized Waldspurger theorem with a finite calculation.
-/
namespace GPT6TunnellCrossAudit
open GPT6GZKFullStrike
set_option maxHeartbeats 100000000

/-- Cross-agent representation-set identity (different source code,
same fully exact mathematical set, no copying numerical output). -/
theorem peer_and_our_full_integer_set_identical (n c:ℕ) :
  tunnellAllSolutionSet n c = tunnellFullSolutions n c := rfl

/-- Independent proofs agree that the finite set is the set of
ALL signed integer solutions of the original ternary equation. -/
theorem independent_generic_count_proofs_agree (n c:ℕ) (hc:0<c) :
    (∀ p:(ℤ×ℤ)×ℤ, p∈tunnellAllSolutionSet n c ↔
       2*p.1.1^2+p.1.2^2+(c:ℤ)*p.2^2=(n:ℤ)) ∧
    (tunnellAllSolutionSet n c).card = tunnellWeightedCount n c ∧
    (tunnellFullSolutions n c).card = tunnellWeightedCount n c := by
  refine ⟨fun p=>tunnellAllSolutionSet_iff_equation n c hc p,
    (tunnellWeightedCount_eq_all_integer_solution_card n c hc).symm,
    tunnell_actual_ternary_solution_card_exact n c⟩

/-- Full actual integer-solution counts for 80755 in both separate
Lean formalisations, no computational guess or unproved axioms. -/
theorem peer_and_ours_80755_exact_full_count :
    (tunnellAllSolutionSet 80755 8).card=576 ∧
    (tunnellAllSolutionSet 80755 32).card=320 ∧
    (tunnellFullSolutions 80755 8).card=576 ∧
    (tunnellFullSolutions 80755 32).card=320 ∧
    ((tunnellAllSolutionSet 80755 8).card:ℤ)-
      2*((tunnellAllSolutionSet 80755 32).card:ℤ)=-64 := by
  exact ⟨E80755_actual_integer_solutions_A_card,
    E80755_actual_integer_solutions_B_card,
    E80755_actual_integer_triples_cardinalities.1,
    E80755_actual_integer_triples_cardinalities.2,
    E80755_actual_integer_representations_nonzero_discrepancy⟩

#print axioms peer_and_our_full_integer_set_identical
#print axioms independent_generic_count_proofs_agree
#print axioms peer_and_ours_80755_exact_full_count
end GPT6TunnellCrossAudit
