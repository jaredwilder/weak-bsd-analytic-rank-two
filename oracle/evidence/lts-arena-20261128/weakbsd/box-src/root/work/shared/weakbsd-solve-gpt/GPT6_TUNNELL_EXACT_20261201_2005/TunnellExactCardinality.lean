import TunnellGlobalFiniteSet
import Mathlib
/-!
Final soundness & completeness: certified ternary weighted sqrt sums
EQUAL cardinality of the full signed integer solution set. Every
positive c, any n, no omitted solutions/no duplicate signs, and no
assumed unproved Tunnell analytic theorem.
-/
namespace GPT6GZKFullStrike
set_option maxHeartbeats 100000000
set_option maxRecDepth 20000

private def tunnellBand (n c z:ℕ) : Finset ((ℤ×ℤ)×ℤ) :=
  (Finset.range (Nat.sqrt (n/2)+1)).biUnion fun x =>
    tunnellSolutionCell n c x z

private theorem band_card_eq_tunnellRow (n c z:ℕ) :
  (tunnellBand n c z).card = tunnellRow n c z := by
  have hdis :
    ((↑(Finset.range (Nat.sqrt (n/2)+1)):Set ℕ)).PairwiseDisjoint
      (fun x => tunnellSolutionCell n c x z) := by
    intro x hx y hy hne
    exact distinct_cells_disjoint n c x z y z (Or.inl hne)
  change ((Finset.range (Nat.sqrt (n/2)+1)).biUnion
    (fun x => tunnellSolutionCell n c x z)).card = tunnellRow n c z
  rw [Finset.card_biUnion hdis]
  exact (tunnellRow_is_cardinality_sum n c z).symm

private theorem distinct_bands_disjoint (n c z z':ℕ) (hne:z≠z') :
    Disjoint (tunnellBand n c z) (tunnellBand n c z') := by
  apply Finset.disjoint_left.mpr
  intro p hp hp'
  obtain ⟨x,hx,hpc⟩ := Finset.mem_biUnion.mp hp
  obtain ⟨x',hx',hpc'⟩ := Finset.mem_biUnion.mp hp'
  have hdis := distinct_cells_disjoint n c x z x' z' (Or.inr hne)
  exact (Finset.disjoint_left.mp hdis) hpc hpc'

/-- The arithmetic weight is EXACTLY the cardinality of ALL signed
integer triples satisfying 2x²+y²+cz²=n: each solution appears in a
single square-root cell, and all cells are disjoint. -/
theorem tunnellWeightedCount_eq_all_integer_solution_card
    (n c:ℕ) (hc:0<c) :
    tunnellWeightedCount n c = (tunnellAllSolutionSet n c).card := by
  have hout :
    ((↑(Finset.range (Nat.sqrt (n/c)+1)):Set ℕ)).PairwiseDisjoint
      (fun z => tunnellBand n c z) := by
    intro z hz z' hz' hne
    exact distinct_bands_disjoint n c z z' hne
  change (∑ z ∈ Finset.range (Nat.sqrt (n/c)+1), tunnellRow n c z) =
    ((Finset.range (Nat.sqrt (n/c)+1)).biUnion
       (fun z => tunnellBand n c z)).card
  rw [Finset.card_biUnion hout]
  apply Finset.sum_congr rfl
  intro z hz
  exact (band_card_eq_tunnellRow n c z).symm

/-- An EXACT statement involving ALL integer representations,
not an enumerator proxy, with full mathematical equivalence. -/
theorem E80755_actual_integer_solutions_A_card :
    (tunnellAllSolutionSet 80755 8).card = 576 := by
  rw [← tunnellWeightedCount_eq_all_integer_solution_card 80755 8 (by decide)]
  exact tunnell_A_weighted_total

theorem E80755_actual_integer_solutions_B_card :
    (tunnellAllSolutionSet 80755 32).card = 320 := by
  rw [← tunnellWeightedCount_eq_all_integer_solution_card 80755 32 (by decide)]
  exact tunnell_B_weighted_total

theorem E80755_actual_integer_representations_nonzero_discrepancy :
    ((tunnellAllSolutionSet 80755 8).card:ℤ) -
      2*((tunnellAllSolutionSet 80755 32).card:ℤ) = -64 := by
  rw [E80755_actual_integer_solutions_A_card,
    E80755_actual_integer_solutions_B_card]
  norm_num

#print axioms tunnellWeightedCount_eq_all_integer_solution_card
#print axioms E80755_actual_integer_solutions_A_card
#print axioms E80755_actual_integer_solutions_B_card
#print axioms E80755_actual_integer_representations_nonzero_discrepancy
end GPT6GZKFullStrike
