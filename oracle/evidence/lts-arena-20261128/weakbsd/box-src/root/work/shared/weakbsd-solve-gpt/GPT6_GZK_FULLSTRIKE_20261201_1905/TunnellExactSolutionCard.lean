import TunnellEnumerationComplete
import Tunnell80755ExactDiscrepancy
import Mathlib
/-!
SEMANTIC FULL CLOSE: the 152 kernel-proved integer row counts are the
EXACT cardinalities of the sets of ALL signed integer triples
(x,y,z) satisfying the original Tunnell ternary quadratic equations.
Two crucial facts are checked in Lean:
  (a) every integral solution is inside the finite square-root bound,
  (b) signed cells at different absolute-value x,z are DISJOINT.
Therefore Finset.card_biUnion turns 152 Tunnell weighted rows into
the true integer-solution cardinalities 576 and320, not proxies.
Does not import or claim Tunnell-Waldspurger/GZK/weakBSD.
-/
namespace GPT6GZKFullStrike
set_option maxHeartbeats 100000000
set_option maxRecDepth 20000

def tunnellFullSolutions (n c:ℕ) : Finset ((ℤ×ℤ)×ℤ) :=
  (Finset.range (Nat.sqrt (n/c)+1)).biUnion (fun z =>
    (Finset.range (Nat.sqrt (n/2)+1)).biUnion (fun x =>
      tunnellSolutionCell n c x z))

theorem ternary_abs_bounds
    (n c:ℕ) (hc:0<c) (p:(ℤ×ℤ)×ℤ)
    (hEq:2*p.1.1^2+p.1.2^2+(c:ℤ)*p.2^2=(n:ℤ)) :
    p.1.1.natAbs < Nat.sqrt (n/2)+1 ∧
    p.2.natAbs < Nat.sqrt (n/c)+1 := by
  let x0 := p.1.1.natAbs
  let y0 := p.1.2.natAbs
  let z0 := p.2.natAbs
  have hnatz : c*z0*z0+2*x0*x0+y0*y0=n := by
    have hsx := Int.natAbs_sq p.1.1
    have hsy := Int.natAbs_sq p.1.2
    have hsz := Int.natAbs_sq p.2
    have hIn : (((c*z0*z0+2*x0*x0+y0*y0:ℕ):ℤ))=(n:ℤ) := by
      push_cast
      dsimp [x0,y0,z0]
      nlinarith [hsx,hsy,hsz,hEq]
    exact_mod_cast hIn
  have hs : c*z0*z0 = z0*z0*c := by ring
  have ht : 2*x0*x0 = x0*x0*2 := by ring
  rw [hs,ht] at hnatz
  have hxdiv : x0*x0 ≤ n/2 := by
    have hh : x0*x0*2 ≤ n := by omega
    exact (Nat.le_div_iff_mul_le (by omega : 0<2)).mpr hh
  have hzdiv : z0*z0 ≤ n/c := by
    have hh : z0*z0*c ≤ n := by
      nlinarith [hnatz]
    exact (Nat.le_div_iff_mul_le hc).mpr hh
  constructor
  · have hh := Nat.le_sqrt.mpr hxdiv
    omega
  · have hh := Nat.le_sqrt.mpr hzdiv
    omega

theorem tunnell_full_solutions_iff_equation
    (n c:ℕ) (hc:0<c) (p:(ℤ×ℤ)×ℤ) :
    p ∈ tunnellFullSolutions n c ↔
      2*p.1.1^2+p.1.2^2+(c:ℤ)*p.2^2=(n:ℤ) := by
  constructor
  · intro hp
    obtain ⟨z,hz,x,hx,hcell⟩ := by
      simpa only [tunnellFullSolutions,Finset.mem_biUnion] using hp
    exact tunnellSolutionCell_sound n c x z p hcell
  · intro heq
    obtain ⟨hx,hz⟩ := ternary_abs_bounds n c hc p heq
    apply Finset.mem_biUnion.mpr
    refine ⟨p.2.natAbs, Finset.mem_range.mpr hz, ?_⟩
    apply Finset.mem_biUnion.mpr
    exact ⟨p.1.1.natAbs,Finset.mem_range.mpr hx,
      every_signed_ternary_solution_in_its_unique_cell n c p heq⟩

private theorem fixed_z_cells_pairwise_disjoint
    (n c z:ℕ) :
    ((Finset.range (Nat.sqrt (n/2)+1):Finset ℕ):Set ℕ).PairwiseDisjoint
      (fun x => tunnellSolutionCell n c x z) := by
  intro x hx y hy hneq
  exact distinct_cells_disjoint n c x z y z (Or.inl hneq)

private theorem distinct_z_row_unions_disjoint
    (n c:ℕ) :
    ((Finset.range (Nat.sqrt (n/c)+1):Finset ℕ):Set ℕ).PairwiseDisjoint
      (fun z => (Finset.range (Nat.sqrt (n/2)+1)).biUnion
        (fun x => tunnellSolutionCell n c x z)) := by
  intro z hz z' hz' hneq
  apply Finset.disjoint_left.mpr
  intro p hp hq
  obtain ⟨x,hx,hcell⟩ := Finset.mem_biUnion.mp hp
  obtain ⟨x',hx',hcell'⟩ := Finset.mem_biUnion.mp hq
  have hdis := distinct_cells_disjoint n c x z x' z' (Or.inr hneq)
  exact (Finset.disjoint_left.mp hdis) hcell hcell'

theorem tunnell_actual_ternary_solution_card_exact
    (n c:ℕ) :
    (tunnellFullSolutions n c).card =
      tunnellWeightedCount n c := by
  unfold tunnellFullSolutions
  rw [Finset.card_biUnion (distinct_z_row_unions_disjoint n c)]
  change (∑ z ∈ Finset.range (Nat.sqrt (n/c)+1),
     ((Finset.range (Nat.sqrt (n/2)+1)).biUnion
       (fun x => tunnellSolutionCell n c x z)).card) =
     tunnellWeightedCount n c
  rw [tunnellWeightedCount]
  apply Finset.sum_congr rfl
  intro z hz
  rw [Finset.card_biUnion (fixed_z_cells_pairwise_disjoint n c z)]
  exact (tunnellRow_is_cardinality_sum n c z).symm

theorem E80755_actual_integer_triples_cardinalities :
    (tunnellFullSolutions 80755 8).card=576 ∧
    (tunnellFullSolutions 80755 32).card=320 := by
  rw [tunnell_actual_ternary_solution_card_exact,
    tunnell_actual_ternary_solution_card_exact]
  exact E80755_Tunnell_exact_counts

theorem E80755_actual_integer_solution_discrepancy_nonzero :
    ((tunnellFullSolutions 80755 8).card:ℤ) ≠
       2*((tunnellFullSolutions 80755 32).card:ℤ) := by
  rw [tunnell_actual_ternary_solution_card_exact,
    tunnell_actual_ternary_solution_card_exact]
  exact E80755_Tunnell_discrepancy_nonzero

#print axioms ternary_abs_bounds
#print axioms tunnell_full_solutions_iff_equation
#print axioms fixed_z_cells_pairwise_disjoint
#print axioms distinct_z_row_unions_disjoint
#print axioms tunnell_actual_ternary_solution_card_exact
#print axioms E80755_actual_integer_triples_cardinalities
#print axioms E80755_actual_integer_solution_discrepancy_nonzero
end GPT6GZKFullStrike
