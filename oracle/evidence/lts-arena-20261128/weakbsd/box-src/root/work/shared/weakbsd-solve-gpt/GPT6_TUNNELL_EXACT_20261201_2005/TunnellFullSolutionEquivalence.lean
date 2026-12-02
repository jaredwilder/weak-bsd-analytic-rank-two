import Tunnell80755ExactDiscrepancy
import Mathlib
/-!
EXACT completeness of the Tunnell ternary representation enumerator.
Every integer solution of 2x²+y²+cz²=n lands in the unique cell
indexed by |x|,|z|, with y recovered as the natural square root.
Completeness is proved without a statistical/oracle assumption.
The finite range bounds and actual cardinal via biUnion are the
remaining mechanical lemmas.
-/
namespace GPT6GZKFullStrike
set_option maxHeartbeats 100000000
set_option maxRecDepth 20000

theorem signedValues_abs_index (m:ℕ) (u:ℤ)
    (hu:u∈signedValues m) : u.natAbs=m := by
  simp only [signedValues,Finset.mem_insert,Finset.mem_singleton] at hu
  rcases hu with hu|hu
  · rw [hu]
    norm_num
  · rw [hu,Int.natAbs_neg]
    norm_num

theorem signedValues_contains_int (u:ℤ) :
    u∈signedValues u.natAbs := by
  simpa only [signedValues,Finset.mem_insert,Finset.mem_singleton] using
    Int.natAbs_eq u

theorem signedTripleSet_contains_abs (p:(ℤ×ℤ)×ℤ) :
    p∈signedTripleSet p.1.1.natAbs p.1.2.natAbs p.2.natAbs := by
  apply Finset.mem_product.mpr
  constructor
  · apply Finset.mem_product.mpr
    exact ⟨signedValues_contains_int _,signedValues_contains_int _⟩
  · exact signedValues_contains_int _

theorem signedTripleSet_abs_indices (x y z:ℕ)
    (p:(ℤ×ℤ)×ℤ) (hp:p∈signedTripleSet x y z) :
    p.1.1.natAbs=x ∧ p.1.2.natAbs=y ∧ p.2.natAbs=z := by
  obtain ⟨hxy,hz⟩ := Finset.mem_product.mp hp
  obtain ⟨hx,hy⟩ := Finset.mem_product.mp hxy
  exact ⟨signedValues_abs_index x p.1.1 hx,
    signedValues_abs_index y p.1.2 hy,
    signedValues_abs_index z p.2 hz⟩

/-- All TRUE integer solutions, no bounds or approximation, land
inside the specific square-root enumerator cell with matching
absolute-value x- and z-coordinates. -/
theorem every_signed_ternary_solution_in_its_unique_cell
    (n c:ℕ) (p:(ℤ×ℤ)×ℤ)
    (hEq:2*p.1.1^2+p.1.2^2+(c:ℤ)*p.2^2=(n:ℤ)) :
    p ∈ tunnellSolutionCell n c p.1.1.natAbs p.2.natAbs := by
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
  have hb : c*z0*z0+2*x0*x0 ≤ n := by omega
  have hres : n-(c*z0*z0+2*x0*x0)=y0*y0 := by omega
  have hy : Nat.sqrt (n-(c*z0*z0+2*x0*x0))=y0 := by
    rw [hres]
    exact Nat.sqrt_eq y0
  have hpAbs : p∈signedTripleSet x0 y0 z0 :=
    signedTripleSet_contains_abs p
  change p∈tunnellSolutionCell n c x0 z0
  unfold tunnellSolutionCell
  rw [dif_pos hb]
  dsimp only
  rw [hy, if_pos hres.symm]
  exact hpAbs

theorem cell_membership_fixes_abs_indices
    (n c x z:ℕ) (p:(ℤ×ℤ)×ℤ)
    (hp:p∈tunnellSolutionCell n c x z) :
    p.1.1.natAbs = x ∧ p.2.natAbs = z := by
  have hh := hp
  unfold tunnellSolutionCell at hh
  by_cases hb : c*z*z+2*x*x≤n
  · simp only [dif_pos hb] at hh
    by_cases hs : (Nat.sqrt (n-(c*z*z+2*x*x))) *
           (Nat.sqrt (n-(c*z*z+2*x*x))) =
             n-(c*z*z+2*x*x)
    · simp only [if_pos hs] at hh
      obtain ⟨hx,_,hz⟩ :=
        signedTripleSet_abs_indices x
          (Nat.sqrt (n-(c*z*z+2*x*x))) z p hh
      exact ⟨hx,hz⟩
    · simp only [if_neg hs] at hh
      simp at hh
  · simp only [dif_neg hb] at hh
    simp at hh

theorem distinct_cells_disjoint
    (n c x z x' z':ℕ) (h:x≠x' ∨ z≠z') :
    Disjoint (tunnellSolutionCell n c x z)
      (tunnellSolutionCell n c x' z') := by
  apply Finset.disjoint_left.mpr
  intro p hp hq
  obtain ⟨hx,hz⟩ := cell_membership_fixes_abs_indices n c x z p hp
  obtain ⟨hx',hz'⟩ :=
    cell_membership_fixes_abs_indices n c x' z' p hq
  rcases h with hn|hn
  · exact hn (hx.symm.trans hx')
  · exact hn (hz.symm.trans hz')

#print axioms signedValues_abs_index
#print axioms signedValues_contains_int
#print axioms signedTripleSet_contains_abs
#print axioms signedTripleSet_abs_indices
#print axioms every_signed_ternary_solution_in_its_unique_cell
#print axioms cell_membership_fixes_abs_indices
#print axioms distinct_cells_disjoint
end GPT6GZKFullStrike
