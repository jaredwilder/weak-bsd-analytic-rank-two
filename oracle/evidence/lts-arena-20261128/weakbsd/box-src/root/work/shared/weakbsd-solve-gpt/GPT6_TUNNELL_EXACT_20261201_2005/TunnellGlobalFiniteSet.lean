import TunnellFullSolutionEquivalence
import Mathlib
/-!
NO PARTIAL ROW ENUMERATION: prove finite square-root enumerator spans
ALL signed integer solutions of ternary Tunnell form.
-/
namespace GPT6GZKFullStrike
set_option maxHeartbeats 100000000
set_option maxRecDepth 20000

/-- The actual FINITE SET of all signed integer solutions, assembled
from cells with rigorously sufficient sqrt bounds. -/
def tunnellAllSolutionSet (n c:ℕ) : Finset ((ℤ×ℤ)×ℤ) :=
  (Finset.range (Nat.sqrt (n/c)+1)).biUnion fun z =>
    (Finset.range (Nat.sqrt (n/2)+1)).biUnion fun x =>
       tunnellSolutionCell n c x z

/-- Every solution of actual Tunnell ternary Diophantine equation
lies within precise upper index sqrt(n/2), sqrt(n/c), with no
floating-point approximation. -/
theorem ternary_solution_abs_bounds (n c:ℕ) (hc:0<c)
    (p:(ℤ×ℤ)×ℤ)
    (hp:2*p.1.1^2+p.1.2^2+(c:ℤ)*p.2^2=(n:ℤ)) :
    p.1.1.natAbs ≤ Nat.sqrt (n/2) ∧
    p.2.natAbs ≤ Nat.sqrt (n/c) := by
  let x := p.1.1.natAbs
  let y := p.1.2.natAbs
  let z := p.2.natAbs
  have hNat : c*z*z+2*x*x+y*y=n := by
    have hsx := Int.natAbs_sq p.1.1
    have hsy := Int.natAbs_sq p.1.2
    have hsz := Int.natAbs_sq p.2
    have hh : (((c*z*z+2*x*x+y*y:ℕ):ℤ))=(n:ℤ) := by
      push_cast
      dsimp [x,y,z]
      nlinarith [hsx,hsy,hsz,hp]
    exact_mod_cast hh
  have hx2 : x*x*2≤n := by
    nlinarith [Nat.zero_le (c*z*z), Nat.zero_le (y*y)]
  have hz2 : z*z*c≤n := by
    nlinarith [Nat.zero_le (2*x*x), Nat.zero_le (y*y)]
  constructor
  · change x≤Nat.sqrt (n/2)
    apply Nat.le_sqrt.mpr
    exact (Nat.le_div_iff_mul_le (by norm_num : 0<2)).mpr hx2
  · change z≤Nat.sqrt (n/c)
    apply Nat.le_sqrt.mpr
    exact (Nat.le_div_iff_mul_le hc).mpr hz2

/-- Exact semantic equivalence, for EVERY positive c, of the
finite sqrt-bounded enumerator and the ENTIRE infinite integer
solution set. No brute-force completeness assumption. -/
theorem tunnellAllSolutionSet_iff_equation
    (n c:ℕ) (hc:0<c) (p:(ℤ×ℤ)×ℤ) :
    p∈tunnellAllSolutionSet n c ↔
      2*p.1.1^2+p.1.2^2+(c:ℤ)*p.2^2=(n:ℤ) := by
  constructor
  · intro h
    obtain ⟨z,hz,hz'⟩ := Finset.mem_biUnion.mp h
    obtain ⟨x,hx,hcell⟩ := Finset.mem_biUnion.mp hz'
    exact tunnellSolutionCell_sound n c x z p hcell
  · intro h
    obtain ⟨hx,hz⟩ := ternary_solution_abs_bounds n c hc p h
    apply Finset.mem_biUnion.mpr
    refine ⟨p.2.natAbs, Finset.mem_range.mpr (by omega), ?_⟩
    apply Finset.mem_biUnion.mpr
    refine ⟨p.1.1.natAbs,Finset.mem_range.mpr (by omega), ?_⟩
    exact every_signed_ternary_solution_in_its_unique_cell n c p h

#print axioms ternary_solution_abs_bounds
#print axioms tunnellAllSolutionSet_iff_equation
end GPT6GZKFullStrike
