import CMHistogramCore
import Mathlib
/-!
CERTIFIED single-pass Gaussian histogram backend. The input is a concrete
ordered list of lattice points; every array update is computational and
its correspondence to the true mathematical lattice coefficient is a
Lean theorem with no external numerical trust.
-/
namespace GPT6CMHistogram
open Finset
set_option maxHeartbeats 10000000
set_option maxRecDepth 20000

def cmHistStep (A : Array ℤ) (xy : ℤ × ℤ) : Array ℤ :=
  A.setIfInBounds (cmNorm xy) (A.getD (cmNorm xy) 0 + cmWeight xy)

/-- Executable O(|l|) lattice histogram for all indices <= K. -/
def cmHistogramArray (K : ℕ) (l : List (ℤ × ℤ)) : Array ℤ :=
  l.foldl cmHistStep (Array.replicate (K+1) 0)

private theorem cmHistStep_size (A : Array ℤ) (xy : ℤ × ℤ) :
    (cmHistStep A xy).size = A.size := by
  simp [cmHistStep, Array.size_setIfInBounds]

private theorem cmHistStep_index (A : Array ℤ) (xy : ℤ × ℤ)
    (n : ℕ) (hn : n < A.size) :
    (cmHistStep A xy).getD n 0 =
      A.getD n 0 + (if cmNorm xy = n then cmWeight xy else 0) := by
  unfold cmHistStep
  have hGet :
      (A.setIfInBounds (cmNorm xy)
        (A.getD (cmNorm xy) 0 + cmWeight xy)).getD n 0 =
        if cmNorm xy=n then A.getD (cmNorm xy) 0 + cmWeight xy
        else A.getD n 0 := by
    have hh := Array.getElem_setIfInBounds (xs:=A) (i:=cmNorm xy)
      (a:=A.getD (cmNorm xy) 0 + cmWeight xy) (j:=n) hn
    simpa [Array.getD, Array.size_setIfInBounds, hn] using hh
  rw [hGet]
  by_cases he : cmNorm xy=n
  · simp [he]
  · simp [he]

private theorem cmHistFold_size (A : Array ℤ) (l : List (ℤ × ℤ)) :
    (l.foldl cmHistStep A).size = A.size := by
  induction l generalizing A with
  | nil => rfl
  | cons xy l ih =>
    rw [List.foldl_cons, ih, cmHistStep_size]

private theorem cmHistFold_index (A : Array ℤ) (l : List (ℤ × ℤ))
    (n : ℕ) (hn : n < A.size) :
    (l.foldl cmHistStep A).getD n 0 =
      A.getD n 0 + (l.map (fun xy => if cmNorm xy=n then cmWeight xy else 0)).sum := by
  induction l generalizing A with
  | nil => simp
  | cons xy l ih =>
    have hsize : n < (cmHistStep A xy).size := by
      rw [cmHistStep_size]
      exact hn
    rw [List.foldl_cons, ih (cmHistStep A xy) hsize]
    rw [cmHistStep_index A xy n hn]
    simp only [List.map_cons, List.sum_cons]
    ring

private theorem cmHistogramArray_size (K : ℕ) (l : List (ℤ × ℤ)) :
    (cmHistogramArray K l).size = K+1 := by
  simp [cmHistogramArray, cmHistFold_size]

/-- FULL ALGORITHM SOUNDNESS. A trusted Lean equation establishes that
ANY duplicate-free finite enumeration of the shared Gaussian lattice
has a simultaneously computed output vector exactly equal to the true
E13Cert.hcF coefficients for all n <= K. -/
theorem histogram_array_matches_original_hcF
    (K n : ℕ) (hn : n ≤ K) (l : List (ℤ × ℤ))
    (hl : l.Nodup) (hs : l.toFinset = cmBox (Nat.sqrt K)) :
    (cmHistogramArray K l).getD n 0 =
      E13Cert.hcF n (Nat.sqrt K) := by
  have hn' : n < (Array.replicate (K+1) (0:ℤ)).size := by
    simp; omega
  have h := cmHistFold_index (Array.replicate (K+1) (0:ℤ)) l n hn'
  unfold cmHistogramArray at h ⊢
  have hZero : (Array.replicate (K+1) (0:ℤ)).getD n 0 = 0 := by
    simp [Array.getD, hn']
  rw [hZero, zero_add] at h
  have hSum : (l.map (fun xy => if cmNorm xy=n then cmWeight xy else 0)).sum =
      cmLatticeCoeff n (Nat.sqrt K) := by
    unfold cmLatticeCoeff
    rw [← List.sum_toFinset (fun xy => if cmNorm xy=n then cmWeight xy else 0) hl]
    rw [hs]
  rw [hSum] at h
  rw [histogram_spec_matches_hcF] at h
  exact h

#print axioms histogram_array_matches_original_hcF
end GPT6CMHistogram
