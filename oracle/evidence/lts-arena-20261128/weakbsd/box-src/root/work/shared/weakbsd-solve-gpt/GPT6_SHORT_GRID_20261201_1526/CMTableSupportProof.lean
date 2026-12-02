import CoefficientTableSound
/-!
Both full 4,539-positive / 4,494-negative generated exponent-gap lists
are proven to respect the TRUE E2605 signed support n≡1 (mod4),
5∤n, 521∤n, with 1<=n<=100000. This is a finite integer kernel
certificate, separate from the still-outstanding MAGNITUDE equality
with genuine CM lattice coefficients.
-/
namespace GPT6ShortGrid
open GPT6FixedPoint GPT6CM GPT6CloseActualEuler Finset
set_option maxHeartbeats 1000000000
set_option maxRecDepth 100000

private theorem positive_exponent_checks :
    ∀ p ∈ decodeGaps 1 posHornerWeights,
      1 ≤ p.1 ∧ p.1 ≤ 100000 ∧
        p.1 % 4 = 1 ∧ ¬(5∣p.1) ∧ ¬(521∣p.1) := by decide

private theorem negative_exponent_checks :
    ∀ p ∈ decodeGaps 9 negHornerWeights,
      1 ≤ p.1 ∧ p.1 ≤ 100000 ∧
        p.1 % 4 = 1 ∧ ¬(5∣p.1) ∧ ¬(521∣p.1) := by decide

theorem positive_sparse_support_actual :
    ∀ p ∈ decodeGaps 1 posHornerWeights, p.1 ∈ eligible 100000 := by
  intro p hp
  rcases positive_exponent_checks p hp with ⟨hl,hu,h4,h5,h521⟩
  unfold eligible
  apply Finset.mem_filter.mpr
  constructor
  · simp only [selected, Finset.mem_image]
    refine ⟨p.1-1, ?_, ?_⟩
    · simp [Finset.mem_range]
      omega
    · omega
  · exact ⟨h4,h5,h521⟩

theorem negative_sparse_support_actual :
    ∀ p ∈ decodeGaps 9 negHornerWeights, p.1 ∈ eligible 100000 := by
  intro p hp
  rcases negative_exponent_checks p hp with ⟨hl,hu,h4,h5,h521⟩
  unfold eligible
  apply Finset.mem_filter.mpr
  constructor
  · simp only [selected, Finset.mem_image]
    refine ⟨p.1-1, ?_, ?_⟩
    · simp [Finset.mem_range]
      omega
    · omega
  · exact ⟨h4,h5,h521⟩

#print axioms positive_sparse_support_actual
#print axioms negative_sparse_support_actual
end GPT6ShortGrid
