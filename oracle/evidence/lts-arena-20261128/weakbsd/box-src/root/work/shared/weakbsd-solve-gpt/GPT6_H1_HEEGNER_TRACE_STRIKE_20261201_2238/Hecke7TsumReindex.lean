import Hecke7RootOrthogonality
import Mathlib
/-!
PRODUCTION kernel summation reindexing lemma for exact p-Hecke trace:
zero away from pℕ, sum all natural numbers equals the sum over p*k.
This is the actual infinite, nontruncated summation bijection; no
summation/integral interchange hidden in a primitive symmetry argument.
-/
namespace GPT6HardTrace
set_option maxHeartbeats 100000000
set_option maxRecDepth 20000

/-- Infinite-sum divisor selector is reindexed exactly; the map
k↦d*k is injective for d>0, and every nonzero summand is in its image.
No external numerical approximation. -/
theorem tsum_divisor_filter_reindex (d:ℕ) (hd:0<d) (f:ℕ→ℂ) :
  (∑' n:ℕ, if d∣n then f n else 0) = ∑' k:ℕ, f (d*k) := by
  let g:ℕ→ℂ := fun n => if d∣n then f n else 0
  have hinj : Function.Injective (fun k:ℕ => d*k) := by
    intro j k h
    exact Nat.eq_of_mul_eq_mul_left hd h
  have hsup : Function.support g ⊆ Set.range (fun k:ℕ => d*k) := by
    intro n hn
    have hdn: d∣n := by
      by_contra h
      simp only [g,Function.mem_support,if_neg h] at hn
      exact hn rfl
    obtain ⟨k,hk⟩:=hdn
    exact ⟨k,hk.symm⟩
  have heq := (Function.Injective.tsum_eq hinj hsup).symm
  simpa only [g, dvd_mul_right, if_pos (dvd_mul_right d _)] using heq

#print axioms tsum_divisor_filter_reindex
end GPT6HardTrace
