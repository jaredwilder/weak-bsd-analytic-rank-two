import Mathlib
/-!
PRODUCTION exact and untruncated parity reindexing lemma for ANY
summable real-valued Fourier series supported on even indices.
Correctly uses the shifted series g(j)=f(j+K) as the sum argument,
fixing a previous false-definitional-indexing proof attempt.
-/
namespace BSDKernelFixedPoint
set_option maxHeartbeats 10000000

/-- For even K, if all odd coefficients vanish, no odd term survives
the shift, and the full tail is EXACTLY the sum over even offsets. -/
theorem exact_odd_support_tsum_reindex (f:ℕ→ℝ)
    (hf:Summable f) (hOddZero:∀k, Odd k→f k=0)
    (K:ℕ) (hK:Even K) :
  (∑'j:ℕ,f (j+K)) = (∑'j:ℕ,f (2*j+K)) := by
  let g:ℕ→ℝ := fun k => f (k+K)
  have hsShift : Summable g := (summable_nat_add_iff K).mpr hf
  have hinj : Function.Injective (fun j:ℕ=>2*j) := by
    intro i j h
    exact Nat.eq_of_mul_eq_mul_left (by norm_num) h
  have hsEven : Summable (fun j:ℕ=>g (2*j)) := by
    change Summable (g ∘ (fun j:ℕ => 2*j))
    exact hsShift.comp_injective hinj
  have hOdd (j:ℕ) : g (2*j+1)=0 := by
    have hs : Odd (2*j+1) := ⟨j,by omega⟩
    have hp : Odd (2*j+1+K) := hs.add_even hK
    exact hOddZero _ hp
  have hsOdd : Summable (fun j:ℕ=>g (2*j+1)) := by
    simp only [hOdd]
    exact summable_zero
  have hsplit := tsum_even_add_odd hsEven hsOdd
  have hz : (∑'j:ℕ,g (2*j+1))=0 := by
    simp only [hOdd,tsum_zero]
  rw [hz,add_zero] at hsplit
  exact hsplit.symm

#print axioms exact_odd_support_tsum_reindex
end BSDKernelFixedPoint
