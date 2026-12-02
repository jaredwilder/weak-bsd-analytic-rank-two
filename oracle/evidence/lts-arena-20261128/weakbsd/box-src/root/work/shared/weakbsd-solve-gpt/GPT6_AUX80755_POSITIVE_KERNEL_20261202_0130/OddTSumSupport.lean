import Mathlib
/-!
Isolate a generic exact summable parity projector:
if all odd-index terms vanish, the infinite series from an even K
reduces to every other term. No analytic or elliptic assumption.
-/
namespace GPT6Aux80755Pos
set_option maxHeartbeats 3000000

/-- Exact, untruncated parity reindexing lemma for ANY summable real
series whose terms at odd natural indices vanish. -/
theorem exact_odd_support_tsum_reindex (f:ℕ→ℝ)
    (hf:Summable f) (hOddZero:∀ k, Odd k→f k=0)
    (K:ℕ) (hK:Even K) :
  (∑'j:ℕ,f (j+K)) = (∑'j:ℕ,f (2*j+K)) := by
  have hsumShift : Summable (fun j:ℕ => f (j+K)) :=
    (summable_nat_add_iff K).mpr hf
  have hsEven : Summable (fun j:ℕ => f (2*j+K)) := by
    have hinj : Function.Injective (fun j:ℕ=>2*j) := by
      intro i j h
      omega
    simpa only [Function.comp_apply] using hsumShift.comp_injective hinj
  have hodd (j:ℕ) : f (2*j+1+K)=0 := by
    have hpar : Odd (2*j+1+K) :=
      (show Odd (2*j+1) by omega).add_even hK
    exact hOddZero _ hpar
  have hsOdd : Summable (fun j:ℕ => f (2*j+1+K)) := by
    simp only [hodd]
    exact summable_zero
  have hsplit := tsum_even_add_odd hsEven hsOdd
  have hz : (∑'j:ℕ,f (2*j+1+K))=0 := by
    simp only [hodd,tsum_zero]
  rw [hz,add_zero] at hsplit
  exact hsplit.symm

#print axioms exact_odd_support_tsum_reindex
end GPT6Aux80755Pos
