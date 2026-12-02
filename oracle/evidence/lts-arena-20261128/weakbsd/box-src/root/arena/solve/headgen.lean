import Mathlib

/-! The head half of the certificate as a general lemma (E5 did it inline at K = 30): with nonnegative weights,
    the head sum is at least the sum over any finite set S of indices that contains every negative coefficient. -/

theorem head_ge_of_signs (a w : ℕ → ℝ) (hw : ∀ k, 0 ≤ w k) (K : ℕ) (S : Finset ℕ) (hS : S ⊆ Finset.range K)
    (hsign : ∀ k ∈ Finset.range K, k ∉ S → 0 ≤ a k) :
    ∑ k ∈ S, a k * w k ≤ ∑ k ∈ Finset.range K, a k * w k := by
  classical
  rw [← Finset.sum_sdiff hS]
  have h0 : 0 ≤ ∑ k ∈ Finset.range K \ S, a k * w k := by
    refine Finset.sum_nonneg fun k hk => ?_
    rw [Finset.mem_sdiff] at hk
    exact mul_nonneg (hsign k hk.1 hk.2) (hw k)
  linarith

/-- the certificate's head inequality from finitely many numeric facts: a lower bound on the S-terms
    (one weight from below, the negative-coefficient weights from above) gives lo ≤ head. -/
theorem head_cert (a w : ℕ → ℝ) (hw : ∀ k, 0 ≤ w k) (K : ℕ) (S : Finset ℕ) (hS : S ⊆ Finset.range K)
    (hsign : ∀ k ∈ Finset.range K, k ∉ S → 0 ≤ a k) (lo : ℝ) (hlo : lo ≤ ∑ k ∈ S, a k * w k) :
    lo ≤ ∑ k ∈ Finset.range K, a k * w k :=
  le_trans hlo (head_ge_of_signs a w hw K S hS hsign)

#print axioms head_cert
