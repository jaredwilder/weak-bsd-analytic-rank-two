import Mathlib
example (A : Array ℤ) (n : ℕ) (hn : n < A.size) :
  A.getD n 0 = A[n] := by simp [Array.getD, hn]
example (A : Array ℤ) (n : ℕ) (hn : n < A.size) :
  A.getD n 0 = A[n] := by
  unfold Array.getD
  simp [hn]
