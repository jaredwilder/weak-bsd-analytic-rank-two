import Mathlib

/-- race ga7 definition, verbatim -/
noncomputable def χ5c (n : ℤ) : ℂ :=
  if n % 5 = 0 then 0 else if n % 5 = 1 ∨ n % 5 = 4 then 1 else -1

/-- worker E5L definition, verbatim -/
def chi5Z (n : ℤ) : ℤ :=
  if n % 5 = 1 ∨ n % 5 = 4 then 1 else if n % 5 = 2 ∨ n % 5 = 3 then -1 else 0

/-- THE χ5 SEAM between the race G side and the worker F side: the two definitions agree on every integer. -/
theorem chi5_seam (n : ℤ) : ((chi5Z n : ℤ) : ℂ) = χ5c n := by
  have h : n % 5 = 0 ∨ n % 5 = 1 ∨ n % 5 = 2 ∨ n % 5 = 3 ∨ n % 5 = 4 := by omega
  unfold chi5Z χ5c
  rcases h with h | h | h | h | h <;> simp [h]

#print axioms chi5_seam
