
/- /solve#3 step 3 (/jspace): the UNIFORM-in-n descent pieces for rank_n (the rank half of En_input_exists).
2-torsion of E_n is exactly {O, (0,0), (n,0), (-n,0)}: the x-coordinates with y = 0 are 0, ±n. -/
theorem En_two_torsion_x (n : ℤ) (hn : n ≠ 0) (x : ℚ) :
    x ^ 3 + ((-(n ^ 2) : ℤ) : ℚ) * x = 0 ↔ x = 0 ∨ x = n ∨ x = -n := by
  have hfac : x ^ 3 + ((-(n ^ 2) : ℤ) : ℚ) * x = x * (x - n) * (x + n) := by push_cast; ring
  rw [hfac]
  constructor
  · intro h
    rcases mul_eq_zero.mp h with h1 | h1
    · rcases mul_eq_zero.mp h1 with h2 | h2
      · exact Or.inl h2
      · exact Or.inr (Or.inl (by linarith))
    · exact Or.inr (Or.inr (by linarith))
  · rintro (h | h | h) <;> rw [h] <;> ring

/-- Descent map on E_n: x ↦ x mod squares is multiplicative on chords through the origin's 2-torsion,
uniformly in n: for points P, Q, R on a line, x(P)x(Q)x(R) is a square (Vieta with y-line). -/
theorem En_vieta_square (n : ℤ) (m b x1 x2 x3 : ℚ)
    (hroots : ∀ x : ℚ, x ^ 3 + ((-(n ^ 2) : ℤ) : ℚ) * x - (m * x + b) ^ 2 =
      (x - x1) * (x - x2) * (x - x3)) :
    x1 * x2 * x3 = b ^ 2 := by
  have h0 := hroots 0
  simp at h0
  nlinarith [h0]

#print axioms En_two_torsion_x
#print axioms En_vieta_square
