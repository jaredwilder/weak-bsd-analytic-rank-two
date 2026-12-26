/-- LC30: THE SCALING LAW IS TRUE FOR EVERY AUTOMORPHISM THAT FIXES THE REALS (the identity and complex
conjugation). If g fixes every real number and g(x) = l·x for one nonzero real x, then l = 1, so g(a) = l·a for
every real a. -/
theorem scale_of_fixes_reals (g : ℂ ≃+* ℂ) (hg : ∀ r : ℝ, g (r : ℂ) = (r : ℂ)) (x : ℝ) (hx : x ≠ 0) (l : ℂ)
    (h : g (x : ℂ) = l * (x : ℂ)) (a : ℝ) : g (a : ℂ) = l * (a : ℂ) := by
  have hxC : (x : ℂ) ≠ 0 := by exact_mod_cast hx
  rw [hg x] at h
  have h2 : l * (x : ℂ) = 1 * (x : ℂ) := by rw [one_mul]; exact h.symm
  have hl : l = 1 := mul_right_cancel₀ hxC h2
  rw [hg a, hl, one_mul]

/-- LC30: INTEGER RELATION. Two nonzero reals with one nontrivial integer linear relation m·x = n·a have a rational
ratio. -/
theorem re_rat_of_int_relation (x a : ℝ) (ha : a ≠ 0) (m n : ℤ) (hmn : m ≠ 0 ∨ n ≠ 0)
    (h : (m : ℝ) * x = (n : ℝ) * a) : ∃ q : ℚ, x = (q : ℝ) * a := by
  have hm : (m : ℝ) ≠ 0 := by
    intro h0
    rw [h0, zero_mul] at h
    have hn0 : (n : ℝ) = 0 := by
      rcases mul_eq_zero.mp h.symm with h1 | h1
      · exact h1
      · exact absurd h1 ha
    have hmZ : m = 0 := by exact_mod_cast h0
    have hnZ : n = 0 := by exact_mod_cast hn0
    rcases hmn with h2 | h2
    · exact h2 hmZ
    · exact h2 hnZ
  have h3 : x = (n : ℝ) / (m : ℝ) * a := by
    rw [div_mul_eq_mul_div, eq_div_iff hm]
    linear_combination h
  exact ⟨(n : ℚ) / (m : ℚ), by push_cast; exact h3⟩

/-- LC30: COMMON MEASURE. Two reals that are integer multiples of one common unit c (the second nonzero) have a
rational ratio. -/
theorem re_rat_of_common_measure (x a : ℝ) (ha : a ≠ 0) (c : ℝ) (m n : ℤ) (hx : x = (m : ℝ) * c)
    (han : a = (n : ℝ) * c) : ∃ q : ℚ, x = (q : ℝ) * a := by
  have hn : (n : ℝ) ≠ 0 := by
    intro h0
    rw [h0, zero_mul] at han
    exact ha han
  have h3 : x = (m : ℝ) / (n : ℝ) * a := by
    rw [div_mul_eq_mul_div, eq_div_iff hn]
    rw [hx, han]
    ring
  exact ⟨(m : ℚ) / (n : ℚ), by push_cast; exact h3⟩

/-- LC30: a positive integer multiple of x that is an integer multiple of a gives a rational ratio. -/
theorem re_rat_of_nat_multiple (x a : ℝ) (n : ℕ) (hn : 0 < n) (k : ℤ) (h : (n : ℝ) * x = (k : ℝ) * a) :
    ∃ q : ℚ, x = (q : ℝ) * a := by
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  have h3 : x = (k : ℝ) / (n : ℝ) * a := by
    rw [div_mul_eq_mul_div, eq_div_iff hn']
    linear_combination h
  exact ⟨(k : ℚ) / (n : ℚ), by push_cast; exact h3⟩
