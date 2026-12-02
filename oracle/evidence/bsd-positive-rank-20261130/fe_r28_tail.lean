
/- /solve#3 step 14: famG_odd re-aimed - it is POINTWISE: at every lattice point with j²+k² odd, gTerm = 0
(the (2n,2n) residue shift fixes the weights and flips the phase by e^{πi(j+k)} = -1). Numerically 480/480 at
n = 5, 13 (godd_check.py). Real proof: pointwise vanishing ⇒ cGof(odd m) = 0. -/
theorem cGof_zero_of_pointwise (S : Finset (ℤ × ℤ)) (w : ℤ × ℤ → ℤ) (N : ℕ) (m : ℕ)
    (h : ∀ jk : ℤ × ℤ, qNorm jk = m → gTerm S w N jk = 0) : cGof S w N m = 0 := by
  unfold cGof
  have : ∀ p : qNorm ⁻¹' {m}, gTerm S w N p = 0 := fun p => h p.1 p.2
  simp_rw [this, tsum_zero]

/-- GAP (finite, symmetry): gTerm vanishes at odd-norm lattice points for the χ_n kernel. -/
theorem gTerm_odd_zero (n : ℕ) (hn : n.Prime ∧ n % 8 = 5) (jk : ℤ × ℤ) (hodd : (jk.1 + jk.2) % 2 = 1) :
    gTerm (famS n) (famW n) (4 * n) jk = 0 := by
  sorry

theorem famG_odd' (n : ℕ) (hn : n.Prime ∧ n % 8 = 5) (m : ℕ) (hm : m % 2 = 1) :
    cGof (famS n) (famW n) (4 * n) m = 0 := by
  refine cGof_zero_of_pointwise _ _ _ m (fun jk hq => gTerm_odd_zero n hn jk ?_)
  have h0 : (0 : ℤ) ≤ jk.1 ^ 2 + jk.2 ^ 2 := by positivity
  have hq' : jk.1 ^ 2 + jk.2 ^ 2 = (m : ℤ) := by
    have := congrArg (fun t : ℕ => (t : ℤ)) hq
    simp only [qNorm] at this
    rw [Int.toNat_of_nonneg h0] at this; exact this
  have : (jk.1 ^ 2 + jk.2 ^ 2) % 2 = 1 := by rw [hq']; omega
  have e : (jk.1 + jk.2) % 2 = (jk.1 ^ 2 + jk.2 ^ 2) % 2 := by
    rw [Int.add_emod, Int.add_emod (jk.1 ^ 2), pow_two, pow_two, Int.mul_emod jk.1, Int.mul_emod jk.2]
    rcases Int.emod_two_eq_zero_or_one jk.1 with h1 | h1 <;> rcases Int.emod_two_eq_zero_or_one jk.2 with h2 | h2 <;>
      simp [h1, h2]
  rw [e]; exact this

#print axioms cGof_zero_of_pointwise
#print axioms famG_odd'
