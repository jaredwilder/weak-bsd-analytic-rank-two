namespace FullBSDQ.LC

/-- LC18: a lattice that equals its own conjugate contains a nonzero REAL period. -/
theorem real_period_exists (L : PeriodPair)
    (hL : ∀ z : ℂ, (starRingEnd ℂ) z ∈ L.lattice ↔ z ∈ L.lattice) :
    ∃ x : ℝ, x ≠ 0 ∧ (x : ℂ) ∈ L.lattice := by
  by_cases h1 : L.ω₁.re = 0
  · by_cases h2 : L.ω₂.re = 0
    · exfalso
      have hind := LinearIndependent.pair_iff.mp L.indep (L.ω₂.im) (-L.ω₁.im) (by
        apply Complex.ext <;> simp [h1, h2] <;> ring)
      have hω2 : L.ω₂ = 0 := Complex.ext h2 (by simpa using hind.1)
      have h01 := LinearIndependent.pair_iff.mp L.indep 0 1 (by simp [hω2])
      exact one_ne_zero h01.2
    · refine ⟨2 * L.ω₂.re, mul_ne_zero two_ne_zero h2, ?_⟩
      have e : ((2 * L.ω₂.re : ℝ) : ℂ) = L.ω₂ + (starRingEnd ℂ) L.ω₂ := (Complex.add_conj L.ω₂).symm
      rw [e]
      exact L.lattice.add_mem L.ω₂_mem_lattice ((hL _).mpr L.ω₂_mem_lattice)
  · refine ⟨2 * L.ω₁.re, mul_ne_zero two_ne_zero h1, ?_⟩
    have e : ((2 * L.ω₁.re : ℝ) : ℂ) = L.ω₁ + (starRingEnd ℂ) L.ω₁ := (Complex.add_conj L.ω₁).symm
    rw [e]
    exact L.lattice.add_mem L.ω₁_mem_lattice ((hL _).mpr L.ω₁_mem_lattice)

end FullBSDQ.LC

#print axioms FullBSDQ.LC.real_period_exists
