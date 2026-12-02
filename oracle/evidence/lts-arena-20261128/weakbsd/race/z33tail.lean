
/- /solve#4 kbk r1: hrec at EVERY ODD PRIME + hm, in the form the peer's E32_weakBSD_close4 takes. -/
theorem hc_rec_odd (p : ℕ) (hp : p.Prime) (hp2 : p ≠ 2) (k : ℕ) :
    hc (p ^ (k + 2)) = hc p * hc (p ^ (k + 1)) - (p : ℤ) * hc (p ^ k) := by
  have h13 : p % 4 = 1 ∨ p % 4 = 3 := by
    rcases hp.eq_two_or_odd with h | h
    · exact absurd h hp2
    · omega
  rcases h13 with h1 | h3
  · obtain ⟨z, hz⟩ := exists_gaussS_split hp h1
    exact hc_split_rec hp hz k
  · haveI := Fact.mk hp
    rw [hc_inert_step h3, hc_inert_prime h3]
    ring

theorem hc_multiplicative_full : hcM.IsMultiplicative := hcM_isMultiplicative

#print axioms hc_rec_odd
#print axioms hc_multiplicative_full
#print axioms E32_hB
