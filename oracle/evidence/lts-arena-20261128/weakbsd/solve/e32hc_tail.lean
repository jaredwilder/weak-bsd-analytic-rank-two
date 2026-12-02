

/-- THE HECKE = MATHLIB COEFFICIENT MATCH for 32a, unconditional: E32Q.LFunction n = hc n for every n. Feeds
    LSeries(χ5·hc) = L(E5) through E5_coeff_match_final. -/
theorem E32_LFunction_eq_hc (n : ℕ) : E32Q.LFunction n = hc n := by
  refine E32_wallA hcA6 hm6 (fun p hp => ?_) (fun p hp k => ?_) n
  · by_cases h2 : p = 2
    · subst h2
      have h0 := E32_LFunction_ppow_zero 1 le_rfl
      rw [pow_one] at h0
      rw [h0]
      show (0 : ℤ) = hc 2
      rw [hc_even (by decide)]
    · haveI : Fact p.Prime := ⟨hp⟩
      have hap := E32_ap_formula p hp h2
      have hcnt := E32_red_count_odd p h2
      simp only at hap hcnt
      rw [hap, hcnt, hcA6_odd_prime p h2]
      push_cast; ring
  · by_cases h2 : p = 2
    · subst h2
      rw [if_pos rfl, zero_mul, sub_zero]
      show hc (2 ^ (k + 2)) = hc 2 * hc (2 ^ (k + 1))
      rw [hc_even (by decide : Even 2), zero_mul]
      exact hc_even ((Nat.even_pow' (by omega)).2 (by decide))
    · rw [if_neg h2]
      show hc (p ^ (k + 2)) = hc p * hc (p ^ (k + 1)) - p * hc (p ^ k)
      exact hc_rec_odd p hp h2 k

#print axioms E32_LFunction_eq_hc
