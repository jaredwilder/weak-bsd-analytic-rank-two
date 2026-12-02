
/-! ### the peer link: c5 n = E5Q.LFunction n for n ≥ 1 -/

theorem E32_LFunction_eq_hc (n : ℕ) : E32Q.LFunction n = hc n := by
  have hprime : ∀ p, p.Prime → p ≠ 2 → E32Q.LFunction p = hcA6 p := by
    intro p hp hp2
    haveI hF : Fact p.Prime := ⟨hp⟩
    rw [hcA6_odd_prime p hp2]
    have hap := E32_ap_formula p hF.out hp2
    simp only at hap
    rw [hap]
    have hcnt := E32_red_count_odd p hp2
    simp only at hcnt
    rw [hcnt]
    push_cast
    ring
  refine E32_wallA hcA6 hm6 (fun p hp => ?_) (fun p hp k => ?_) n
  · by_cases h2 : p = 2
    · subst h2
      have a := E32_LFunction_ppow_zero 1 le_rfl
      rw [pow_one] at a
      rw [a]; show (0 : ℤ) = hc 2; rw [hc_even (by decide)]
    · exact hprime p hp h2
  · by_cases h2 : p = 2
    · subst h2
      show hc (2 ^ (k + 2)) = hc 2 * hc (2 ^ (k + 1)) - (if (2 : ℕ) = 2 then 0 else 2) * hc (2 ^ k)
      rw [hc_even ⟨2 ^ (k + 1), by ring⟩, hc_even (by decide : Even 2)]
      simp
    · rw [if_neg h2]; exact hrec6 p hp h2 k

theorem chi5_bridge (n : ℕ) : χ5 n = E5L.chi5 n := by
  have h1 : χ5 n = quadraticChar (ZMod 5) ((n % 5 : ℕ) : ZMod 5) := by
    rw [ZMod.natCast_mod]; rfl
  have h2 : E5L.chi5 n = E5L.chi5Z ((n % 5 : ℕ) : ℤ) := by
    unfold E5L.chi5 E5L.chi5Z
    have : ((n % 5 : ℕ) : ℤ) % 5 = (n : ℤ) % 5 := by omega
    rw [this]
  rw [h1, h2]
  have hk : n % 5 < 5 := Nat.mod_lt _ (by norm_num)
  generalize n % 5 = k at hk ⊢
  interval_cases k <;> first | decide | rfl | (simp [E5L.chi5Z]; decide)

theorem c5_eq_E5_LFunction (n : ℕ) (hn : n ≠ 0) : E5L.c5 n = E5Q.LFunction n := by
  rw [E5_coeff_match_final n hn, E32_LFunction_eq_hc, E5L.c5, chi5_bridge]

/-- the q-series with Mathlib's own E5 coefficients. -/
theorem F5_qseries_E5 (t : ℝ) (ht : 0 < t) :
    (∑ i ∈ E5L.S5, (E5L.W5 i.1 i.2 : ℝ) * (evenKernel ((((i.2 : ℝ) / 20 : ℝ)) : UnitAddCircle) (400 * t) *
        oddKernel ((((i.1 : ℝ) / 20 : ℝ)) : UnitAddCircle) (400 * t)))
      = (1 / 20) * ∑' n : ℕ, (E5Q.LFunction n : ℝ) * Real.exp (-(Real.pi * n * t)) := by
  rw [E5L.F5_qseries t ht]
  congr 1
  refine tsum_congr (fun n => ?_)
  rcases Nat.eq_zero_or_pos n with h | h
  · subst h; simp [E5L.c5_zero]
  · rw [c5_eq_E5_LFunction n h.ne']

#print axioms E32_LFunction_eq_hc
#print axioms chi5_bridge
#print axioms c5_eq_E5_LFunction
#print axioms F5_qseries_E5
