

/-! GAP A piece 17: the residue formula R read back in the integers m, n (parity split). -/

theorem ζ20_five' : ζ20 ^ 5 = I := by
  rw [ζ20_pow]; push_cast
  rw [show 2 * (Real.pi : ℂ) * I * 5 / 20 = ((Real.pi / 2 : ℝ) : ℂ) * I by push_cast; ring, Complex.exp_mul_I]
  rw [← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_pi_div_two, Real.sin_pi_div_two]
  simp

theorem chi5_half_congr (m n : ℤ) (hp : (m % 2 = n % 2)) :
    chi5i ((((m % 20).toNat ^ 2 + (n % 20).toNat ^ 2) / 2 : ℕ) : ℤ) = chi5i ((m ^ 2 + n ^ 2) / 2) := by
  have ha : 0 ≤ m % 20 := Int.emod_nonneg m (by norm_num)
  have hb : 0 ≤ n % 20 := Int.emod_nonneg n (by norm_num)
  set a := m % 20 with ha'
  set b := n % 20 with hb'
  have hm : m = 20 * (m / 20) + a := by omega
  have hn : n = 20 * (n / 20) + b := by omega
  set q := m / 20
  set q' := n / 20
  have hcast : ((((a.toNat ^ 2 + b.toNat ^ 2) / 2 : ℕ)) : ℤ) = (a ^ 2 + b ^ 2) / 2 := by
    push_cast [Int.toNat_of_nonneg ha, Int.toNat_of_nonneg hb]; rfl
  rw [hcast]
  have hsq : m ^ 2 + n ^ 2 = (a ^ 2 + b ^ 2) + (20 * (q * a + q' * b + 10 * q ^ 2 + 10 * q' ^ 2)) * 2 := by
    rw [hm, hn]; ring
  rw [hsq, Int.add_mul_ediv_right _ _ two_ne_zero]
  unfold chi5i
  have : ((a ^ 2 + b ^ 2) / 2 + 20 * (q * a + q' * b + 10 * q ^ 2 + 10 * q' ^ 2)) % 5 = ((a ^ 2 + b ^ 2) / 2) % 5 := by omega
  rw [this]

theorem R_eq (m n : ℤ) :
    -I * (n : ℂ) * R (m % 20).toNat (n % 20).toNat =
      (if m % 2 = 1 ∧ n % 2 = 1 then ((-10 * n * chi4i n * chi5i ((m ^ 2 + n ^ 2) / 2) : ℤ) : ℂ) else 0) +
      (if m % 2 = 0 ∧ n % 2 = 0 then ((10 * n * chi5i ((m ^ 2 + n ^ 2) / 2) * (-1) ^ ((n % 20).toNat / 2) : ℤ) : ℂ) * I else 0) := by
  have ha : 0 ≤ m % 20 := Int.emod_nonneg m (by norm_num)
  have hb : 0 ≤ n % 20 := Int.emod_nonneg n (by norm_num)
  have p1 : ((m % 20).toNat % 2 = 1 ↔ m % 2 = 1) := by omega
  have p2 : ((n % 20).toNat % 2 = 1 ↔ n % 2 = 1) := by omega
  have p3 : ((m % 20).toNat % 2 = 0 ↔ m % 2 = 0) := by omega
  have p4 : ((n % 20).toNat % 2 = 0 ↔ n % 2 = 0) := by omega
  have c4 : chi4i (((n % 20).toNat : ℕ) : ℤ) = chi4i n := by
    unfold chi4i; rw [Int.toNat_of_nonneg hb]
    have : n % 20 % 4 = n % 4 := by omega
    rw [this]
  unfold R
  by_cases ho : m % 2 = 1 ∧ n % 2 = 1
  · rw [if_pos (by rw [p1, p2]; exact ho), if_pos ho, if_neg (by omega), c4,
      chi5_half_congr m n (by omega), ζ20_five']
    push_cast; ring_nf; rw [Complex.I_sq]; ring
  · rw [if_neg (by rw [p1, p2]; exact ho), if_neg ho]
    by_cases he : m % 2 = 0 ∧ n % 2 = 0
    · rw [if_pos (by rw [p3, p4]; exact he), if_pos he, chi5_half_congr m n (by omega)]
      push_cast; ring
    · rw [if_neg (by rw [p3, p4]; exact he), if_neg he]; ring

#print axioms R_eq
