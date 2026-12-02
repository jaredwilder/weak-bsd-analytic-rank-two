
/- /solve#4 step 3 (/jspace): SPLIT-PRIME VALUE FROM JACOBSTHAL - for p prime, any integers S1, Sr with
   S1² + Sr² = 4p, S1 even and 8 ∣ p + 1 + S1 force hc p = -S1. (Instantiated by s28 / s22 / t6+join5 / s20.) -/
lemma mod8_key : ∀ x y : ZMod 8, x ^ 2 + y ^ 2 + 1 + 2 * x = 0 →
    (x = 1 ∨ x = 3 ∨ x = 5 ∨ x = 7) ∧ (y = 0 ∨ y = 2 ∨ y = 4 ∨ y = 6) := by decide

theorem hc_split_from_jacobsthal {p : ℕ} (hp : p.Prime) {S1 Sr : ℤ}
    (h4 : S1 ^ 2 + Sr ^ 2 = 4 * p) (he : Even S1) (h8 : (8 : ℤ) ∣ (p : ℤ) + 1 + S1) :
    hc p = -S1 := by
  obtain ⟨x, hx⟩ := he
  have hS1 : S1 = 2 * x := by rw [hx]; ring
  have hSr : Even Sr := by
    have : Even (Sr ^ 2) := ⟨2 * p - 2 * x ^ 2, by rw [hS1] at h4; linarith⟩
    exact (Int.even_pow.mp this).1
  obtain ⟨y', hy'⟩ := hSr
  have hxy : x ^ 2 + y' ^ 2 = (p : ℤ) := by rw [hS1, hy'] at h4; nlinarith
  -- parities mod 8
  have h8' : ((x ^ 2 + y' ^ 2 + 1 + 2 * x : ℤ) : ZMod 8) = 0 := by
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ 8).mpr
    rw [hxy, ← hS1]; exact h8
  push_cast at h8'
  obtain ⟨hxo, hye⟩ := mod8_key _ _ h8'
  have hxodd : x % 2 = 1 := by
    rw [zmod8_cases x] at hxo
    have : x % 8 = 1 ∨ x % 8 = 3 ∨ x % 8 = 5 ∨ x % 8 = 7 := by
      have h := Int.emod_nonneg x (by norm_num : (8:ℤ) ≠ 0)
      have h' := Int.emod_lt_of_pos x (by norm_num : (0:ℤ) < 8)
      interval_cases hm : x % 8 <;> simp_all <;> revert hxo <;> decide
    omega
  have hyeven : y' % 2 = 0 := by
    rw [zmod8_cases y'] at hye
    have : y' % 8 = 0 ∨ y' % 8 = 2 ∨ y' % 8 = 4 ∨ y' % 8 = 6 := by
      have h := Int.emod_nonneg y' (by norm_num : (8:ℤ) ≠ 0)
      have h' := Int.emod_lt_of_pos y' (by norm_num : (0:ℤ) < 8)
      interval_cases hm : y' % 8 <;> simp_all <;> revert hye <;> decide
    omega
  -- a normalized z of norm p
  obtain ⟨z, hz⟩ : ∃ z, z ∈ gaussS p := by
    rcases exists_normalized_rotation x y' (by omega) with hN | hN | hN | hN
    · exact ⟨_, toG_mem_gaussS hxy hN⟩
    · exfalso; unfold Normd at hN; omega
    · exact ⟨_, toG_mem_gaussS (by linarith [hxy] : (-x) ^ 2 + (-y') ^ 2 = (p : ℤ)) hN⟩
    · exfalso; unfold Normd at hN; omega
  obtain ⟨Nz, Dz⟩ := gaussS_spec hz
  have hpm := two_sq_odd_eq hp hz hxy hxodd hyeven
  have hre : z.re * z.re + z.im * z.im = (p : ℤ) := by
    have := Nz; rw [Zsqrtd.norm_def] at this; linarith
  unfold NormdG Normd at Dz
  have hsign := sign_from_mod8 z.re z.im (-S1) Dz.1 Dz.2.1 Dz.2.2
    (by rcases hpm with h | h <;> [right; left] <;> rw [hS1, h] <;> ring)
    (by
      have : -S1 - (z.re ^ 2 + z.im ^ 2 + 1) = -((p : ℤ) + 1 + S1) := by nlinarith [hre]
      rw [this]; exact (Int.dvd_neg).mpr h8)
  rw [hc_prime_eq_two_re hp hz, ← hsign]

#print axioms hc_split_from_jacobsthal
