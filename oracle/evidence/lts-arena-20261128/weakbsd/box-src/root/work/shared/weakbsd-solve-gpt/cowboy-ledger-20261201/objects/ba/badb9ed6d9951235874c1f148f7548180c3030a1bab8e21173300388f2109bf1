import Mathlib
/-! COWBOY R4 (GAP B2.3, the cut that makes |image| ≤ 15): the conic u² − 2v² = 5 has NO rational
point (5-adic descent: 2 is not a square mod 5). Kills the class (1, 2) of the 2-descent of E5. -/

theorem mod5_key : ∀ a b : ZMod 5, a ^ 2 = 2 * b ^ 2 → a = 0 ∧ b = 0 := by decide

theorem no_int_sol : ∀ (k : ℕ) (U V W : ℤ), W.natAbs = k → U ^ 2 - 2 * V ^ 2 = 5 * W ^ 2 → W = 0 := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro U V W hk h
    by_contra hW
    have hz : ((U : ZMod 5)) ^ 2 = 2 * ((V : ZMod 5)) ^ 2 := by
      have := congrArg (fun z : ℤ => (z : ZMod 5)) h
      push_cast at this
      have h5 : ((5 : ℤ) : ZMod 5) = 0 := by decide
      simp only [Int.cast_ofNat] at h5
      rw [show ((5 : ZMod 5)) = 0 from rfl, zero_mul, sub_eq_zero] at this
      exact this
    obtain ⟨hU, hV⟩ := mod5_key _ _ hz
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at hU hV
    obtain ⟨U1, rfl⟩ := hU
    obtain ⟨V1, rfl⟩ := hV
    have h2 : W ^ 2 = 5 * (U1 ^ 2 - 2 * V1 ^ 2) := by
      have h' : (5 : ℤ) * W ^ 2 = 5 * (5 * (U1 ^ 2 - 2 * V1 ^ 2)) := by
        push_cast at h; linear_combination -h
      exact mul_left_cancel₀ (by norm_num) h'
    have h5W : (5 : ℤ) ∣ W := by
      have : (5 : ℤ) ∣ W ^ 2 := ⟨_, h2⟩
      exact Int.Prime.dvd_pow' (by norm_num) this
    obtain ⟨W1, rfl⟩ := h5W
    have h3 : U1 ^ 2 - 2 * V1 ^ 2 = 5 * W1 ^ 2 := by
      have h' : (5 : ℤ) * (U1 ^ 2 - 2 * V1 ^ 2) = 5 * (5 * W1 ^ 2) := by linear_combination -h2
      exact mul_left_cancel₀ (by norm_num) h'
    have hlt : W1.natAbs < k := by
      rw [← hk, Int.natAbs_mul]
      have : W1.natAbs ≠ 0 := by
        intro h0; apply hW; rw [Int.natAbs_eq_zero.1 h0]; ring
      simp; omega
    have := ih _ hlt U1 V1 W1 rfl h3
    apply hW; rw [this]; ring

theorem no_rat_conic (u v : ℚ) : u ^ 2 - 2 * v ^ 2 ≠ 5 := by
  intro h
  set d : ℤ := (u.den : ℤ) * v.den with hd
  have hd0 : (d : ℚ) ≠ 0 := by rw [hd]; push_cast; exact mul_ne_zero (by exact_mod_cast u.den_nz) (by exact_mod_cast v.den_nz)
  have hu : u * d = (u.num * v.den : ℤ) := by
    rw [hd]; push_cast; rw [← mul_assoc, Rat.mul_den_eq_num]
  have hv : v * d = (v.num * u.den : ℤ) := by
    rw [hd]; push_cast; rw [mul_comm (u.den : ℚ), ← mul_assoc, Rat.mul_den_eq_num]
  have key : ((u.num * v.den : ℤ) : ℚ) ^ 2 - 2 * ((v.num * u.den : ℤ) : ℚ) ^ 2 = 5 * (d : ℚ) ^ 2 := by
    rw [← hu, ← hv]; linear_combination (d : ℚ) ^ 2 * h
  have keyZ : (u.num * v.den) ^ 2 - 2 * (v.num * u.den) ^ 2 = 5 * d ^ 2 := by exact_mod_cast key
  have := no_int_sol _ _ _ d rfl keyZ
  exact hd0 (by rw [this]; simp)

#print axioms no_rat_conic
