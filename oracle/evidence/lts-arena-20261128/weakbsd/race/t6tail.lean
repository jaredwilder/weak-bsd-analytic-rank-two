
/-! /solve#2 step 6 (/thinkbigger): 8 ∣ #E32(F_p) for EVERY prime p ≡ 1 mod 4, on Mathlib's point type over ZMod p. -/
#check @ZMod.exists_sq_eq_neg_one_iff

theorem eight_dvd_card_points_zmod (p : ℕ) [Fact p.Prime] (hp : p % 4 = 1) :
    8 ∣ Nat.card (E32 (ZMod p)).Point := by
  have hp2 : p ≠ 2 := by omega
  have h2 : (2 : ZMod p) ≠ 0 := Ring.two_ne_zero (by rw [ZMod.ringChar_zmod_n]; exact hp2)
  have hsq : IsSquare (-1 : ZMod p) := ZMod.exists_sq_eq_neg_one_iff.mpr (by omega)
  obtain ⟨i, hi⟩ := hsq
  exact eight_dvd_card_points h2 (i := i) (by rw [hi]; ring)
