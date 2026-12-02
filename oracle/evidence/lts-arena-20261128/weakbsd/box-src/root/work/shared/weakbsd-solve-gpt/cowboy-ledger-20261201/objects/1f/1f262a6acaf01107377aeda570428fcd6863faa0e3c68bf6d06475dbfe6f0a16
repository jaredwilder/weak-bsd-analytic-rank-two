import FormalConjectures.WeakBSDPriv.E32Close

lemma qc3_11 : quadraticChar (ZMod 3) (((1 : ℤ) : ZMod 3) * ((1 : ℕ) : ZMod 3)) = 1 := by decide
lemma qc3_12 : quadraticChar (ZMod 3) (((1 : ℤ) : ZMod 3) * ((2 : ℕ) : ZMod 3)) = -1 := by decide
lemma qc3_m1 : quadraticChar (ZMod 3) (((-1 : ℤ) : ZMod 3) * ((1 : ℕ) : ZMod 3)) = -1 := by decide
lemma qc3_m2 : quadraticChar (ZMod 3) (((-1 : ℤ) : ZMod 3) * ((2 : ℕ) : ZMod 3)) = 1 := by decide

theorem q3 (p : ℕ) [Fact p.Prime] (h5 : 5 ≤ p) :
    quadraticChar (ZMod p) 3 = if p % 12 = 1 ∨ p % 12 = 11 then 1 else -1 := by
  have hch : ringChar (ZMod p) ≠ 2 := by rw [ZMod.ringChar_zmod_n]; omega
  have h := quadraticChar_odd_prime hch (p := 3) (by norm_num) (by rw [ZMod.ringChar_zmod_n]; omega)
  rw [ZMod.card] at h
  have h3c : ((3 : ℕ) : ZMod p) = 3 := by norm_num
  rw [h3c] at h
  rw [h]
  have h4 : p % 4 = 1 ∨ p % 4 = 3 := by
    rcases (Fact.out : p.Prime).eq_two_or_odd with h | h <;> omega
  have h3 : p % 3 = 1 ∨ p % 3 = 2 := by
    have : ¬ 3 ∣ p := fun hd => by
      have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three (Fact.out : p.Prime)).1 hd; omega
    omega
  have hp3 : ((p : ℕ) : ZMod 3) = ((p % 3 : ℕ) : ZMod 3) := (ZMod.natCast_mod p 3).symm
  rw [hp3]
  rcases h4 with h4 | h4
  · rw [ZMod.χ₄_nat_one_mod_four h4]
    rcases h3 with h3 | h3 <;> rw [h3]
    · rw [if_pos (by omega)]; exact qc3_11
    · rw [if_neg (by omega)]; exact qc3_12
  · rw [ZMod.χ₄_nat_three_mod_four h4]
    rcases h3 with h3 | h3 <;> rw [h3]
    · rw [if_neg (by omega)]; exact qc3_m1
    · rw [if_pos (by omega)]; exact qc3_m2
