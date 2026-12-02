

/- /solve#6 step 13 kbk r1: GAP B2.1a attacked - square-class arithmetic of δ (generic case). -/
namespace E5D

theorem sq_mul (a b : ℚ) (ha : a ≠ 0) (hb : b ≠ 0) : sq (a * b) = sq a + sq b := by
  unfold sq
  rw [dif_neg (mul_ne_zero ha hb), dif_neg ha, dif_neg hb, ← ofMul_mul, ← QuotientGroup.mk_mul]
  congr 2
  ext; simp

theorem sq_pow_two (s : ℚ) (hs : s ≠ 0) : sq (s ^ 2) = 0 := by
  unfold sq
  rw [dif_neg (pow_ne_zero 2 hs)]
  show Additive.ofMul _ = Additive.ofMul 1
  congr 1
  rw [QuotientGroup.eq_one_iff]
  exact ⟨Units.mk0 s hs, by ext; simp⟩

theorem sq_self_add (a : ℚ) (ha : a ≠ 0) : sq a + sq a = 0 := by
  rw [← sq_mul a a ha ha, ← pow_two]; exact sq_pow_two a ha

/-- the generic chord step of δ in one coordinate: abc = s² ⇒ [c] = [a] + [b]. -/
theorem sq_chord (a b c s : ℚ) (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) (h : a * b * c = s ^ 2) :
    sq c = sq a + sq b := by
  have hs : s ≠ 0 := by
    intro h0; rw [h0] at h; simp at h
    rcases h with (h | h) | h <;> contradiction
  have h0 : sq a + sq b + sq c = 0 := by
    rw [← sq_mul a b ha hb, ← sq_mul (a * b) c (mul_ne_zero ha hb) hc, h]
    exact sq_pow_two s hs
  have hab := sq_self_add a ha
  have hbb := sq_self_add b hb
  have hsum : sq a + sq b + (sq a + sq b) = 0 := by
    calc sq a + sq b + (sq a + sq b) = (sq a + sq a) + (sq b + sq b) := by abel
      _ = 0 := by rw [hab, hbb, add_zero]
  calc sq c = -(sq a + sq b) := eq_neg_of_add_eq_zero_right h0
    _ = sq a + sq b := neg_eq_of_add_eq_zero_right hsum

end E5D

#print axioms E5D.sq_chord
