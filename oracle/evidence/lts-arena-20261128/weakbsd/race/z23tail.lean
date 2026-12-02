
/- /solve#4 step 5 (/jspace): normalized classes mod 4 form a GROUP - z normalized and z·w' normalized ⇒ w'
   normalized. The peeling step for gaussS (p^k) = {z^j z̄^(k-j)}. -/
lemma normdZ_div : ∀ a b c d : ZMod 4, NormdZ a b → NormdZ (a * c - b * d) (a * d + b * c) → NormdZ c d := by
  decide

theorem normdG_div {z w : GaussianInt} (hz : NormdG z) (hzw : NormdG (z * w)) : NormdG w := by
  unfold NormdG at *
  rw [Zsqrtd.re_mul, Zsqrtd.im_mul] at hzw
  rw [normd_iff] at *
  push_cast at hzw
  have e1 : ((z.re * w.re + -1 * z.im * w.im : ℤ) : ZMod 4) = (z.re : ZMod 4) * w.re - z.im * w.im := by
    push_cast; ring
  exact normdZ_div _ _ _ _ hz (by simpa [sub_eq_add_neg, mul_comm, mul_left_comm, mul_assoc] using hzw)

#print axioms normdG_div
