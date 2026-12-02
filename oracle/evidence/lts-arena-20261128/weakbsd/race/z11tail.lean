
/- /solve#3 kbk r1 (step 13): UNIQUENESS CORE - a normalized element times a unit is normalized only for the
   unit 1. This is what makes normalized factorizations in ℤ[i] unique (multiplicativity of hc). -/
lemma normdG_unit_eq_one {u w : GaussianInt} (hu : NormdG u) (huw : NormdG (u * w))
    (hw : Zsqrtd.norm w = 1) : w = 1 := by
  obtain ⟨x, y⟩ := w
  obtain ⟨a, b⟩ := u
  rw [Zsqrtd.norm_def] at hw
  simp only at hw
  have hx1 : -1 ≤ x := by nlinarith [sq_nonneg y, sq_nonneg (x + 1)]
  have hx2 : x ≤ 1 := by nlinarith [sq_nonneg y, sq_nonneg (x - 1)]
  have hy1 : -1 ≤ y := by nlinarith [sq_nonneg x, sq_nonneg (y + 1)]
  have hy2 : y ≤ 1 := by nlinarith [sq_nonneg x, sq_nonneg (y - 1)]
  unfold NormdG at hu huw
  rw [Zsqrtd.re_mul, Zsqrtd.im_mul] at huw
  simp only at hu huw
  unfold Normd at hu huw
  interval_cases x <;> interval_cases y <;> first
    | rfl
    | (exfalso; ring_nf at huw; omega)
    | (exfalso; norm_num at hw)
    | (exfalso; simp only [mul_neg, mul_one, mul_zero, neg_mul, one_mul, zero_mul, add_zero, zero_add, sub_zero, neg_zero, neg_neg] at huw; omega)

#print axioms normdG_unit_eq_one
