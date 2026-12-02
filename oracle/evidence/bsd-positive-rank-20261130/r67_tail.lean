
/- /solve#3 step 5: the TRIANGLE FAMILY has rank ≥ 1 for every even t ≥ 2, sorry-free. -/
theorem nT_ne_zero (t : ℤ) (ht : 2 ≤ t) : nT t ≠ 0 := by
  unfold nT
  have : (0 : ℤ) < t * (t ^ 2 - 1) := by
    apply mul_pos (by omega); nlinarith
  exact this.ne'

theorem triangle_ns (t : ℤ) (ht : 2 ≤ t) :
    (EnQ (nT t)).toAffine.Nonsingular ((((t : ℚ) ^ 2 + 1) / 2) ^ 2)
      (((t : ℚ) ^ 2 + 1) * ((t : ℚ) ^ 2 + 2 * t - 1) * ((t : ℚ) ^ 2 - 2 * t - 1) / 8) := by
  haveI := EnR.isElliptic (nT t) (nT_ne_zero t ht)
  rw [← WeierstrassCurve.Affine.equation_iff_nonsingular, WeierstrassCurve.Affine.equation_iff]
  have h := triangle_point_on_curve t
  simp only at h
  simp only [EnQ]
  linear_combination h

theorem triangle_v2 (t : ℤ) (hte : Even t) : padicValRat 2 ((((t : ℚ) ^ 2 + 1) / 2) ^ 2) = -2 := by
  obtain ⟨s, rfl⟩ := hte
  have hodd : padicValRat 2 (((s + s : ℤ) : ℚ) ^ 2 + 1) = 0 := by
    have : ((s + s : ℤ) : ℚ) ^ 2 + 1 = ((4 * s ^ 2 + 1 : ℤ) : ℚ) := by push_cast; ring
    rw [this, padicValRat.of_int]
    have : ¬ (2 : ℤ) ∣ 4 * s ^ 2 + 1 := by omega
    simp [padicValInt.eq_zero_of_not_dvd this]
  have hne : ((s + s : ℤ) : ℚ) ^ 2 + 1 ≠ 0 := by positivity
  have h2 : padicValRat 2 (2 : ℚ) = 1 := by simpa using padicValRat.self (p := 2) (by norm_num)
  rw [padicValRat.pow, padicValRat.div hne (by norm_num), hodd, h2]
  · norm_num
  all_goals first | exact div_ne_zero hne (by norm_num) | norm_num

/-- **rank ≥ 1 for the triangle family, every even t ≥ 2** (unconditional, explicit point). -/
theorem triangle_rank_ge_one_even (t : ℤ) (ht : 2 ≤ t) (hte : Even t) :
    1 ≤ Module.finrank ℤ (EnQ (nT t)).toAffine.Point := by
  have hv := triangle_v2 t hte
  exact EnR.rank_pos (nT t) (nT_ne_zero t ht) _ _ (triangle_ns t ht) (by rw [hv]; norm_num)

#print axioms triangle_rank_ge_one_even
