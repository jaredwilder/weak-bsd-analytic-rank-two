
theorem E32_nonsingular_root (h2 : (2 : F) ≠ 0) {e : F} (he : e ^ 3 - e = 0) (hd : 3 * e ^ 2 - 1 ≠ 0) :
    (E32 F).Nonsingular e 0 := by
  rw [nonsingular_iff, equation_iff]
  refine ⟨by simp only [E32]; linear_combination -he, Or.inl ?_⟩
  simp only [E32]; intro h; apply hd; linear_combination -h

theorem E32_root_self_neg (h2 : (2 : F) ≠ 0) {e : F} (he : e ^ 3 - e = 0) (hd : 3 * e ^ 2 - 1 ≠ 0) :
    -(Point.some e 0 (E32_nonsingular_root h2 he hd) : (E32 F).Point) = Point.some e 0 (E32_nonsingular_root h2 he hd) := by
  rw [Point.neg_some]
  congr 1
  simp [negY, E32]

theorem E32_root_two_torsion (h2 : (2 : F) ≠ 0) {e : F} (he : e ^ 3 - e = 0) (hd : 3 * e ^ 2 - 1 ≠ 0) :
    (2 : ℕ) • (Point.some e 0 (E32_nonsingular_root h2 he hd) : (E32 F).Point) = 0 := by
  rw [two_nsmul]
  nth_rewrite 1 [← E32_root_self_neg h2 he hd]
  exact neg_add_cancel _
