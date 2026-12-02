

/- /solve#6 step 19 GENERAL shot at GAP B2.1 for EVERY congruent curve y² = x³ − n²x over ℚ:
the 2-descent map x ↦ ([x], [x − n]) is additive on every generic chord. -/
namespace E5D

theorem congruent_delta_chord (n x1 y1 x2 y2 : ℚ) (hx : x1 ≠ x2)
    (h1 : y1 ^ 2 = x1 ^ 3 - n ^ 2 * x1) (h2 : y2 ^ 2 = x2 ^ 3 - n ^ 2 * x2)
    (a0 : x1 ≠ 0) (b0 : x2 ≠ 0) (an : x1 ≠ n) (bn : x2 ≠ n)
    (c0 : ((y1 - y2) / (x1 - x2)) ^ 2 - x1 - x2 ≠ 0)
    (cn : ((y1 - y2) / (x1 - x2)) ^ 2 - x1 - x2 ≠ n) :
    ((sq (((y1 - y2) / (x1 - x2)) ^ 2 - x1 - x2),
      sq (((y1 - y2) / (x1 - x2)) ^ 2 - x1 - x2 - n)) : Q2 × Q2) =
      (sq x1, sq (x1 - n)) + (sq x2, sq (x2 - n)) := by
  obtain ⟨A, B⟩ := chord_vieta n x1 y1 x2 y2 hx h1 h2
  rw [Prod.mk_add_mk]
  exact Prod.ext (sq_chord _ _ _ _ a0 b0 c0 A)
    (sq_chord _ _ _ _ (sub_ne_zero.2 an) (sub_ne_zero.2 bn) (sub_ne_zero.2 cn) B)

end E5D

#print axioms E5D.congruent_delta_chord
