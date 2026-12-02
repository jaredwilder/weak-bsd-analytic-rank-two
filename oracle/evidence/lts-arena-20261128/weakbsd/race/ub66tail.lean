

/- /solve#6 step 17 (/jspace) shot at the last δ_add sorry (chord third point = (0,0)):
the class identity δ(0,0) = δ(P1) + δ(P2) when x1·x2 = -25 (Vieta through the origin). -/
namespace E5D

theorem δ_origin_classes (a b t : ℚ) (ha : a ≠ 0) (hb : b ≠ 0) (ha5 : a ≠ 5) (hb5 : b ≠ 5)
    (hab : a * b = -25) (ht : (a - 5) * (b - 5) * (-5) = t ^ 2) :
    ((sq (-25), sq (-5)) : Q2 × Q2) = (sq a, sq (a - 5)) + (sq b, sq (b - 5)) := by
  rw [Prod.mk_add_mk]
  refine Prod.ext (sq_chord a b (-25) 25 ha hb (by norm_num) ?_) ?_
  · show a * b * (-25) = 25 ^ 2
    rw [hab]; norm_num
  · exact sq_chord _ _ _ t (sub_ne_zero.2 ha5) (sub_ne_zero.2 hb5) (by norm_num) ht

end E5D

#print axioms E5D.δ_origin_classes
