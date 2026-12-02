

/- /solve#6 step 19 kbk r1: the (5,0) chord class identity (twin of δ_origin_classes):
(x1-5)(x2-5) = 50 (n_chord_vieta, n = 5) ⇒ δ(5,0) = (sq 5, sq 50) = δP1 + δP2. -/
namespace E5D

theorem δ_five_classes (a b s : ℚ) (ha : a ≠ 0) (hb : b ≠ 0) (ha5 : a ≠ 5) (hb5 : b ≠ 5)
    (hab : (a - 5) * (b - 5) = 50) (hs : a * b * 5 = s ^ 2) :
    ((sq 5, sq 50) : Q2 × Q2) = (sq a, sq (a - 5)) + (sq b, sq (b - 5)) := by
  rw [Prod.mk_add_mk]
  refine Prod.ext (sq_chord a b 5 s ha hb (by norm_num) hs) ?_
  exact sq_chord _ _ 50 50 (sub_ne_zero.2 ha5) (sub_ne_zero.2 hb5) (by norm_num)
    (by rw [hab]; norm_num)

end E5D

#print axioms E5D.δ_five_classes
