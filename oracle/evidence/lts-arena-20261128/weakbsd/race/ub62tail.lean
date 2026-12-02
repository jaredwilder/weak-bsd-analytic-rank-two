

/- /solve#6 step 14 shot at GAP B2.1a: δ_chord_classes PROVED on every chord avoiding x ∈ {0, 5};
the single honest sorry left is the torsion-touching chords. -/
namespace E5D

theorem δ_chord_classes' (x1 y1 x2 y2 x3 y3 : ℚ) (h1 : E5R.E.Nonsingular x1 y1)
    (h2 : E5R.E.Nonsingular x2 y2) (h3 : E5R.E.Nonsingular x3 y3)
    (hs : ∃ s : ℚ, x1 * x2 * x3 = s ^ 2) (ht : ∃ t : ℚ, (x1 - 5) * (x2 - 5) * (x3 - 5) = t ^ 2) :
    δfun (.some x3 y3 h3) = δfun (.some x1 y1 h1) + δfun (.some x2 y2 h2) := by
  by_cases hg : x1 ≠ 0 ∧ x2 ≠ 0 ∧ x3 ≠ 0 ∧ x1 ≠ 5 ∧ x2 ≠ 5 ∧ x3 ≠ 5
  · obtain ⟨a1, a2, a3, b1, b2, b3⟩ := hg
    obtain ⟨s, hs⟩ := hs
    obtain ⟨t, ht⟩ := ht
    simp only [δfun, if_neg a1, if_neg a2, if_neg a3, if_neg b1, if_neg b2, if_neg b3, Prod.mk_add_mk]
    exact Prod.ext (sq_chord _ _ _ s a1 a2 a3 hs)
      (sq_chord _ _ _ t (sub_ne_zero.2 b1) (sub_ne_zero.2 b2) (sub_ne_zero.2 b3) ht)
  · -- GAP B2.1a-torsion: a chord through x ∈ {0, 5} (uses the -25 / 50 substitutes)
    sorry

end E5D

#print axioms E5D.δ_chord_classes'
