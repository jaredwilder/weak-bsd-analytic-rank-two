
/-! rank 0 for y² = x³ + 6x² + x: every rational point is O, (0,0), (-1, 2), (-1, -2). -/
theorem sq_ne_two_rat (q : ℚ) : q ^ 2 ≠ 2 := by
  intro hq2
  apply irrational_sqrt_two
  refine ⟨|q|, ?_⟩
  rw [Rat.cast_abs, ← Real.sqrt_sq_eq_abs]
  congr 1
  exact_mod_cast hq2

theorem G6_rat_points (x y : ℚ) (h : y ^ 2 = x ^ 3 + 6 * x ^ 2 + x) :
    (x = 0 ∧ y = 0) ∨ (x = -1 ∧ (y = 2 ∨ y = -2)) := by
  by_cases hx : x = 0
  · left; subst hx; refine ⟨rfl, ?_⟩; simpa using h
  right
  set X := y ^ 2 / x ^ 2
  set Y := y * (1 - x ^ 2) / x ^ 2
  have hX : X = (x ^ 2 + 6 * x + 1) / x := by
    simp only [X]; rw [h]; field_simp
  have hYX : Y ^ 2 = X * (X ^ 2 - 12 * X + 32) := by
    have hY2 : Y ^ 2 = (x ^ 3 + 6 * x ^ 2 + x) * (1 - x ^ 2) ^ 2 / x ^ 4 := by
      simp only [Y]; rw [← h]; field_simp
    rw [hY2, hX]; field_simp; ring
  have hE : (Y / 8) ^ 2 = ((X - 4) / 4) ^ 3 - (X - 4) / 4 := by linear_combination hYX / 64
  have hY0 : Y / 8 = 0 := E32_rat_point_y_eq_zero ((X - 4) / 4) (Y / 8) hE
  have hY : y * (1 - x ^ 2) = 0 := by
    have : Y = 0 := by linarith
    simp only [Y] at this
    field_simp at this
    linear_combination this
  rcases mul_eq_zero.mp hY with hy | h1
  · exfalso
    subst hy
    have : x * (x ^ 2 + 6 * x + 1) = 0 := by linear_combination -h
    rcases mul_eq_zero.mp this with h0 | h0
    · exact hx h0
    · exact sq_ne_two_rat ((x + 3) / 2) (by linear_combination h0 / 4)
  · have : (x - 1) * (x + 1) = 0 := by linear_combination -h1
    rcases mul_eq_zero.mp this with a | b
    · exfalso
      have : x = 1 := by linarith
      subst this
      exact sq_ne_two_rat (y / 2) (by linear_combination h / 4)
    · have : x = -1 := by linarith
      subst this
      refine ⟨rfl, ?_⟩
      have : (y - 2) * (y + 2) = 0 := by linear_combination h
      rcases mul_eq_zero.mp this with a | b
      · left; linarith
      · right; linarith

namespace G6R
open WeierstrassCurve WeierstrassCurve.Affine

def E : WeierstrassCurve.Affine ℚ := (⟨0, 6, 0, 1, 0⟩ : WeierstrassCurve ℚ).toAffine

theorem point_cases (P : E.Point) :
    P = 0 ∨ ∃ (x y : ℚ) (h : E.Nonsingular x y), P = .some x y h ∧
      ((x = 0 ∧ y = 0) ∨ (x = -1 ∧ (y = 2 ∨ y = -2))) := by
  rcases P with _ | ⟨x, y, h⟩
  · left; rfl
  · right
    refine ⟨x, y, h, rfl, G6_rat_points x y ?_⟩
    have he := (WeierstrassCurve.Affine.equation_iff _ _).1 h.1
    simp [E] at he
    linear_combination he

theorem point_finite : Finite E.Point := by
  classical
  let f : E.Point → Option (ℚ × ℚ) := fun P => match P with
    | .zero => none
    | .some x y _ => some (x, y)
  have hinj : Function.Injective f := by
    intro P Q hPQ
    rcases P with _ | ⟨x, y, h⟩ <;> rcases Q with _ | ⟨x', y', h'⟩ <;> simp_all [f]
  have hsub : Set.range f ⊆ ({none, some (0, 0), some (-1, 2), some (-1, -2)} : Set (Option (ℚ × ℚ))) := by
    rintro _ ⟨P, rfl⟩
    rcases point_cases P with rfl | ⟨x, y, h, rfl, hc⟩
    · simp [f]
    · rcases hc with ⟨rfl, rfl⟩ | ⟨rfl, rfl | rfl⟩ <;> simp [f]
  have hfin : (Set.range f).Finite := (Set.toFinite _).subset hsub
  haveI := hfin.to_subtype
  exact Finite.of_injective (fun P => (⟨f P, P, rfl⟩ : Set.range f))
    (fun P Q h => hinj (congrArg Subtype.val h))

/-- **Rank 0 of y² = x³ + 6x² + x.** -/
theorem rank_zero : Module.finrank ℤ E.Point = 0 := by
  haveI := point_finite
  apply Module.finrank_eq_zero_of_rank_eq_zero
  rw [rank_eq_zero_iff]
  intro P
  refine ⟨(addOrderOf P : ℤ), ?_, ?_⟩
  · exact_mod_cast (addOrderOf_pos P).ne'
  · rw [natCast_zsmul]; exact addOrderOf_nsmul_eq_zero P
end G6R
