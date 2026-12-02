

/-! /solve#5 TWISTS: rank 0 for the D = -4 twist y^2 = x^3 + 4x, via the 2-isogeny to y^2 = x^3 - 16x
and the E32 point classification. Every rational point is O, (0,0), (2, 4) or (2, -4). -/

theorem Em4_rat_points (x y : ℚ) (h : y ^ 2 = x ^ 3 + 4 * x) :
    (x = 0 ∧ y = 0) ∨ (x = 2 ∧ (y = 4 ∨ y = -4)) := by
  by_cases hx : x = 0
  · left; subst hx; refine ⟨rfl, ?_⟩; simpa using h
  right
  set X := y ^ 2 / x ^ 2
  set Y := y * (4 - x ^ 2) / x ^ 2
  have hX : X = (x ^ 2 + 4) / x := by
    simp only [X]; rw [h]; field_simp
  have hYX : Y ^ 2 = X ^ 3 - 16 * X := by
    have hY2 : Y ^ 2 = (x ^ 3 + 4 * x) * (4 - x ^ 2) ^ 2 / x ^ 4 := by
      simp only [Y]; rw [← h]; field_simp
    rw [hY2, hX]; field_simp; ring
  have hE : (Y / 8) ^ 2 = (X / 4) ^ 3 - X / 4 := by linear_combination hYX / 64
  have hY0 : Y / 8 = 0 := E32_rat_point_y_eq_zero (X / 4) (Y / 8) hE
  have hY : Y = 0 := by linarith
  have hX3 : X * (X - 4) * (X + 4) = 0 := by rw [hY] at hYX; linear_combination -hYX
  rcases mul_eq_zero.mp hX3 with h1 | h3
  · rcases mul_eq_zero.mp h1 with h0 | h4
    · exfalso
      rw [hX] at h0
      have : x ^ 2 + 4 = 0 := by field_simp at h0; linarith
      nlinarith [sq_nonneg x]
    · have h4' : (x ^ 2 + 4) / x = 4 := by rw [← hX]; linarith
      field_simp at h4'
      have hx2 : (x - 2) ^ 2 = 0 := by linear_combination h4'
      have : x = 2 := by nlinarith [sq_nonneg (x - 2), pow_eq_zero_iff (n := 2) (two_ne_zero) |>.mp hx2]
      subst this
      refine ⟨rfl, ?_⟩
      have : (y - 4) * (y + 4) = 0 := by linear_combination h
      rcases mul_eq_zero.mp this with a | b
      · left; linarith
      · right; linarith
  · exfalso
    have h4' : (x ^ 2 + 4) / x = -4 := by rw [← hX]; linarith
    field_simp at h4'
    nlinarith [sq_nonneg (x + 2), sq_nonneg y, h]

namespace Em4R
open WeierstrassCurve WeierstrassCurve.Affine

def E : WeierstrassCurve.Affine ℚ := (⟨0, 0, 0, 4, 0⟩ : WeierstrassCurve ℚ).toAffine

theorem point_cases (P : E.Point) :
    P = 0 ∨ ∃ (x y : ℚ) (h : E.Nonsingular x y), P = .some x y h ∧
      ((x = 0 ∧ y = 0) ∨ (x = 2 ∧ (y = 4 ∨ y = -4))) := by
  rcases P with _ | ⟨x, y, h⟩
  · left; rfl
  · right
    refine ⟨x, y, h, rfl, Em4_rat_points x y ?_⟩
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
  have hsub : Set.range f ⊆ ({none, some (0, 0), some (2, 4), some (2, -4)} : Set (Option (ℚ × ℚ))) := by
    rintro _ ⟨P, rfl⟩
    rcases point_cases P with rfl | ⟨x, y, h, rfl, hc⟩
    · simp [f]
    · rcases hc with ⟨rfl, rfl⟩ | ⟨rfl, rfl | rfl⟩ <;> simp [f]
  have hfin : (Set.range f).Finite := (Set.toFinite _).subset hsub
  haveI := hfin.to_subtype
  exact Finite.of_injective (fun P => (⟨f P, P, rfl⟩ : Set.range f))
    (fun P Q h => hinj (congrArg Subtype.val h))

/-- **Rank 0 of y² = x³ + 4x** in Mathlib's own Point group. -/
theorem rank_zero : Module.finrank ℤ E.Point = 0 := by
  haveI := point_finite
  apply Module.finrank_eq_zero_of_rank_eq_zero
  rw [rank_eq_zero_iff]
  intro P
  refine ⟨(addOrderOf P : ℤ), ?_, ?_⟩
  · exact_mod_cast (addOrderOf_pos P).ne'
  · rw [natCast_zsmul]; exact addOrderOf_nsmul_eq_zero P

end Em4R

#print axioms Em4R.rank_zero
