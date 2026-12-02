
/-! KBK process r3: RANK 0 of 32a1 (y² = x³ + 4x) from 32a's CLEAN rational-point classification through the
2-isogeny (x,y) ↦ (y²/(4x²), y(4-x²)/(8x²)) onto y² = x³ - x. -/
theorem W32a1_rat_points (x y : ℚ) (h : y ^ 2 = x ^ 3 + 4 * x) :
    (x = 0 ∧ y = 0) ∨ (x = 2 ∧ y = 4) ∨ (x = 2 ∧ y = -4) := by
  by_cases hx : x = 0
  · left
    subst hx
    refine ⟨rfl, ?_⟩
    have : y ^ 2 = 0 := by linear_combination h
    exact pow_eq_zero_iff (n := 2) (by norm_num) |>.1 this
  · right
    have hx2 : x ^ 2 ≠ 0 := pow_ne_zero 2 hx
    have e1 : y ^ 2 / x ^ 2 / 4 = (x ^ 2 + 4) / (4 * x) := by
      rw [h]; field_simp
    have key : (y * (4 - x ^ 2) / x ^ 2 / 8) ^ 2 = (y ^ 2 / x ^ 2 / 4) ^ 3 - (y ^ 2 / x ^ 2 / 4) := by
      rw [e1]
      simp only [div_pow, mul_pow]
      rw [h]
      field_simp
      ring
    have hY := E32_rat_point_y_eq_zero _ _ key
    have hprod : y * (4 - x ^ 2) = 0 := by
      rcases div_eq_zero_iff.1 hY with h1 | h1
      · rcases div_eq_zero_iff.1 h1 with h2 | h2
        · exact h2
        · exact absurd h2 hx2
      · norm_num at h1
    rcases mul_eq_zero.1 hprod with hy | h4
    · exfalso
      subst hy
      have hx3 : x * (x ^ 2 + 4) = 0 := by linear_combination -h
      rcases mul_eq_zero.1 hx3 with h0 | h0
      · exact hx h0
      · nlinarith [sq_nonneg x]
    · have hx' : (x - 2) * (x + 2) = 0 := by linear_combination -h4
      rcases mul_eq_zero.1 hx' with h2 | h2
      · have hx2' : x = 2 := by linear_combination h2
        subst hx2'
        have hy' : (y - 4) * (y + 4) = 0 := by linear_combination h
        rcases mul_eq_zero.1 hy' with h5 | h5
        · left; exact ⟨rfl, by linear_combination h5⟩
        · right; exact ⟨rfl, by linear_combination h5⟩
      · exfalso
        have hxm : x = -2 := by linear_combination h2
        subst hxm
        nlinarith [sq_nonneg y]

namespace W32a1R
open WeierstrassCurve WeierstrassCurve.Affine

def E : WeierstrassCurve.Affine ℚ := (⟨0, 0, 0, 4, 0⟩ : WeierstrassCurve ℚ).toAffine

def S : Finset (Option (ℚ × ℚ)) := {none, some (0, 0), some (2, 4), some (2, -4)}

def g : E.Point → {o : Option (ℚ × ℚ) // o ∈ S}
  | .zero => ⟨none, by simp [S]⟩
  | @Point.some _ _ _ x y h => ⟨some (x, y), by
      have he := (WeierstrassCurve.Affine.equation_iff _ _).1 h.1
      simp [E] at he
      rcases W32a1_rat_points x y (by linear_combination he) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
        simp [S]⟩

theorem g_inj : Function.Injective g := by
  intro P Q hPQ
  rcases P with _ | ⟨x, y, h⟩ <;> rcases Q with _ | ⟨x', y', h'⟩
  · rfl
  · exact absurd (congrArg Subtype.val hPQ) (by simp [g])
  · exact absurd (congrArg Subtype.val hPQ) (by simp [g])
  · simp only [g, Subtype.mk.injEq, Option.some.injEq, Prod.mk.injEq] at hPQ
    obtain ⟨rfl, rfl⟩ := hPQ
    rfl

instance : Finite E.Point := Finite.of_injective g g_inj

theorem rank_zero : Module.finrank ℤ E.Point = 0 := by
  apply Module.finrank_eq_zero_of_rank_eq_zero
  rw [rank_eq_zero_iff]
  intro P
  refine ⟨(addOrderOf P : ℤ), ?_, ?_⟩
  · exact_mod_cast (addOrderOf_pos P).ne'
  · rw [natCast_zsmul]; exact addOrderOf_nsmul_eq_zero P
end W32a1R

#print axioms W32a1R.rank_zero
