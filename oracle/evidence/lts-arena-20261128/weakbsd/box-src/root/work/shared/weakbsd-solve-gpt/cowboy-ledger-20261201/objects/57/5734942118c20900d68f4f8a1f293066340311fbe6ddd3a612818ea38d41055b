
namespace C15R
open WeierstrassCurve WeierstrassCurve.Affine

theorem rat_points (x y : ℚ) (h : y ^ 2 = x ^ 3 - 15 * x + 22) :
    (x = 2 ∧ y = 0) ∨ (x = 3 ∧ (y = 2 ∨ y = -2)) ∨ (x = -1 ∧ (y = 6 ∨ y = -6)) := by
  rcases C15_rat_x x y h with rfl | rfl | rfl
  · left; refine ⟨rfl, ?_⟩; exact pow_eq_zero_iff (n := 2) (by norm_num) |>.1 (by linear_combination h)
  · right; left; refine ⟨rfl, ?_⟩
    have : (y - 2) * (y + 2) = 0 := by linear_combination h
    rcases mul_eq_zero.1 this with h1 | h1
    · left; linarith
    · right; linarith
  · right; right; refine ⟨rfl, ?_⟩
    have : (y - 6) * (y + 6) = 0 := by linear_combination h
    rcases mul_eq_zero.1 this with h1 | h1
    · left; linarith
    · right; linarith

def S : Finset (Option (ℚ × ℚ)) :=
  {none, some (2, 0), some (3, 2), some (3, -2), some (-1, 6), some (-1, -6)}

def g : E.Point → {o : Option (ℚ × ℚ) // o ∈ S}
  | .zero => ⟨none, by simp [S]⟩
  | @Point.some _ _ _ x y h => ⟨some (x, y), by
      have he := (WeierstrassCurve.Affine.equation_iff _ _).1 h.1
      simp [E, C15Q] at he
      rcases rat_points x y (by linear_combination he) with ⟨rfl, rfl⟩ | ⟨rfl, rfl | rfl⟩ | ⟨rfl, rfl | rfl⟩ <;>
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

theorem rank_zero : Module.finrank ℤ E.Point = 0 :=
  rank_zero_of_injective C15Q _ g g_inj

end C15R

/-- y^2 = x^3 - 15x + 22: weak BSD reduced to the single remaining coefficient identity. -/
theorem C15_weakBSD_of_coeffs (hL : ∀ n : ℕ, C15Q.LFunction n = C36Q.LFunction n) :
    WeierstrassCurve.Affine.NumberField.WeakBSD C15R.E :=
  C15_weakBSD_of C15R.rank_zero hL

#print axioms C15R.rank_zero
#print axioms C15_weakBSD_of_coeffs
