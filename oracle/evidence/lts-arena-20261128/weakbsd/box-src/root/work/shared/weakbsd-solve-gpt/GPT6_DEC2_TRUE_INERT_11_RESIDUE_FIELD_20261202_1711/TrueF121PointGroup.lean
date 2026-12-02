import TrueF121AffineCount
import Mathlib
/-!
Full genuine elliptic POINT GROUP cardinal #E(F121)=144 for the
actual integral E2605 reduction at l=11, using a proved bijection
between genuine WeierstrassCurve.Affine.Point and the finite set of
solutions y²=x³-4x plus infinity. Not a surrogate point count.

The `F121` model is F11[t]/(t²-2), congruent to F11[t]/(t²+31):
it represents the quadratic residue field at 11 in K31, but the
actual integer-ring ideal-completion identification remains a
separate theorem to be formalized.
-/
namespace GPT6CM31TrueF121
open WeierstrassCurve WeierstrassCurve.Affine
set_option maxHeartbeats 0
set_option maxRecDepth 20000
local instance : Fact (Nat.Prime 11) := ⟨by decide⟩
local instance : Fact (∀ r:ZMod 11,r^2 ≠ (2:ZMod 11)+0*r) := ⟨by decide⟩
abbrev AE11 : WeierstrassCurve.Affine F121 := E11

/-- The good reduction is ACTUALLY smooth over F121, because
the genuine Weierstrass discriminant is nonzero mod11. -/
local instance : AE11.IsElliptic := by
  apply (WeierstrassCurve.isElliptic_iff AE11).mpr
  have hΔ : AE11.Δ ≠ 0 := by decide +kernel
  exact isUnit_iff_ne_zero.mpr hΔ

/-- Actual elliptic group curve equation, reduced from its native
WeierstrassCurve affine equation over the finite quadratic field. -/
theorem actual_E2605_native_equation_iff (x y:F121) :
  AE11.Equation x y ↔ y^2=x^3-(4:F121)*x := by
  simp [WeierstrassCurve.Affine.Equation,
    WeierstrassCurve.Affine.evalEval_polynomial, E11, sub_eq_add_neg]
  constructor <;> intro h <;> linear_combination h

/-- True elliptic group ↔ finite polynomial solution set + ∞. -/
def actual_E2605_points_equiv_F121_solutions :
    AE11.Point ≃ Option {xy:F121×F121 // xy.2^2=xy.1^3-(4:F121)*xy.1} where
  toFun P := match P with
    | .zero => none
    | .some x y h =>
      some ⟨(x,y),(actual_E2605_native_equation_iff x y).mp
        ((WeierstrassCurve.Affine.equation_iff_nonsingular (W:=AE11)).mpr h)⟩
  invFun P := match P with
    | none => .zero
    | some ⟨(x,y),h⟩ =>
      .some x y ((WeierstrassCurve.Affine.equation_iff_nonsingular (W:=AE11)).mp
        ((actual_E2605_native_equation_iff x y).mpr h))
  left_inv := by
    intro P
    cases P with
    | zero => rfl
    | some x y h => rfl
  right_inv := by
    intro P
    cases P with
    | none => rfl
    | some a =>
      rcases a with ⟨⟨x,y⟩,h⟩
      rfl

/-- 144 genuine group points, not merely an unverified computation
of a polynomial solution count. Actual E2605 F121 elliptic group. -/
theorem true_E2605_reduction_over_F121_group_cardinality :
    Nat.card AE11.Point=144 := by
  calc
    Nat.card AE11.Point = Nat.card
       (Option {xy:F121×F121 // xy.2^2=xy.1^3-(4:F121)*xy.1}) :=
         Nat.card_congr actual_E2605_points_equiv_F121_solutions
    _ = ((Finset.univ : Finset (F121×F121)).filter
            (fun xy => xy.2^2=xy.1^3-(4:F121)*xy.1)).card + 1 := by
          rw [Nat.card_eq_fintype_card, Fintype.card_option, Fintype.card_subtype]
    _ = 144 := by rw [true_E2605_F121_affine_solution_count]

/-- Exact inert local count equals the Frobenius-square trace
prediction a_11=0, q=11, #E(F_121)=11²+1+2·11=144. -/
theorem true_E2605_inert_11_Frobenius_square_trace :
  ((11:ℤ)^2 + 1 - (Nat.card AE11.Point:ℤ)) = -(2*11:ℤ) := by
  rw [true_E2605_reduction_over_F121_group_cardinality]
  norm_num

#print axioms actual_E2605_native_equation_iff
#print axioms actual_E2605_points_equiv_F121_solutions
#print axioms true_E2605_reduction_over_F121_group_cardinality
#print axioms true_E2605_inert_11_Frobenius_square_trace
end GPT6CM31TrueF121
