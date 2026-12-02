import ActualTwistGroupExplicitFormula
import ActualRationalTwistEmbed
/-! NEW genuine additive hom from E80755(Q) into E2605(K31),
whose image is PROVED pointwise anti-invariant under actual K31
conjugation. This bridges native group maps with the real quadratic
Galois sign, without an unproved point-isomorphism assumption. -/
namespace GPT6TrueTwistScale
open WeierstrassCurve WeierstrassCurve.Affine CrossCloseOdd GPT6ActualAuxProduct
set_option maxHeartbeats 15000000
set_option maxRecDepth 20000
noncomputable section
local instance : Fact (∀ r:ℚ,r^2 ≠ (-31:ℚ)+0*r) := ⟨fun r h => by nlinarith [sq_nonneg r]⟩
local instance : DecidableEq K31 := Classical.decEq _

private theorem conjugate_sqrt_neg31 : conj31 sqrtNeg31= -sqrtNeg31 := by
  apply QuadraticAlgebra.ext
  · simp [conj31_apply,sqrtNeg31,QuadraticAlgebra.re_star,
      QuadraticAlgebra.re_neg]
  · simp [conj31_apply,sqrtNeg31,QuadraticAlgebra.im_star,
      QuadraticAlgebra.im_neg]

private theorem conjugate_inverse_sqrt_neg31 :
  conj31 (sqrtNeg31⁻¹)= -(sqrtNeg31⁻¹) := by
  rw [map_inv₀,conjugate_sqrt_neg31,inv_neg]

private theorem conjugate_scaled_rational_x (x:ℚ) :
  conj31 ((sqrtNeg31⁻¹)^2*algebraMap ℚ K31 x) =
    (sqrtNeg31⁻¹)^2*algebraMap ℚ K31 x := by
  rw [map_mul,map_pow,AlgEquiv.commutes,conjugate_inverse_sqrt_neg31]
  ring

private theorem conjugate_scaled_rational_y (y:ℚ) :
  conj31 ((sqrtNeg31⁻¹)^3*algebraMap ℚ K31 y) =
    -((sqrtNeg31⁻¹)^3*algebraMap ℚ K31 y) := by
  rw [map_mul,map_pow,AlgEquiv.commutes,conjugate_inverse_sqrt_neg31]
  ring

private theorem anti_scaled_rational_point (x y:ℚ)
    (h:(E2605.baseChange K31).Nonsingular
       ((sqrtNeg31⁻¹)^2*algebraMap ℚ K31 x)
       ((sqrtNeg31⁻¹)^3*algebraMap ℚ K31 y)) :
  conjPoint31 E2605 (Point.some _ _ h) = -Point.some _ _ h := by
  simp only [conjPoint31,Point.map_some,Point.neg_some,Point.some.injEq]
  refine ⟨conjugate_scaled_rational_x x,?_⟩
  simpa [E2605,FearlessSquarefreeAnalytic.W,
         FearlessSquarefreeCoeff.EnQ,WeierstrassCurve.baseChange,Affine.negY]
    using conjugate_scaled_rational_y y

noncomputable def actualRationalTwistAntiHom :
  (E80755.baseChange ℚ).Point →+ (E2605.baseChange K31).Point :=
  actualTwistGroupExplicit.toAddMonoidHom.comp (emb31 E80755)

theorem actualRationalTwistAntiHom_injective :
  Function.Injective actualRationalTwistAntiHom :=
  actualTwistGroupExplicit.injective.comp (emb31_injective E80755)

/-- ALL genuine rational E80755(Q) points map to exactly
anti-invariant E2605(K31) points, and the map respects actual
native elliptic addition. -/
theorem actualRationalTwistAntiHom_anti (P:(E80755.baseChange ℚ).Point) :
  conjPoint31 E2605 (actualRationalTwistAntiHom P) =
    -(actualRationalTwistAntiHom P) := by
  cases P with
  | zero =>
    have hz : actualRationalTwistAntiHom (Point.zero:(E80755.baseChange ℚ).Point)=0 :=
      map_zero actualRationalTwistAntiHom
    rw [hz, map_zero, neg_zero]
  | some x y h =>
    have hp : (E80755.baseChange K31).Nonsingular
         (algebraMap ℚ K31 x) (algebraMap ℚ K31 y) :=
      (E80755.baseChange_nonsingular (Algebra.ofId ℚ K31).injective x y).mpr h
    have he : emb31 E80755 (Point.some x y h) =
        Point.some (algebraMap ℚ K31 x) (algebraMap ℚ K31 y) hp := by
      change Point.map (W':=E80755) (Algebra.ofId ℚ K31) (Point.some x y h)=_
      rw [Point.map_some,Point.some.injEq]
      exact ⟨rfl,rfl⟩
    obtain ⟨htgt,hout⟩ := actualTwistGroupExplicit_some
      (algebraMap ℚ K31 x) (algebraMap ℚ K31 y) hp
    change conjPoint31 E2605 (actualTwistGroupExplicit (emb31 E80755 (Point.some x y h))) =
      -(actualTwistGroupExplicit (emb31 E80755 (Point.some x y h)))
    rw [he,hout]
    exact anti_scaled_rational_point x y htgt

#print axioms actualRationalTwistAntiHom_injective
#print axioms actualRationalTwistAntiHom_anti
end
end GPT6TrueTwistScale
