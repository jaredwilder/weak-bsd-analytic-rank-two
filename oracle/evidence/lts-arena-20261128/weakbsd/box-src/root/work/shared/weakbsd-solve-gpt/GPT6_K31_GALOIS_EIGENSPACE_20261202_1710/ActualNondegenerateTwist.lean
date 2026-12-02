import ActualAntiClassTwist
import ActualQuadraticSplitting
/-! Strengthen actual arithmetic minus-class twist witness to a
nondegenerate rational point of E80755. A nonzero class modulo three
cannot come from 2-torsion. This is actual elliptic group arithmetic,
not an assumed analytic nonvanishing or an unstated rank claim. -/
namespace BSDQuadraticFixed
open WeierstrassCurve WeierstrassCurve.Affine GPT6ActualAuxProduct
set_option maxHeartbeats 15000000
set_option maxRecDepth 20000
local instance : Fact (∀ r:ℚ,r^2 ≠ (-31:ℚ)+0*r) := ⟨fun r h => by nlinarith [sq_nonneg r]⟩
noncomputable section
local instance : DecidableEq K31 := Classical.decEq _

theorem anti_class_nonzero_twist_y_ne_zero (z:BMinus E2605) (hz:z≠0) :
    ∃ (X Y:ℚ) (P:B31 E2605),
      Y^2=X^3-80755^2*X ∧ Y≠0 ∧
      conjPoint31 E2605 P= -P ∧
      (QuotientAddGroup.mk P:BQ E2605)=z.val := by
  obtain ⟨P,hanti,hmod⟩:=anti_subgroup_pointwise_surjective E2605 z
  have hp0 : P≠0 := by
    intro h
    apply hz
    apply Subtype.ext
    rw [h] at hmod
    simpa using hmod.symm
  rcases actual_E2605_K31_anti_point_twist_coordinates P hanti with hzero | ⟨X,Y,hXY,x,y,h,he,hX,hY⟩
  · exact (hp0 hzero).elim
  refine ⟨X,Y,P,hXY,?_,hanti,hmod⟩
  intro hY0
  have him : y.im=0 := by
    rw [hY0] at hY
    norm_num at hY
    exact hY
  have hantiSome := hanti
  rw [he] at hantiSome
  simp only [conjPoint31,Point.map_some,Point.neg_some,Point.some.injEq] at hantiSome
  have hy : conj31 y= -y := by
    simpa [Affine.negY,E2605,FearlessSquarefreeAnalytic.W,
         FearlessSquarefreeCoeff.EnQ,WeierstrassCurve.baseChange] using hantiSome.2
  have hre : y.re=0 := by
    have hh:=congrArg QuadraticAlgebra.re hy
    rw [conj31_apply,QuadraticAlgebra.re_star,QuadraticAlgebra.re_neg] at hh
    norm_num at hh
    linarith
  have hyzero : y=0 := QuadraticAlgebra.ext hre him
  have hh2 : (2:ℕ) • P=0 := by
    rw [he,two_nsmul]
    apply Point.add_self_of_Y_eq
    simp [E2605,FearlessSquarefreeAnalytic.W,FearlessSquarefreeCoeff.EnQ,
      WeierstrassCurve.baseChange,Affine.negY,hyzero]
  have hzmod : (QuotientAddGroup.mk P:BQ E2605)=0 := by
    apply (QuotientAddGroup.eq_zero_iff P).mpr
    refine ⟨P,?_⟩
    change 3 • P = P
    rw [three_nsmul,←two_nsmul,hh2,add_zero]
  apply hz
  apply Subtype.ext
  exact hmod.symm.trans hzmod

#print axioms anti_class_nonzero_twist_y_ne_zero
end
end BSDQuadraticFixed
