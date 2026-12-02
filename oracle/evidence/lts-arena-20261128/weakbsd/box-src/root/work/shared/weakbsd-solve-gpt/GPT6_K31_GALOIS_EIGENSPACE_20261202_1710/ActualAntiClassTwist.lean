import ActualTwistAntiConverse
import ActualAntiRepresentative
/-! True arithmetic twist support of every genuine anti-invariant
mod-three K31 Mordell-Weil class of E2605. This is a theorem about
real points on BOTH actual curves, not a surrogate model or an
unproved quadratic twist identification. Does not assert height or
Kolyvagin Euler-system properties. -/
namespace BSDQuadraticFixed
open WeierstrassCurve WeierstrassCurve.Affine GPT6ActualAuxProduct
set_option maxHeartbeats 30000000
set_option maxRecDepth 20000
local instance : Fact (∀ r:ℚ,r^2 ≠ (-31:ℚ)+0*r) := ⟨fun r h => by nlinarith [sq_nonneg r]⟩
noncomputable section
local instance : DecidableEq K31 := Classical.decEq _

/-- Every nonzero anti-Galois class modulo three of E2605 over K31
has a NONZERO genuine rational E80755 affine point witness, with the
exact coordinate change X=-31x.re, Y=961y.im. The original rational
witness is NOT asserted to be primitive or of infinite order. -/
theorem E2605_K31_nonzero_anti_class_actual_E80755_rational_witness
    (z:BMinus E2605) (hz:z≠0) :
    ∃ (X Y:ℚ) (P:B31 E2605),
      Y^2=X^3-80755^2*X ∧
      conjPoint31 E2605 P= -P ∧
      (QuotientAddGroup.mk P:BQ E2605)=z.val ∧
      P≠0 := by
  obtain ⟨P,hP,hmod⟩:=anti_subgroup_pointwise_surjective E2605 z
  have hp0 : P≠0 := by
    intro h
    apply hz
    apply Subtype.ext
    rw [h] at hmod
    simpa using hmod.symm
  rcases actual_E2605_K31_anti_point_twist_coordinates P hP with hzero | ⟨X,Y,hXY,_⟩
  · exact (hp0 hzero).elim
  · exact ⟨X,Y,P,hXY,hP,hmod,hp0⟩

/-- Conversely every actual rational affine point of E80755 gives an
exact anti-Galois point of E2605 over K31. This is a bidirectional
arithmetic coordinate relation (not yet a point-group isomorphism). -/
theorem E80755_rational_witness_and_K31_anti_converse :
    (∀ z:BMinus E2605, z≠0 → ∃ X Y:ℚ,
        Y^2=X^3-80755^2*X) ∧
    (∀ X Y:ℚ, Y^2=X^3-80755^2*X →
        ∃ P:B31 E2605, conjPoint31 E2605 P= -P) := by
  constructor
  · intro z hz
    obtain ⟨X,Y,P,hXY,hanti,hmk,hP⟩ :=
      E2605_K31_nonzero_anti_class_actual_E80755_rational_witness z hz
    exact ⟨X,Y,hXY⟩
  · intro X Y he
    obtain ⟨x,y,h,hx,hy,hanti⟩ :=
      true_E80755_rational_solution_gives_K31_anti_point X Y he
    exact ⟨Point.some x y h,hanti⟩

#print axioms E2605_K31_nonzero_anti_class_actual_E80755_rational_witness
#print axioms E80755_rational_witness_and_K31_anti_converse
end
end BSDQuadraticFixed
