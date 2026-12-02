import ActualRationalTwistAnti
/-! True rational E80755 Mordell-Weil group injects into exact
anti-invariant E2605(K31) subgroup. This is native additive
arithmetic, not just coordinates or mod-3 cohomology. -/
namespace GPT6TrueTwistScale
open WeierstrassCurve WeierstrassCurve.Affine CrossCloseOdd GPT6ActualAuxProduct
set_option maxHeartbeats 15000000
noncomputable section
local instance : Fact (∀ r:ℚ,r^2 ≠ (-31:ℚ)+0*r) := ⟨fun r h => by nlinarith [sq_nonneg r]⟩
local instance : DecidableEq K31 := Classical.decEq _

def trueAntiSubgroup : AddSubgroup (E2605.baseChange K31).Point where
  carrier := {P | conjPoint31 E2605 P= -P}
  zero_mem' := by change conjPoint31 E2605 0 = -0; simp
  add_mem' := by
    intro x y hx hy
    change conjPoint31 E2605 (x+y)=-(x+y)
    change conjPoint31 E2605 x= -x at hx
    change conjPoint31 E2605 y= -y at hy
    rw [map_add,hx,hy,neg_add_rev,add_comm]
  neg_mem' := by
    intro x hx
    change conjPoint31 E2605 (-x)= -(-x)
    change conjPoint31 E2605 x= -x at hx
    simp only [map_neg,hx,neg_neg]

noncomputable def trueRationalTwistAntiSubgroupHom :
  (E80755.baseChange ℚ).Point →+ trueAntiSubgroup :=
{ toFun := fun P => ⟨actualRationalTwistAntiHom P,actualRationalTwistAntiHom_anti P⟩
  map_zero' := by apply Subtype.ext; simp only [map_zero,Subtype.coe_mk,Subtype.coe_zero]
  map_add' := by
    intro P Q
    apply Subtype.ext
    exact map_add actualRationalTwistAntiHom P Q }

theorem trueRationalTwistAntiSubgroupHom_injective :
  Function.Injective trueRationalTwistAntiSubgroupHom := by
  intro x y h
  exact actualRationalTwistAntiHom_injective (congrArg Subtype.val h)

#print axioms trueAntiSubgroup
#print axioms trueRationalTwistAntiSubgroupHom_injective
end
end GPT6TrueTwistScale
