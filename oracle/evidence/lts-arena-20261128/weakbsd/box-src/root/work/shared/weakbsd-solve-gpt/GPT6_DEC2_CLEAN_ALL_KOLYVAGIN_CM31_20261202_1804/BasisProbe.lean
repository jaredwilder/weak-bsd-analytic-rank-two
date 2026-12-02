import TrueCM31NumberFieldOrderBridge
import Mathlib
namespace GPT6CM31TrueMaximalOrderBridge
local instance : Fact (∀ r:ℚ,r^2≠(-31:ℚ)+0*r) := ⟨fun r h=>by nlinarith [sq_nonneg r]⟩
noncomputable abbrev b31 := QuadraticAlgebra.basis (-31:ℚ) 0
#print QuadraticAlgebra.basis_repr_apply
#check Module.Basis.repr_self
#check QuadraticAlgebra.basis
#check QuadraticAlgebra.linearEquivTuple
#check Module.Basis.ofEquivFun_apply
#check Module.Basis.ofEquivFun_repr
#check Finsupp.single_eq_same
example : (b31 0:K)=1 := by
  apply b31.repr.injective
  change Finsupp.single 0 (1:ℚ) = (QuadraticAlgebra.basis (-31:ℚ) 0).repr (1:K)
  -- explicit eta
  change Finsupp.single 0 (1:ℚ) = (QuadraticAlgebra.linearEquivTuple (-31:ℚ) 0) 1 |>.toFinsupp
  rfl
end GPT6CM31TrueMaximalOrderBridge
