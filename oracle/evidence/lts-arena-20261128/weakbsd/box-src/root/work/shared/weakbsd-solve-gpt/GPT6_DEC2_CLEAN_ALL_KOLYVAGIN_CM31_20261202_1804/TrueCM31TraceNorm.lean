import TrueCM31NumberFieldOrderBridge
import Mathlib
/-!
Direct algebraic trace/norm in the genuine quadratic NUMBER FIELD,
not the synthetic quadratic-algebra linear trace: this is required to
characterize all algebraic integers and close the actual O_K equality.
-/
namespace GPT6CM31TrueMaximalOrderBridge
open GPT6ActualAuxProduct
set_option maxHeartbeats 100000000
set_option maxRecDepth 20000
local instance : Fact (∀ r:ℚ,r^2≠(-31:ℚ)+0*r) :=
  ⟨fun r h => by nlinarith [sq_nonneg r]⟩

noncomputable abbrev b31 := QuadraticAlgebra.basis (-31:ℚ) 0

private theorem basis31_zero : (b31 0:K)=1 := by
  apply b31.repr.injective
  ext i
  simp only [Module.Basis.repr_self]
  rw [show (b31.repr (1:K)) i = ![(1:K).re,(1:K).im] i by
    exact congrFun (QuadraticAlgebra.basis_repr_apply (-31:ℚ) 0 (1:K)) i]
  fin_cases i <;> simp [QuadraticAlgebra.re_one,QuadraticAlgebra.im_one]

private theorem basis31_one : (b31 1:K)=QuadraticAlgebra.omega := by
  apply b31.repr.injective
  ext i
  simp only [Module.Basis.repr_self]
  rw [show (b31.repr QuadraticAlgebra.omega) i =
      ![(QuadraticAlgebra.omega:K).re,(QuadraticAlgebra.omega:K).im] i by
    exact congrFun (QuadraticAlgebra.basis_repr_apply (-31:ℚ) 0 (QuadraticAlgebra.omega:K)) i]
  fin_cases i <;> simp [QuadraticAlgebra.re_one,QuadraticAlgebra.im_one]

private theorem matrix00 (z:K) :
  (Algebra.leftMulMatrix b31 z) 0 0=z.re := by
  rw [Algebra.leftMulMatrix_apply,LinearMap.toMatrix_apply]
  rw [basis31_zero]
  simp [QuadraticAlgebra.basis_repr_apply]

private theorem matrix11 (z:K) :
  (Algebra.leftMulMatrix b31 z) 1 1=z.re := by
  rw [Algebra.leftMulMatrix_apply,LinearMap.toMatrix_apply]
  rw [basis31_one]
  simp [QuadraticAlgebra.basis_repr_apply,
    QuadraticAlgebra.im_mul]

private theorem matrix01 (z:K) :
  (Algebra.leftMulMatrix b31 z) 0 1=(-31:ℚ)*z.im := by
  rw [Algebra.leftMulMatrix_apply,LinearMap.toMatrix_apply]
  rw [basis31_one]
  simp [QuadraticAlgebra.basis_repr_apply,
    QuadraticAlgebra.re_mul]

private theorem matrix10 (z:K) :
  (Algebra.leftMulMatrix b31 z) 1 0=z.im := by
  rw [Algebra.leftMulMatrix_apply,LinearMap.toMatrix_apply]
  rw [basis31_zero]
  simp [QuadraticAlgebra.basis_repr_apply]

/-- Genuine trace from K=Q(sqrt(-31)) to Q. -/
theorem true_CM31_algebra_trace_formula (z:K) :
  Algebra.trace ℚ K z=2*z.re := by
  rw [Algebra.trace_eq_matrix_trace b31,Matrix.trace_fin_two]
  rw [matrix00,matrix11]
  ring

/-- Genuine norm from K=Q(sqrt(-31)) to Q. -/
theorem true_CM31_algebra_norm_formula (z:K) :
  Algebra.norm ℚ z=z.re^2+31*z.im^2 := by
  rw [Algebra.norm_eq_matrix_det b31,Matrix.det_fin_two]
  rw [matrix00,matrix11,matrix01,matrix10]
  ring

/-- For every element of the ACTUAL number field that is integral
 over Z, its true number-field trace belongs to Z. -/
theorem true_CM31_integral_trace_integer (z:K)
  (h:IsIntegral ℤ z) :
  ∃ n:ℤ, (n:ℚ)=2*z.re := by
  have ht := Algebra.isIntegral_trace (L:=ℚ) (F:=K) h
  rw [true_CM31_algebra_trace_formula] at ht
  obtain ⟨n,hn⟩ := IsIntegrallyClosed.isIntegral_iff.mp ht
  exact ⟨n,by simpa using hn⟩

/-- The actual number-field norm is integral for each actual algebraic integer. -/
theorem true_CM31_integral_norm_integer (z:K)
  (h:IsIntegral ℤ z) :
  ∃ n:ℤ, (n:ℚ)=z.re^2+31*z.im^2 := by
  have ht := Algebra.isIntegral_norm ℚ h
  rw [true_CM31_algebra_norm_formula] at ht
  obtain ⟨n,hn⟩ := IsIntegrallyClosed.isIntegral_iff.mp ht
  exact ⟨n,by simpa using hn⟩

#print axioms true_CM31_algebra_trace_formula
#print axioms true_CM31_algebra_norm_formula
#print axioms true_CM31_integral_trace_integer
#print axioms true_CM31_integral_norm_integer
end GPT6CM31TrueMaximalOrderBridge
