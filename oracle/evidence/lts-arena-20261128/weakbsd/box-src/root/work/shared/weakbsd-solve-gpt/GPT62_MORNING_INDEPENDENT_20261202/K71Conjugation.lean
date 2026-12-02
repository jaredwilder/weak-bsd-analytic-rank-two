import K71Selection
import InertSquareSelection
/-! Genuine rational complex conjugation on the algebraic closure of
the alternate Heegner field, with its exact nontrivial restriction. -/
namespace GPT62Morning
noncomputable section
local instance : Fact (∀ r:ℚ,r^2≠(-71:ℚ)+0*r) :=
  ⟨fun r h => by nlinarith [sq_nonneg r]⟩
local instance (priority := 2000) : Algebra K71 L71 := AlgebraicClosure.instAlgebra K71
local instance : Algebra.IsAlgebraic ℚ L71 := Algebra.IsAlgebraic.trans ℚ K71 L71
local instance : IsAlgClosure ℚ L71 := ⟨inferInstance,inferInstance⟩
abbrev GQ71 := L71 ≃ₐ[ℚ] L71
def embedding71 : L71 →ₐ[ℚ] ℂ := IsAlgClosed.lift
local instance : Algebra L71 ℂ := embedding71.toRingHom.toAlgebra
local instance : IsScalarTower ℚ L71 ℂ := IsScalarTower.of_algebraMap_eq fun r =>
  (embedding71.commutes r).symm
def complexConj71 : GQ71 := (Complex.conjAe.restrictScalars ℚ).restrictNormal L71

theorem conj_embedding (z:L71) :
    embedding71 (complexConj71 z)=star (embedding71 z) :=
  AlgEquiv.restrictNormal_commutes (Complex.conjAe.restrictScalars ℚ) L71 z

theorem conj_order_two : complexConj71*complexConj71=1 := by
  ext x
  apply embedding71.injective
  change embedding71 (complexConj71 (complexConj71 x))=embedding71 x
  rw [conj_embedding,conj_embedding,star_star]

def w71 : L71 := algebraMap K71 L71 (QuadraticAlgebra.omega:K71)

theorem w71_sq : w71*w71=(-71:L71) := by
  rw [w71,←map_mul,QuadraticAlgebra.omega_mul_omega_eq_algebraMap]
  norm_num
  exact map_ofNat _ _

theorem conj_w71 : complexConj71 w71= -w71 := by
  apply embedding71.injective
  change embedding71 (complexConj71 w71)=embedding71 (-w71)
  rw [conj_embedding,map_neg]
  let z := embedding71 w71
  have hz : z*z=(-71:ℂ) := by
    change embedding71 w71 * embedding71 w71 = _
    rw [←map_mul,w71_sq]
    norm_num
    exact map_ofNat _ _
  have hre := congrArg Complex.re hz
  have him := congrArg Complex.im hz
  rw [Complex.mul_re] at hre
  rw [Complex.mul_im] at him
  norm_num at hre him
  have hzero : z.re*z.im=0 := by linarith
  have hr : z.re=0 := by
    rcases mul_eq_zero.mp hzero with h|h
    · exact h
    · rw [h] at hre
      nlinarith [sq_nonneg z.re]
  apply Complex.ext
  · change z.re = -z.re
    linarith
  · change -z.im = -z.im
    rfl

theorem conj_not_fixed_K71 :
    ∃ x:K71,complexConj71 (algebraMap K71 L71 x)≠algebraMap K71 L71 x := by
  refine ⟨QuadraticAlgebra.omega,?_⟩
  change complexConj71 w71≠w71
  rw [conj_w71]
  intro h
  have hz : w71=0 := by
    have hh : (2:L71)*w71=0 := by linear_combination -h
    exact (mul_eq_zero.mp hh).resolve_left (by norm_num)
  have he := w71_sq
  rw [hz,mul_zero] at he
  norm_num at he

theorem conj_on_K71 (z:K71) :
    complexConj71 (algebraMap K71 L71 z)=algebraMap K71 L71 (star z) := by
  rcases z with ⟨a,b⟩
  have hstar : star (⟨a,b⟩ : K71) = (⟨a,-b⟩ : K71) := by
    ext <;> simp [QuadraticAlgebra.star_mk]
  rw [hstar]
  have hform (x y:ℚ) : algebraMap K71 L71 (⟨x,y⟩:K71) =
      algebraMap ℚ L71 x + algebraMap ℚ L71 y*w71 := by
    rw [QuadraticAlgebra.mk_eq_add_smul_omega,Algebra.smul_def,map_add,map_mul]
    change algebraMap K71 L71 (algebraMap ℚ K71 x) +
      algebraMap K71 L71 (algebraMap ℚ K71 y)*w71 = _
    rw [←IsScalarTower.algebraMap_apply,←IsScalarTower.algebraMap_apply]
  rw [hform,hform,map_add,map_mul,AlgEquiv.commutes,AlgEquiv.commutes,conj_w71,map_neg]
  ring

end
#print axioms conj_order_two
#print axioms conj_w71
#print axioms conj_not_fixed_K71
#print axioms conj_on_K71
end GPT62Morning
