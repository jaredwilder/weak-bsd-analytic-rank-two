import JacobiLift
import Mathlib.Algebra.QuadraticAlgebra.NormDeterminant
namespace BSDLift
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 5000000
variable {F:Type*} [Field F] [Fintype F] [DecidableEq F] (d:F)
abbrev K := QuadraticAlgebra F d 0
variable [Fact (∀ r:F,r^2 ≠ d+0*r)] [Fintype (K d)] [DecidableEq (K d)]

theorem norm_eq (x:K d) : Algebra.norm F x=QuadraticAlgebra.norm x := by
  exact QuadraticAlgebra.det_toLinearMap_eq_norm x

def lift (χ:MulChar F ℂ) : MulChar (K d) ℂ where
  toMonoidHom := χ.toMonoidHom.comp QuadraticAlgebra.norm
  map_nonunit' x hx := by
    have hz : x=0 := not_ne_iff.mp (fun h=>hx (isUnit_iff_ne_zero.mpr h))
    subst x
    change χ (QuadraticAlgebra.norm (0:K d))=0
    rw [QuadraticAlgebra.norm_zero,MulChar.map_zero]

@[simp] theorem lift_apply (χ:MulChar F ℂ) (x:K d) :
    lift d χ x = χ (QuadraticAlgebra.norm x) := rfl

theorem lift_nontriv (χ:MulChar F ℂ) (hχ:χ≠1) : lift d χ≠1 := by
  intro h
  apply hχ
  apply MulChar.ext
  intro u
  obtain ⟨x,hx⟩:=FiniteField.norm_surjective F (K d) (u:F)
  rw [norm_eq d] at hx
  have hx0:x≠0 := by intro hz; rw [hz,QuadraticAlgebra.norm_zero] at hx; exact u.ne_zero hx.symm
  have hh := DFunLike.congr_fun h x
  rw [lift_apply,hx,MulChar.one_apply (isUnit_iff_ne_zero.mpr hx0)] at hh
  simpa only [MulChar.one_apply_coe] using hh

theorem lift_mul (χ η:MulChar F ℂ) : lift d (χ*η)=lift d χ*lift d η := by
  apply MulChar.ext
  intro u
  simp [MulChar.mul_apply]

theorem lift_sq (χ:MulChar F ℂ) : lift d (χ^2)=(lift d χ)^2 := by simp [pow_two,lift_mul]

theorem lift_one : lift d (1:MulChar F ℂ)=1 := by
  apply MulChar.ext
  intro u
  rw [lift_apply,MulChar.one_apply_coe]
  apply MulChar.one_apply
  exact u.isUnit.map QuadraticAlgebra.norm

def qc (L:Type*) [Field L] [Fintype L] [DecidableEq L] : MulChar L ℂ :=
  (quadraticChar L).ringHomComp (Int.castRingHom ℂ)

theorem qc_apply {L:Type*} [Field L] [Fintype L] [DecidableEq L] (x:L) :
    qc L x = (quadraticChar L x:ℂ) := rfl

theorem qc_sq (L:Type*) [Field L] [Fintype L] [DecidableEq L] : qc L^2=1 := by
  apply MulChar.ext
  intro u
  rw [MulChar.pow_apply_coe,MulChar.one_apply_coe,qc_apply,←Int.cast_pow,
    quadraticChar_sq_one (Units.ne_zero u),Int.cast_one]

theorem qc_nontriv (L:Type*) [Field L] [Fintype L] [DecidableEq L] (hchar:ringChar L≠2) :
    qc L≠1 := by
  obtain ⟨x,hx⟩:=quadraticChar_exists_neg_one' (F:=L) hchar
  intro h
  have he := DFunLike.congr_fun h (x:L)
  rw [qc_apply,hx,MulChar.one_apply_coe] at he
  norm_num at he

theorem lift_qc (hF:ringChar F≠2) (hK:ringChar (K d)≠2) :
    lift d (qc F)=qc (K d) := by
  apply BSDPure.quadratic_unique
  · rw [←lift_sq,qc_sq,lift_one]
  · exact qc_sq _
  · exact lift_nontriv d _ (qc_nontriv F hF)
  · exact qc_nontriv _ hK

theorem jacobi_lift (hF:ringChar F≠2) (h2:(2:F)≠0) (hd:¬IsSquare d)
    (χ η:MulChar F ℂ) (hχ:χ≠1) :
    jacobiSum (lift d χ) (lift d η)=-(jacobiSum χ η)^2 := by
  rw [←norm_sum_lift hF h2 d hd χ η hχ]
  unfold jacobiSum normSum
  rw [BSDPure.sum_coords d 0]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro u hu
  apply Finset.sum_congr rfl
  intro v hv
  simp only [lift_apply,QuadraticAlgebra.norm_def]
  simp only [QuadraticAlgebra.re_sub,QuadraticAlgebra.im_sub,QuadraticAlgebra.re_one,QuadraticAlgebra.im_one,zero_sub]
  congr 1 <;> ring

#print axioms norm_eq
#print axioms lift_nontriv
#print axioms lift_qc
#print axioms jacobi_lift
end
end BSDLift
