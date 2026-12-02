import E34Quadratic136Conductor
import Mathlib.Analysis.Fourier.ZMod
/-! TRUE nonzero Gauss sum for the actual primitive fundamental quadratic
character χ136 of Q(sqrt34). Prove via the actual Mathlib DFT linear
EQUIVALENCE on ZMod136, Fourier transform χ=χ^-1 times τ, and χ(1)=1.
Works for composite modulus136, not misusing finite-field Gauss lemmas.
This is the decisive nonvanishing needed to cancel τ in the actual
Birch twist period identity. -/
namespace E34ComplexPeriod
open E34ManinCertificate DirichletCharacter
set_option maxHeartbeats 1500000
noncomputable section

theorem actualQuadraticCharacter136_gauss_nonzero :
  gaussSum actualQuadraticCharacter136 ZMod.stdAddChar ≠ 0 := by
  intro htau
  let χ : DirichletCharacter ℂ 136 := actualQuadraticCharacter136
  have hzero : (ZMod.dft (N:=136) (E:=ℂ)) (χ:ZMod 136→ℂ)=0 := by
    funext k
    rw [DirichletCharacter.IsPrimitive.fourierTransform_eq_inv_mul_gaussSum
      (actualQuadraticCharacter136_primitive) k]
    rw [htau]
    simp
  have hfun : (χ:ZMod 136→ℂ)=0 := by
    apply (ZMod.dft (N:=136) (E:=ℂ)).injective
    simpa using hzero
  have h1 := congrFun hfun (1:ZMod 136)
  have hone : χ (1:ZMod 136) = 1 := map_one χ
  have hh : (1:ℂ)=0 := by calc
       1=χ (1:ZMod 136) := hone.symm
       _=0:=h1
  norm_num at hh

#print axioms actualQuadraticCharacter136_gauss_nonzero
end
end E34ComplexPeriod
