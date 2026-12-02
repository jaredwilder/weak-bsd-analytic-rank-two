import E34Genuine136BirchTwist
import Mathlib.Analysis.Fourier.ZMod
/-! True explicit fundamental-discriminant136 quadratic Gauss sum:
τ(χ136)^2=136 (χ136 even). Follows from actual ZMod 136 Fourier
inversion and the genuine primitive quadratic eigenvector identity,
not from a finite-field lemma improperly used on composite ZMod 136.
Pinpoints the exact nonzero, unit norm and normalization for the
Birch twisted E34 central value / Farey period formula. -/
namespace E34ComplexPeriod
open E34ManinCertificate DirichletCharacter
set_option maxHeartbeats 1500000
noncomputable section

private theorem actualQuadraticCharacter136_minus_one :
  actualQuadraticCharacter136 (-1:ZMod 136)=1 := by
  rw [actualQuadraticCharacter136_correct]
  have he:quadraticCharacter136 ((-1:ZMod 136).val)=1 := by decide +kernel
  exact_mod_cast he

private theorem actualQuadraticCharacter136_even (a:ZMod 136) :
  actualQuadraticCharacter136 (-a)=actualQuadraticCharacter136 a := by
  rw [←neg_one_mul,map_mul,actualQuadraticCharacter136_minus_one,one_mul]

private theorem chi136_dft_eigen :
  (ZMod.dft (N:=136) (E:=ℂ)) (actualQuadraticCharacter136:ZMod 136→ℂ) =
    fun k:ZMod 136 => actualQuadraticGauss136 * actualQuadraticCharacter136 k := by
  funext k
  rw [DirichletCharacter.IsPrimitive.fourierTransform_eq_inv_mul_gaussSum
       actualQuadraticCharacter136_primitive k,
      actualQuadraticCharacter136_inverse_eq_self]
  rw [actualQuadraticCharacter136_even]
  simp [actualQuadraticGauss136,mul_comm]

theorem true_exact_quadratic_gauss_sum_square_136 :
  actualQuadraticGauss136 ^ 2 = (136:ℂ) := by
  let χ : ZMod 136→ℂ := actualQuadraticCharacter136
  let τ:ℂ:=actualQuadraticGauss136
  have heig : (ZMod.dft (N:=136) (E:=ℂ)) χ = fun k => τ * χ k :=
    chi136_dft_eigen
  have hc : χ (1:ZMod 136)=1 := map_one actualQuadraticCharacter136
  have hchiMinus : χ (-1:ZMod 136)=1 := actualQuadraticCharacter136_minus_one
  have hhalf := congrFun (ZMod.dft_dft χ) (1:ZMod 136)
  have heval : (ZMod.dft (N:=136) (E:=ℂ)) ((ZMod.dft (N:=136) (E:=ℂ)) χ) (1:ZMod 136) =
       τ^2 := by
    rw [heig]
    rw [ZMod.dft_const_mul]
    rw [heig]
    change τ * (τ * χ 1) = τ ^ 2
    rw [hc]
    ring
  have hrhs : (ZMod.dft (N:=136) (E:=ℂ)) ((ZMod.dft (N:=136) (E:=ℂ)) χ) (1:ZMod 136) =
       (136:ℂ) := by
    simpa [hchiMinus,smul_eq_mul] using hhalf
  exact heval.symm.trans hrhs

#print axioms true_exact_quadratic_gauss_sum_square_136
end
end E34ComplexPeriod
