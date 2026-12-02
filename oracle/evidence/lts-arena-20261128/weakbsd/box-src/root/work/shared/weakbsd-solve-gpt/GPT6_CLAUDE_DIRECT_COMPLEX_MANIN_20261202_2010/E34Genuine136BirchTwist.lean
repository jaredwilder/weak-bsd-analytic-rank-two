import E34Genuine136GaussNonzero
import BirchTwist
/-! Direct, actual **primitive χ136** specialization of Claude's
BIRCH TWIST GAUSS FORMULA. Here χ is *exactly* the finite quadratic
character used in the actual 336-edge Farey/Manin certificate.
Crucially τ136 is proven NONZERO via Mathlib's invertible DFT on
COMPOSITE modulus136. Thus the twisted analytic q-series is zero
whenever the genuine additive Fourier sum is exactly zero.
No unknown primitive character, no integer period assumption,
no unsupported CM modular-parametrization bridge. -/
namespace E34ComplexPeriod
open E34ManinCertificate DirichletCharacter
set_option maxHeartbeats 1500000
noncomputable section

private theorem actualQuadraticCharacter136_quadratic :
  (actualQuadraticCharacter136:MulChar (ZMod 136) ℂ).IsQuadratic := by
  intro a
  rw [actualQuadraticCharacter136_correct]
  have he : ∀ z:ZMod 136,
      quadraticCharacter136 z.val=0 ∨ quadraticCharacter136 z.val=1 ∨
        quadraticCharacter136 z.val=-1 := by
    decide +kernel
  rcases he a with hz|ho|hn
  · left
    exact_mod_cast hz
  · right; left
    exact_mod_cast ho
  · right; right
    exact_mod_cast hn

theorem actualQuadraticCharacter136_inverse_eq_self :
  actualQuadraticCharacter136⁻¹ = actualQuadraticCharacter136 :=
  actualQuadraticCharacter136_quadratic.inv

noncomputable def actualQuadraticGauss136 : ℂ :=
  gaussSum actualQuadraticCharacter136 ZMod.stdAddChar

theorem actualQuadraticGauss136_ne_zero : actualQuadraticGauss136 ≠0 :=
  actualQuadraticCharacter136_gauss_nonzero

/-- The ACTUAL conductor136 primitive quadratic twist identity,
with **χ136(n)** (not abstract χ^-1) and the true χ136(a) from Claude's
finite Farey certificate, for arbitrary convergent twisted q-series. -/
theorem true_E34_exact_primitive_quadratic_twist_tsum
 (c w:ℕ→ℂ)
 (hs:∀ a:ZMod 136, Summable fun n:ℕ =>
   c n * ZMod.stdAddChar ((n:ZMod 136)*a) * w n) :
  actualQuadraticGauss136 *
    ∑' n:ℕ, ((quadraticCharacter136 ((n:ZMod 136).val):ℂ)*c n*w n) =
  ∑ a:ZMod 136, (quadraticCharacter136 a.val:ℂ) *
    ∑' n:ℕ,c n*ZMod.stdAddChar ((n:ZMod 136)*a)*w n := by
  have h := BirchTwist.twist_tsum actualQuadraticCharacter136
    actualQuadraticCharacter136_primitive c w hs
  rw [actualQuadraticCharacter136_inverse_eq_self] at h
  simp_rw [actualQuadraticCharacter136_correct] at h
  exact h

/-- Exact cancellation of the Gauss scalar at this ACTUAL positive
fundamental discriminant, not assuming τ ≠0. Proves that an exact
complex weighted-additive Fourier zero gives a zero twisted q-series. -/
theorem true_E34_twisted_central_series_zero_of_additive_sum_zero
 (c w:ℕ→ℂ)
 (hs:∀ a:ZMod 136, Summable fun n:ℕ =>
   c n * ZMod.stdAddChar ((n:ZMod 136)*a)*w n)
 (hzero: (∑ a:ZMod 136, (quadraticCharacter136 a.val:ℂ) *
   ∑' n:ℕ,c n*ZMod.stdAddChar ((n:ZMod 136)*a)*w n)=0) :
  (∑' n:ℕ, (quadraticCharacter136 ((n:ZMod 136).val):ℂ)*c n*w n)=0 := by
  have h := true_E34_exact_primitive_quadratic_twist_tsum c w hs
  rw [hzero] at h
  exact (mul_eq_zero.mp h).resolve_left actualQuadraticGauss136_ne_zero

#print axioms actualQuadraticCharacter136_inverse_eq_self
#print axioms actualQuadraticGauss136_ne_zero
#print axioms true_E34_exact_primitive_quadratic_twist_tsum
#print axioms true_E34_twisted_central_series_zero_of_additive_sum_zero
end
end E34ComplexPeriod
