import GaussTwistCore
import Mathlib
/-!
This is the actual modular-form computational reduction from a LARGE
quadratic-twisted q-expansion to a FINITE sum of translates of a
LOW-CONDUCTOR untwisted q-series. Exact identity for ALL polynomial
Fourier coefficients and all q, no numerical approximations.
-/
namespace GPT6HardGZK
open DirichletCharacter AddChar Complex
set_option maxHeartbeats 100000000
set_option maxRecDepth 10000

/-- The finite Fourier sum of all N translates of a q-polynomial
is EXACTLY the primitive Dirichlet twist of its coefficients.
The Gauss-sum normalizing factor comes from actual DFT. -/
theorem primitive_twist_finite_qseries
    {N:ℕ} [NeZero N] (χ:DirichletCharacter ℂ N)
    (hχ:IsPrimitive χ) (c:ℕ→ℂ) (q:ℂ) (K:ℕ) :
  (∑ b:ZMod N, χ b *
    ∑ n∈Finset.range K, c n * (q * ZMod.stdAddChar b)^n) =
  gaussSum χ ZMod.stdAddChar *
    ∑ n∈Finset.range K, (c n * (χ⁻¹ (n:ZMod N))) * q^n := by
  have hgauss (n:ℕ) := primitive_twist_gauss_identity χ hχ n
  calc
    (∑ b:ZMod N, χ b *
      ∑ n∈Finset.range K, c n * (q * ZMod.stdAddChar b)^n) =
      ∑ b:ZMod N, ∑ n∈Finset.range K,
        χ b * (c n * (q*ZMod.stdAddChar b)^n) := by
          congr 1 with b
          rw [Finset.mul_sum]
    _ = ∑ n∈Finset.range K, ∑ b:ZMod N,
          (c n * q^n) * (χ b * (ZMod.stdAddChar b)^n) := by
          rw [Finset.sum_comm]
          apply Finset.sum_congr rfl
          intro n hn
          apply Finset.sum_congr rfl
          intro b hb
          rw [mul_pow]
          ring
    _ = ∑ n∈Finset.range K,
          (c n*q^n) * (∑ b:ZMod N, χ b * (ZMod.stdAddChar b)^n) := by
          apply Finset.sum_congr rfl
          intro n hn
          rw [Finset.mul_sum]
    _ = ∑ n∈Finset.range K,
          (c n*q^n) * (χ⁻¹ (n:ZMod N) * gaussSum χ ZMod.stdAddChar) := by
          exact Finset.sum_congr rfl (fun n hn=>congrArg _ (hgauss n))
    _ = gaussSum χ ZMod.stdAddChar *
        ∑ n∈Finset.range K, (c n * χ⁻¹ (n:ZMod N)) * q^n := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro n hn
        ring

#print axioms primitive_twist_finite_qseries
end GPT6HardGZK
