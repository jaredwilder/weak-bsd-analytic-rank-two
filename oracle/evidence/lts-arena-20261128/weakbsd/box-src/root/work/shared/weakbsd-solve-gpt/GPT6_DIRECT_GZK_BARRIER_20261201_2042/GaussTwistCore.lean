import Mathlib
import Mathlib.Analysis.Fourier.ZMod
import Mathlib.NumberTheory.DirichletCharacter.GaussSum
/-!
Direct HARD WALL: exact additive-to-multiplicative quadratic twist
identity needed to replace enormous level 217152800 modular q expansion
with low-level (X₀(32)) theta/eta calculations. We do NOT assume
Tunnell, Gross-Zagier, Kolyvagin, or BSD.
-/
namespace GPT6HardGZK
open DirichletCharacter AddChar Complex
set_option maxHeartbeats 100000000
set_option maxRecDepth 10000

/-- The nonunit Fourier coefficients vanish automatically and the
primitive finite quadratic character is an eigenvector of the DFT.
This crucially handles ALL n, including n divisible by N's primes. -/
theorem primitive_twist_gauss_identity
    {N:ℕ} [NeZero N] (χ:DirichletCharacter ℂ N)
    (hχ:IsPrimitive χ) (n:ℕ) :
  (∑ a:ZMod N, χ a * (ZMod.stdAddChar a)^n) =
    χ⁻¹ (n:ZMod N) * gaussSum χ ZMod.stdAddChar := by
  have h := gaussSum_mulShift_of_isPrimitive ZMod.stdAddChar hχ (n:ZMod N)
  unfold gaussSum at h ⊢
  have hphase (a:ZMod N) :
      (ZMod.stdAddChar.mulShift (n:ZMod N)) a =
        (ZMod.stdAddChar a)^n := by
    rw [AddChar.mulShift_apply, ← map_nsmul_eq_pow]
    congr 1
    simp only [nsmul_eq_mul]
  simpa only [hphase] using h

#print axioms primitive_twist_gauss_identity
end GPT6HardGZK
