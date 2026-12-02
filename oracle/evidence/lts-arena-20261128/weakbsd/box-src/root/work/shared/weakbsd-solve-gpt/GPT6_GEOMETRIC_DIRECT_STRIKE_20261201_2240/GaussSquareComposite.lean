import Mathlib
/-!
Exact quadratic Gauss normalization for ALL composite conductors:
DFT is an eigenfunction on primitive even quadratic characters, and
its square is reflection times N. This avoids applying the finite-field
GaussSum_sq theorem illegally to the composite ring ZMod N.
-/
namespace GPT6CompositeGauss
open DirichletCharacter
set_option maxHeartbeats 10000000

variable {N : ℕ} [NeZero N]

theorem primitive_even_quadratic_gauss_square
    (χ : DirichletCharacter ℂ N)
    (hp : DirichletCharacter.IsPrimitive χ)
    (hq : χ ^ 2 = 1)
    (he : χ (-1) = 1) :
    gaussSum χ ZMod.stdAddChar ^ 2 = (N : ℂ) := by
  let G : ℂ := gaussSum χ ZMod.stdAddChar
  have hinv : χ⁻¹ = χ := by
    apply inv_eq_of_mul_eq_one_right
    simpa only [← pow_two] using hq
  have hneg (k : ZMod N) : χ (-k) = χ k := by
    calc
      χ (-k) = χ ((-1 : ZMod N) * k) := by rw [neg_one_mul]
      _ = χ (-1) * χ k := map_mul χ _ _
      _ = χ k := by rw [he, one_mul]
  have hf (k : ZMod N) :
      ZMod.dft (χ : ZMod N → ℂ) k = G * χ k := by
    rw [DirichletCharacter.IsPrimitive.fourierTransform_eq_inv_mul_gaussSum hp k]
    rw [hinv, hneg]
    simp [G, mul_comm]
  have hfun : ZMod.dft (χ : ZMod N → ℂ) = fun k => G * χ k := funext hf
  have htwice : ZMod.dft (ZMod.dft (χ : ZMod N → ℂ)) (1 : ZMod N) = G ^ 2 := by
    calc
      ZMod.dft (ZMod.dft (χ : ZMod N → ℂ)) 1 =
        ZMod.dft (fun k => G * χ k) 1 := by rw [hfun]
      _ = G * ZMod.dft (χ : ZMod N → ℂ) 1 := by exact congrFun (ZMod.dft_const_mul G (χ : ZMod N → ℂ)) 1
      _ = G * (G * χ (1 : ZMod N)) := by rw [hf]
      _ = G ^ 2 := by simp [pow_two]
  have hdouble := congrFun (ZMod.dft_dft (χ : ZMod N → ℂ)) (1 : ZMod N)
  simp only [Pi.smul_apply, smul_eq_mul] at hdouble
  have hχminus : χ (-(1 : ZMod N)) = 1 := by simpa using he
  rw [hχminus, mul_one] at hdouble
  calc
    gaussSum χ ZMod.stdAddChar ^ 2 = G ^ 2 := rfl
    _ = ZMod.dft (ZMod.dft (χ : ZMod N → ℂ)) 1 := htwice.symm
    _ = (N : ℂ) := hdouble

#print axioms primitive_even_quadratic_gauss_square
end GPT6CompositeGauss
