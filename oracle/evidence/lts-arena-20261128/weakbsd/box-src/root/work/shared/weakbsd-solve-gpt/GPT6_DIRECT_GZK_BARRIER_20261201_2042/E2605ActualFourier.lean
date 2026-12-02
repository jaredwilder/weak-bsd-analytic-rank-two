import Actual2605Quadratic
import GaussTwistInfinite
import FearlessExplicit2605
import FearlessUniversalFourier
import Mathlib
/-!
MAIN REAL-CURVE Fourier identity for actual E2605 and E1=X₀(32):
character χ2605 primitive, quadratic, exactly Jacobi; elliptic
coefficient twist supplied by independently verified Mordell–Weil/CM
arithmetic theorem; generic Gauss additive Fourier identity promoted
to the full infinite holomorphic q-series. NO GZK/Heegner height assumed.
-/
namespace GPT6HardGZK
open DirichletCharacter Complex
set_option maxHeartbeats 100000000
set_option maxRecDepth 20000

private theorem hsq2605 : Squarefree 2605 := by
  rw [Nat.squarefree_iff_nodup_primeFactorsList]
  · decide +kernel
  · norm_num

/-- ACTUAL integer coefficient twisting formula for every n≥0,
including n=0 and all bad primes. -/
theorem actual_E2605_LFunction_coeff_is_quadratic_twist (n:ℕ) :
  ((FearlessSquarefreeAnalytic.W 2605).LFunction n:ℂ) =
    χ2605 (n:ZMod 2605) * (E32Q.LFunction n:ℂ) := by
  by_cases hn : n=0
  · subst n
    simp
  · have h := FearlessSquarefreeCoeff.En_family_coeff_sqfree
      2605 (by norm_num) hsq2605 (by norm_num) n hn
    have hj := chi2605_eq_jacobi_all_integers (n:ℤ)
    change ((FearlessSquarefreeAnalytic.W 2605).LFunction n:ℂ) =
      χ2605 (n:ZMod 2605) * (E32Q.LFunction n:ℂ)
    rw [h]
    rw [show χ2605 (n:ZMod 2605) = (jacobiSym (n:ℤ) 2605:ℂ) from by
      simpa only [Int.cast_natCast] using hj]
    push_cast
    have hdef : (FearlessSquarefreeCoeff.χJ 2605) n =
        jacobiSym (n:ℤ) 2605 := by rfl
    rw [hdef]

private theorem norm_std_add_char_2605 (b:ZMod 2605) :
    ‖ZMod.stdAddChar b‖=1 := by
  rw [ZMod.stdAddChar_apply,Circle.norm_coe]

/-- Final FULL infinite Fourier identity, for the ACTUAL E2605 Hasse–Weil
L-function coefficients (not a synthetic character-twist series):

Σ_{b mod2605} χ(b) f_E1(q ζ^b) = G(χ) f_E2605(q).

Mathematically valid on the entire q-unit disk. No finite truncations.
-/
theorem actual_E2605_fourier_equals_Gauss_twisted_E32
    (q:ℂ) (hq:‖q‖<1) :
    (∑ b:ZMod 2605, χ2605 b *
       FearlessUniversalFourier.disk E32Q (q * ZMod.stdAddChar b)) =
    gaussSum χ2605 ZMod.stdAddChar *
       FearlessUniversalFourier.disk (FearlessSquarefreeAnalytic.W 2605) q := by
  let c:ℕ→ℂ := fun n => (E32Q.LFunction n:ℂ)
  have hbase:∀ b:ZMod 2605,
      Summable (fun n:ℕ => c n * (q * ZMod.stdAddChar b)^n) := by
    intro b
    have hsmall : ‖q*ZMod.stdAddChar b‖<1 := by
      rw [norm_mul,norm_std_add_char_2605,mul_one]
      exact hq
    simpa only [c,FearlessUniversalFourier.a] using
       (FearlessUniversalFourier.summable_disk E32Q _ hsmall)
  have htwist : Summable
       (fun n:ℕ => (c n * χ2605⁻¹ (n:ZMod 2605)) * q^n) := by
    have hs := FearlessUniversalFourier.summable_disk
      (FearlessSquarefreeAnalytic.W 2605) q hq
    have hcoeff (n:ℕ) :
       c n * χ2605⁻¹ (n:ZMod 2605) =
         ((FearlessSquarefreeAnalytic.W 2605).LFunction n:ℂ) := by
      rw [actual_twist_character_inverse_eq_self]
      rw [actual_E2605_LFunction_coeff_is_quadratic_twist]
      ring
    simpa only [hcoeff,FearlessUniversalFourier.a] using hs
  have h := primitive_twist_infinite_qseries χ2605
      actual_twist_character_primitive c q hbase htwist
  change (∑ b:ZMod 2605, χ2605 b *
       FearlessUniversalFourier.disk E32Q (q * ZMod.stdAddChar b)) =
    gaussSum χ2605 ZMod.stdAddChar *
       FearlessUniversalFourier.disk (FearlessSquarefreeAnalytic.W 2605) q
  simp only [FearlessUniversalFourier.disk,FearlessUniversalFourier.a]
  simpa only [c,actual_twist_character_inverse_eq_self,
        actual_E2605_LFunction_coeff_is_quadratic_twist,mul_comm] using h

#print axioms actual_E2605_LFunction_coeff_is_quadratic_twist
#print axioms actual_E2605_fourier_equals_Gauss_twisted_E32
end GPT6HardGZK
