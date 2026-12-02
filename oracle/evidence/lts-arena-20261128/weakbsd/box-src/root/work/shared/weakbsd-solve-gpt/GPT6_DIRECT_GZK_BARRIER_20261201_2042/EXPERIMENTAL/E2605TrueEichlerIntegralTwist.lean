import E2605GaussNonzero
import FourierPrimitive
import Mathlib
/-!
CORE GEOMETRY BRIDGE: actual Eichler primitive underlying the peer's
E2605 complex elliptic uniformization is EXACTLY a finite Gauss twist
of the lower-level X0(32) CM Eichler primitive, not merely a q-derivative.
This is the actual elliptic LOG before exponentiation to a Heegner
point. Modularity/Galois descent/Gross-Zagier height remain open.
-/
namespace GPT6HardGZK
open DirichletCharacter Complex
set_option maxHeartbeats 100000000
set_option maxRecDepth 20000

private theorem summable_eichler_primitive
    (E:WeierstrassCurve ℚ) (q:ℂ) (hq:‖q‖<1) :
  Summable (fun k:ℕ => FearlessJensen.A E k / ((k:ℂ)+1) * q^(k+1)) := by
  have h := (FearlessJensen.D_summable E q hq).norm.mul_left ‖q‖
  apply Summable.of_norm_bounded h
  intro k
  have hd : (1:ℝ) ≤ ‖((k:ℂ)+1)‖ := by
    simp only [← Complex.ofReal_natCast,← Complex.ofReal_add, Complex.norm_real]
    norm_num
  have hh : ‖FearlessJensen.A E k / ((k:ℂ)+1)‖ ≤ ‖FearlessJensen.A E k‖ := by
    rw [norm_div]
    exact div_le_self (norm_nonneg _) hd
  calc
    ‖FearlessJensen.A E k / ((k:ℂ)+1)*q^(k+1)‖ =
       ‖FearlessJensen.A E k / ((k:ℂ)+1)‖ * ‖q‖^(k+1) := by
          rw [norm_mul,norm_pow]
    _ ≤ ‖FearlessJensen.A E k‖ * ‖q‖^(k+1) :=
      mul_le_mul_of_nonneg_right hh (pow_nonneg (norm_nonneg _) _)
    _ = ‖q‖*‖FearlessJensen.A E k * q^k‖ := by
      rw [norm_mul,norm_pow,pow_succ]
      ring

/-- The actual E2605 elliptic logarithm (Eichler integral) BEFORE
passing to the geometric WeierstrassP map is the exact normalized
χ2605-twist of the true E1 elliptic logarithm. All infinite sums
converge, the normalizing Gauss factor is PROVED NONZERO, and every
coefficient comes from the actual original rational curves. -/
theorem actual_E2605_Eichler_primitive_from_E32
     (q:ℂ) (hq:‖q‖<1) :
     FearlessGeometry.primitive (FearlessSquarefreeAnalytic.W 2605) q =
     (∑ b:ZMod 2605, χ2605 b *
       FearlessGeometry.primitive E32Q (q*ZMod.stdAddChar b)) /
         gaussSum χ2605 ZMod.stdAddChar := by
  let c:ℕ→ℂ := fun k => FearlessJensen.A E32Q k / ((k:ℂ)+1)
  have hunit (b:ZMod 2605) : ‖q*ZMod.stdAddChar b‖<1 := by
    rw [norm_mul,norm_std_add_char_2605,mul_one]
    exact hq
  have hsum : ∀ b:ZMod 2605, Summable
      (fun k:ℕ => c k*(q*ZMod.stdAddChar b)^(k+1)) := by
    intro b
    simpa only [c] using summable_eichler_primitive E32Q _ (hunit b)
  have hcoeff (k:ℕ) : c k * χ2605⁻¹ ((k+1:ℕ):ZMod 2605) =
      FearlessJensen.A (FearlessSquarefreeAnalytic.W 2605) k /
        ((k:ℂ)+1) := by
    rw [actual_twist_character_inverse_eq_self]
    unfold c FearlessJensen.A
    rw [actual_E2605_LFunction_coeff_is_quadratic_twist (k+1)]
    simp only [Nat.cast_add,Nat.cast_one]
    ring
  have htwist : Summable
     (fun k:ℕ => (c k*χ2605⁻¹ ((k+1:ℕ):ZMod 2605))*q^(k+1)) := by
    simpa only [hcoeff] using
      summable_eichler_primitive (FearlessSquarefreeAnalytic.W 2605) q hq
  have hsumχ (b:ZMod 2605) : Summable
       (fun k:ℕ => χ2605 b*(c k*(q*ZMod.stdAddChar b)^(k+1))) :=
    (hsum b).mul_left (χ2605 b)
  have hgauss (k:ℕ) := primitive_twist_gauss_identity
    χ2605 actual_twist_character_primitive (k+1)
  have hmain :
    (∑ b:ZMod 2605, χ2605 b *
      FearlessGeometry.primitive E32Q (q*ZMod.stdAddChar b)) =
    gaussSum χ2605 ZMod.stdAddChar *
      FearlessGeometry.primitive (FearlessSquarefreeAnalytic.W 2605) q := by
    change (∑ b:ZMod 2605, χ2605 b *
      ∑' k:ℕ, c k*(q*ZMod.stdAddChar b)^(k+1)) =
      gaussSum χ2605 ZMod.stdAddChar *
      ∑' k:ℕ, FearlessJensen.A (FearlessSquarefreeAnalytic.W 2605) k /
       ((k:ℂ)+1)*q^(k+1)
    calc
      _ = ∑' k:ℕ, ∑ b:ZMod 2605,
           χ2605 b*(c k*(q*ZMod.stdAddChar b)^(k+1)) := by
             rw [Summable.tsum_finsetSum]
             · apply Finset.sum_congr rfl
               intro b hb
               rw [tsum_mul_left]
             · intro b hb
               exact hsumχ b
      _ = ∑' k:ℕ, gaussSum χ2605 ZMod.stdAddChar *
           ((c k * χ2605⁻¹ ((k+1:ℕ):ZMod 2605))*q^(k+1)) := by
             apply tsum_congr
             intro k
             calc
               (∑ b:ZMod 2605,
                χ2605 b*(c k*(q*ZMod.stdAddChar b)^(k+1))) =
                (c k*q^(k+1)) * (∑ b:ZMod 2605,
                  χ2605 b*(ZMod.stdAddChar b)^(k+1)) := by
                    rw [Finset.mul_sum]
                    apply Finset.sum_congr rfl
                    intro b hb
                    rw [mul_pow]
                    ring
               _ = _ := by
                 rw [hgauss]
                 ring
      _ = gaussSum χ2605 ZMod.stdAddChar *
           ∑' k:ℕ, FearlessJensen.A (FearlessSquarefreeAnalytic.W 2605) k /
              ((k:ℂ)+1)*q^(k+1) := by
               rw [tsum_mul_left]
               apply congrArg
               apply tsum_congr
               intro k
               rw [hcoeff]
  rw [hmain]
  field_simp [actual_E2605_gauss_sum_ne_zero]

#print axioms summable_eichler_primitive
#print axioms actual_E2605_Eichler_primitive_from_E32
end GPT6HardGZK
