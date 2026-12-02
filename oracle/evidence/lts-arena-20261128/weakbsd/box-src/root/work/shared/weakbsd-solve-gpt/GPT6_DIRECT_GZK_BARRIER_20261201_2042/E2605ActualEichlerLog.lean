import E2605GaussNonzero
import Mathlib
/-!
Direct HEegner-geometry interface WITHOUT importing peer's large
uniformization tree. This is the exact weight-two Eichler integral
(elliptic logarithm q-primitive) of the real E2605 Hasse–Weil form,
expressed through lower-level E1=X0(32) CM Fourier shifts by χ2605.
The local q-primitive formula is definitionally the same series as
FearlessGeometry.primitive in the independent geometry lane. Proving
period lattice normalization/Galois descent/GZ height remains open.
-/
namespace GPT6HardGZK
open DirichletCharacter Complex
set_option maxHeartbeats 100000000
set_option maxRecDepth 20000

noncomputable def exactEichlerLog (E:WeierstrassCurve ℚ) (q:ℂ) : ℂ :=
  ∑' k:ℕ, ((E.LFunction (k+1):ℂ) / ((k:ℂ)+1)) * q^(k+1)

/-- The actual weight-two elliptic primitive is an absolutely
convergent infinite analytic series throughout the entire unit disk. -/
theorem exactEichlerLog_summable (E:WeierstrassCurve ℚ) (q:ℂ)
  (hq:‖q‖<1) :
  Summable (fun k:ℕ => ((E.LFunction (k+1):ℂ) / ((k:ℂ)+1)) * q^(k+1)) := by
  have hbase := FearlessUniversalFourier.summable_disk E q hq
  have hshift : Summable
      (fun k:ℕ => (E.LFunction (k+1):ℂ)*q^(k+1)) := by
    simpa only [FearlessUniversalFourier.a] using
       (summable_nat_add_iff 1).mpr hbase
  apply Summable.of_norm_bounded hshift.norm
  intro k
  have hd : (1:ℝ) ≤ ‖((k:ℂ)+1)‖ := by
    have he : ((k:ℂ)+1) = ((k+1:ℕ):ℂ) := by push_cast; ring
    rw [he,Complex.norm_natCast]
    norm_num
  have hh : ‖(E.LFunction (k+1):ℂ) / ((k:ℂ)+1)‖ ≤
      ‖(E.LFunction (k+1):ℂ)‖ := by
    rw [norm_div]
    exact div_le_self (norm_nonneg _) hd
  calc
    ‖((E.LFunction (k+1):ℂ) / ((k:ℂ)+1)) * q^(k+1)‖ =
       ‖(E.LFunction (k+1):ℂ) / ((k:ℂ)+1)‖ * ‖q‖^(k+1) := by
          rw [norm_mul,norm_pow]
    _ ≤ ‖(E.LFunction (k+1):ℂ)‖ * ‖q‖^(k+1) :=
      mul_le_mul_of_nonneg_right hh (pow_nonneg (norm_nonneg _) _)
    _ = ‖(E.LFunction (k+1):ℂ)*q^(k+1)‖ := by
      rw [norm_mul,norm_pow]

/-- The ACTUAL E2605 elliptic logarithm q-primitive is the exact
composite-Gauss normalized finite sum of 2605 translates of the
low-level CM E1 elliptic logarithm. This is the input needed for
geometrically evaluating the genuine Heegner trace, without making
any unproved point-normalization or Gross–Zagier assertion. -/
theorem actual_E2605_Eichler_log_from_E32
   (q:ℂ) (hq:‖q‖<1) :
   exactEichlerLog (FearlessSquarefreeAnalytic.W 2605) q =
   (∑ b:ZMod 2605, χ2605 b *
     exactEichlerLog E32Q (q*ZMod.stdAddChar b)) /
     gaussSum χ2605 ZMod.stdAddChar := by
  let c:ℕ→ℂ := fun k => (E32Q.LFunction (k+1):ℂ) / ((k:ℂ)+1)
  have hunit (b:ZMod 2605) : ‖q*ZMod.stdAddChar b‖<1 := by
    rw [norm_mul]
    have he : ‖ZMod.stdAddChar b‖=1 := by
      rw [ZMod.stdAddChar_apply,Circle.norm_coe]
    rw [he,mul_one]
    exact hq
  have hsum : ∀ b:ZMod 2605, Summable
      (fun k:ℕ => c k*(q*ZMod.stdAddChar b)^(k+1)) := by
    intro b
    simpa only [c] using exactEichlerLog_summable E32Q _ (hunit b)
  have hcoeff (k:ℕ) : c k * χ2605⁻¹ ((k+1:ℕ):ZMod 2605) =
      ((FearlessSquarefreeAnalytic.W 2605).LFunction (k+1):ℂ) /
        ((k:ℂ)+1) := by
    rw [actual_twist_character_inverse_eq_self]
    unfold c
    rw [actual_E2605_LFunction_coeff_is_quadratic_twist (k+1)]
    simp only [Nat.cast_add,Nat.cast_one]
    ring
  have htwist : Summable
     (fun k:ℕ => (c k*χ2605⁻¹ ((k+1:ℕ):ZMod 2605))*q^(k+1)) := by
    simpa only [hcoeff] using
      exactEichlerLog_summable (FearlessSquarefreeAnalytic.W 2605) q hq
  have hsumχ (b:ZMod 2605) : Summable
       (fun k:ℕ => χ2605 b*(c k*(q*ZMod.stdAddChar b)^(k+1))) :=
    (hsum b).mul_left (χ2605 b)
  have hgauss (k:ℕ) := primitive_twist_gauss_identity
    χ2605 actual_twist_character_primitive (k+1)
  have hmain :
    (∑ b:ZMod 2605, χ2605 b *
      exactEichlerLog E32Q (q*ZMod.stdAddChar b)) =
    gaussSum χ2605 ZMod.stdAddChar *
      exactEichlerLog (FearlessSquarefreeAnalytic.W 2605) q := by
    change (∑ b:ZMod 2605, χ2605 b *
      ∑' k:ℕ, c k*(q*ZMod.stdAddChar b)^(k+1)) =
      gaussSum χ2605 ZMod.stdAddChar *
      ∑' k:ℕ, ((FearlessSquarefreeAnalytic.W 2605).LFunction (k+1):ℂ) /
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
           ∑' k:ℕ, ((FearlessSquarefreeAnalytic.W 2605).LFunction (k+1):ℂ) /
              ((k:ℂ)+1)*q^(k+1) := by
               rw [tsum_mul_left]
               apply congrArg
               apply tsum_congr
               intro k
               rw [hcoeff]
  rw [hmain]
  field_simp [actual_E2605_gauss_sum_ne_zero]

#print axioms exactEichlerLog_summable
#print axioms actual_E2605_Eichler_log_from_E32
end GPT6HardGZK
