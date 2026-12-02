import Mathlib
open PowerSeries

/-! /solve#2 step 5: THE HECKE RECURSION FROM THE LOCAL FACTOR. If f is the inverse of 1 - aT + qT² as a power
series (Mathlib's localPowerSeries), its coefficients obey u(k+2) = a·u(k+1) - q·u(k). Feeds twist_of_hecke. -/

theorem hecke_recursion_of_inv {R : Type*} [CommRing R] (a q : R) (f : PowerSeries R)
    (hf : f * (1 - C a * X + C q * X ^ 2) = 1) (k : ℕ) :
    coeff (k + 2) f = a * coeff (k + 1) f - q * coeff k f := by
  have hx : f * (1 - C a * X + C q * X ^ 2) = f - C a * (f * X) + C q * (f * X ^ 2) := by ring
  rw [hx] at hf
  have h := congrArg (coeff (k + 2)) hf
  rw [map_add, map_sub, coeff_C_mul, coeff_C_mul, coeff_mul_X_pow,
    show k + 2 = (k + 1) + 1 by ring, coeff_succ_mul_X] at h
  simp only [coeff_one, show (k + 1 + 1 = 0) = False by simp, if_false] at h
  linear_combination h
