import FormalConjectures.Millennium.BSD
/-! /solve#3 step 3 (/jspace): WALL A BRIDGE. The official local factor is (localPolynomial)⁻¹ as a power series.
Any sequence obeying the Hecke recursion S(k+2) = a S(k+1) - p S(k), S 0 = 1, S 1 = a is EXACTLY
the inverse of 1 - aT + pT². -/
open PowerSeries

theorem mul_eq_one_of_rec (a p : ℤ) (S : ℕ → ℤ) (h0 : S 0 = 1) (h1 : S 1 = a)
    (hr : ∀ k, S (k + 2) = a * S (k + 1) - p * S k) :
    (1 - C a * X + C p * X ^ 2) * PowerSeries.mk S = 1 := by
  ext n
  rcases n with _ | _ | n
  · simp [sub_mul, add_mul, mul_assoc, h0]
  · simp only [sub_mul, add_mul, one_mul, mul_assoc, map_add, map_sub, coeff_C_mul, coeff_mk,
      coeff_succ_X_mul, coeff_X_pow_mul', coeff_one]
    simp [h0, h1]
  · simp only [sub_mul, add_mul, one_mul, mul_assoc, map_add, map_sub, coeff_C_mul, coeff_mk,
      coeff_succ_X_mul, coeff_X_pow_mul', coeff_one]
    simp [hr n]

theorem inv_eq_of_rec (a p : ℤ) (S : ℕ → ℤ) (h0 : S 0 = 1) (h1 : S 1 = a)
    (hr : ∀ k, S (k + 2) = a * S (k + 1) - p * S k) (u : (PowerSeries ℤ)ˣ)
    (hu : (u : PowerSeries ℤ) = 1 - C a * X + C p * X ^ 2) :
    PowerSeries.mk S = ((u⁻¹ : (PowerSeries ℤ)ˣ) : PowerSeries ℤ) := by
  have h := mul_eq_one_of_rec a p S h0 h1 hr
  rw [← hu] at h
  calc PowerSeries.mk S = ((u⁻¹ : (PowerSeries ℤ)ˣ) : PowerSeries ℤ) * (u * PowerSeries.mk S) := by
        rw [← mul_assoc, Units.inv_mul, one_mul]
    _ = _ := by rw [h, mul_one]

#print axioms mul_eq_one_of_rec
#print axioms inv_eq_of_rec
