import FormalConjectures.Millennium.BSD
/-! /solve#2 step 1 (/impossible): close shot + rung toward 8 ∣ #E32(F_p): the special points ±i contribute
fibre sign +1, and the fibre sign is invariant under the composite x ↦ -1/x. -/

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

theorem fib_at_i (hF : ringChar F ≠ 2) {i : F} (hi : i ^ 2 = -1) :
    quadraticChar F (i ^ 3 - i) = 1 := by
  have e : i ^ 3 - i = (1 - i) ^ 2 := by linear_combination (i - 1) * hi
  have h2 : (1 - i) ≠ 0 := by
    intro h
    have h1 : i = 1 := by linear_combination -h
    rw [h1] at hi
    have : (2 : F) = 0 := by linear_combination hi
    exact Ring.two_ne_zero hF this
  rw [e, quadraticChar_sq_one' h2]

theorem fib_neg_inv (hm : quadraticChar F (-1) = 1) {x : F} (hx : x ≠ 0) :
    quadraticChar F ((-x⁻¹) ^ 3 - (-x⁻¹)) = quadraticChar F (x ^ 3 - x) := by
  have : (-x⁻¹) ^ 3 - (-x⁻¹) = (x⁻¹ ^ 2) ^ 2 * (x ^ 3 - x) := by field_simp; ring
  rw [this, map_mul, quadraticChar_sq_one' (pow_ne_zero 2 (inv_ne_zero hx)), one_mul]

