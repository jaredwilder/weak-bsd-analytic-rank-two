import FormalConjectures.Millennium.BSD
/-! 8 ∣ #E32(F_p), rung 1: when χ(-1) = 1, the fibre sign χ(x³ - x) is invariant under x ↦ -x and x ↦ 1/x
(so constant on the orbits {±x, ±1/x}); and -2i is a square whenever i² = -1. -/

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

theorem fib_neg (hm : quadraticChar F (-1) = 1) (x : F) :
    quadraticChar F ((-x) ^ 3 - (-x)) = quadraticChar F (x ^ 3 - x) := by
  have : (-x) ^ 3 - (-x) = (-1) * (x ^ 3 - x) := by ring
  rw [this, map_mul, hm, one_mul]

theorem fib_inv (hm : quadraticChar F (-1) = 1) {x : F} (hx : x ≠ 0) :
    quadraticChar F (x⁻¹ ^ 3 - x⁻¹) = quadraticChar F (x ^ 3 - x) := by
  have : x⁻¹ ^ 3 - x⁻¹ = (-1) * (x⁻¹ ^ 2) ^ 2 * (x ^ 3 - x) := by field_simp; ring
  rw [this, map_mul, map_mul, hm, one_mul, quadraticChar_sq_one' (pow_ne_zero 2 (inv_ne_zero hx)), one_mul]

theorem neg_two_i_square {i : F} (hi : i ^ 2 = -1) : IsSquare (-2 * i) :=
  ⟨1 - i, by linear_combination (-1 : F) * hi⟩
