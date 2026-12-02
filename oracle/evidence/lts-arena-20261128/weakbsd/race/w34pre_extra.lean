
/-- shift bound for a₄ = c: v(x³ + c x) ≤ 1 with v c ≤ 1 forces v x ≤ 1. -/
theorem val_le_one_of_cube_addc {K Γ₀ : Type*} [Field K] [LinearOrderedCommGroupWithZero Γ₀]
    (v : Valuation K Γ₀) {c : K} (hc : v c ≤ 1) {x : K} (h : v (x ^ 3 + c * x) ≤ 1) : v x ≤ 1 := by
  by_contra hx
  push_neg at hx
  have h13 : v x ^ 1 < v x ^ 3 := pow_lt_pow_right₀ hx (by norm_num)
  rw [pow_one] at h13
  have hlt : v (c * x) < v (x ^ 3) := by
    rw [map_mul, map_pow]
    calc v c * v x ≤ 1 * v x := mul_le_mul' hc le_rfl
      _ = v x := one_mul _
      _ < v x ^ 3 := h13
  have heq : v (x ^ 3 + c * x) = v (x ^ 3) := Valuation.map_add_eq_of_lt_left v hlt
  rw [heq, map_pow] at h
  exact absurd (lt_of_lt_of_le (lt_trans hx h13) h) (lt_irrefl 1)

open Finset in
theorem cnt_f (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) (f : ZMod p → ZMod p) :
    ((univ.filter fun q : ZMod p × ZMod p => q.2 ^ 2 = f q.1).card : ℤ) =
      ∑ x : ZMod p, (quadraticChar (ZMod p) (f x) + 1) := by
  have hF : ringChar (ZMod p) ≠ 2 := by rw [ZMod.ringChar_zmod_n]; exact hp2
  rw [card_filter, Fintype.sum_prod_type]
  push_cast
  refine sum_congr rfl fun x _ => ?_
  rw [← quadraticChar_card_sqrts hF (f x), Set.toFinset_setOf]
  push_cast [card_filter]
  rfl
