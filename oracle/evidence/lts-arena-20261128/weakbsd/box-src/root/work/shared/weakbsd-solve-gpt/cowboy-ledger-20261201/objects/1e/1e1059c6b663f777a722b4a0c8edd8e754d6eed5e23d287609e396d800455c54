import FormalConjectures.Millennium.BSD
/-! /solve step 18 (/thinkbigger): first moment of the Jacobsthal family, Σ_t Σ_x χ(x³ - t x) = 0 for every odd
prime p (warm-up for the second moment Σ_t S(t)² = 2p(p-1), which with S_twist gives Jacobsthal's
two-square identity (S(1)/2)² + (S(r)/2)² = p in general). -/
open Finset

#check @quadraticChar_sum_zero

theorem jacobsthal_first_moment (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) :
    ∑ t : ZMod p, ∑ x : ZMod p, quadraticChar (ZMod p) (x ^ 3 - t * x) = 0 := by
  have hch : ringChar (ZMod p) ≠ 2 := by rw [ZMod.ringChar_zmod_n]; exact hp2
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero (fun x _ => ?_)
  by_cases hx : x = 0
  · subst hx; simp
  · -- t ↦ x³ - t x is a bijection of F_p
    have hbij : ∑ t : ZMod p, quadraticChar (ZMod p) (x ^ 3 - t * x)
        = ∑ a : ZMod p, quadraticChar (ZMod p) a := by
      let e : ZMod p ≃ ZMod p :=
        { toFun := fun t => x ^ 3 - t * x
          invFun := fun a => (x ^ 3 - a) / x
          left_inv := fun t => by field_simp; ring
          right_inv := fun a => by field_simp; ring }
      exact Fintype.sum_equiv e _ _ (fun t => rfl)
    rw [hbij]
    exact quadraticChar_sum_zero hch
