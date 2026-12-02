import FormalConjectures.Millennium.BSD
/-! /solve step 19 (/kbk rapid r1): the inner lemma of the Jacobsthal second moment:
Σ_t χ((a - t)(b - t)) = -1 for a ≠ b (any finite field of odd characteristic). -/
open Finset

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

/-- s ↦ 1 - c·s⁻¹ is a bijection of F (with Lean's 0⁻¹ = 0, 0 ↦ 1). -/
def shiftInvEquiv (c : F) (hc : c ≠ 0) : F ≃ F where
  toFun s := 1 - c * s⁻¹
  invFun v := c * (1 - v)⁻¹
  left_inv s := by
    by_cases hs : s = 0
    · simp [hs]
    · simp only [sub_sub_cancel, mul_inv, inv_inv]; field_simp
  right_inv v := by
    by_cases hv : v = 1
    · simp [hv]
    · have h1 : (1 - v) ≠ 0 := sub_ne_zero.mpr (Ne.symm hv)
      simp only [mul_inv, inv_inv]; field_simp; ring

theorem sum_quadraticChar_mul_shift (hF : ringChar F ≠ 2) {c : F} (hc : c ≠ 0) :
    ∑ s : F, quadraticChar F (s * (s - c)) = -1 := by
  have hterm : ∀ s : F, quadraticChar F (s * (s - c))
      = quadraticChar F (1 - c * s⁻¹) - if s = 0 then 1 else 0 := by
    intro s
    by_cases hs : s = 0
    · simp [hs]
    · have e : s * (s - c) = s ^ 2 * (1 - c * s⁻¹) := by field_simp
      rw [e, map_mul, map_pow, quadraticChar_sq_one hs, one_mul]; simp [hs]
  have hsum : ∑ x : F, quadraticChar F (1 - c * x⁻¹) = ∑ v : F, quadraticChar F v :=
    Fintype.sum_equiv (shiftInvEquiv c hc) _ _ (fun s => rfl)
  rw [Finset.sum_congr rfl (fun s _ => hterm s), Finset.sum_sub_distrib, hsum,
    quadraticChar_sum_zero hF]
  simp

theorem sum_quadraticChar_two_roots (hF : ringChar F ≠ 2) {a b : F} (hab : a ≠ b) :
    ∑ t : F, quadraticChar F ((a - t) * (b - t)) = -1 := by
  have hc : b - a ≠ 0 := sub_ne_zero.mpr (Ne.symm hab)
  rw [← sum_quadraticChar_mul_shift hF hc]
  exact (Fintype.sum_equiv (Equiv.addLeft a) _ _ (fun s => by
    simp only [Equiv.coe_addLeft]; congr 1; ring)).symm

/-! /solve step 20 (/thinkbigger): Jacobsthal SECOND MOMENT for y² = x³ - t x over F_p:
Σ_t S(t)² = p (p - 1) (1 + χ(-1))  - i.e. 2p(p-1) for p ≡ 1 mod 4. With S_twist (s23) this is the two-square
identity (S(1)/2)² + (S(r)/2)² = p. -/

lemma inner_t_sum (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) (x y : ZMod p) :
    ∑ t : ZMod p, quadraticChar (ZMod p) ((x ^ 2 - t) * (y ^ 2 - t))
      = if x ^ 2 = y ^ 2 then (p : ℤ) - 1 else -1 := by
  have hch : ringChar (ZMod p) ≠ 2 := by rw [ZMod.ringChar_zmod_n]; exact hp2
  split_ifs with h
  · rw [h]
    have hterm : ∀ t : ZMod p, quadraticChar (ZMod p) ((y ^ 2 - t) * (y ^ 2 - t))
        = 1 - if t = y ^ 2 then 1 else 0 := by
      intro t
      by_cases ht : t = y ^ 2
      · simp [ht]
      · rw [← sq, quadraticChar_sq_one' (sub_ne_zero.mpr (Ne.symm ht))]; simp [ht]
    rw [Finset.sum_congr rfl (fun t _ => hterm t), Finset.sum_sub_distrib]
    simp [ZMod.card]
  · exact sum_quadraticChar_two_roots hch h

lemma diag_sum (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) (x : ZMod p) :
    ∑ y : ZMod p, (if x ^ 2 = y ^ 2 then quadraticChar (ZMod p) x * quadraticChar (ZMod p) y else 0)
      = if x = 0 then 0 else 1 + quadraticChar (ZMod p) (-1) := by
  have hch : ringChar (ZMod p) ≠ 2 := by rw [ZMod.ringChar_zmod_n]; exact hp2
  by_cases hx : x = 0
  · subst hx; simp
  · rw [if_neg hx, ← Finset.sum_filter]
    have hfil : (Finset.univ.filter (fun y : ZMod p => x ^ 2 = y ^ 2)) = {x, -x} := by
      ext y; simp [eq_comm (a := x ^ 2), sq_eq_sq_iff_eq_or_eq_neg]
    have hne : x ≠ -x := by
      intro h; apply hx
      have : (2 : ZMod p) * x = 0 := by linear_combination h
      rcases mul_eq_zero.mp this with h2 | h2
      · exact absurd h2 (Ring.two_ne_zero hch)
      · exact h2
    rw [hfil, Finset.sum_pair hne, ← map_mul, ← map_mul, show x * x = x ^ 2 by ring,
      show x * -x = (-1) * x ^ 2 by ring, map_mul, quadraticChar_sq_one' hx, mul_one]

theorem jacobsthal_second_moment (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) :
    ∑ t : ZMod p, (∑ x : ZMod p, quadraticChar (ZMod p) (x ^ 3 - t * x)) ^ 2
      = (p : ℤ) * (p - 1) * (1 + quadraticChar (ZMod p) (-1)) := by
  have hch : ringChar (ZMod p) ≠ 2 := by rw [ZMod.ringChar_zmod_n]; exact hp2
  set χ := quadraticChar (ZMod p) with hχ
  have step1 : ∀ t : ZMod p, (∑ x : ZMod p, χ (x ^ 3 - t * x)) ^ 2
      = ∑ x : ZMod p, ∑ y : ZMod p, χ x * χ y * χ ((x ^ 2 - t) * (y ^ 2 - t)) := by
    intro t
    rw [sq, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl (fun x _ => Finset.sum_congr rfl (fun y _ => ?_))
    rw [← map_mul, ← map_mul, ← map_mul]; congr 1; ring
  rw [Finset.sum_congr rfl (fun t _ => step1 t), Finset.sum_comm]
  have step2 : ∀ x : ZMod p, ∑ t : ZMod p, ∑ y : ZMod p, χ x * χ y * χ ((x ^ 2 - t) * (y ^ 2 - t))
      = ∑ y : ZMod p, χ x * χ y * (if x ^ 2 = y ^ 2 then (p : ℤ) - 1 else -1) := by
    intro x
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun y _ => ?_)
    rw [← Finset.mul_sum, inner_t_sum p hp2 x y]
  rw [Finset.sum_congr rfl (fun x _ => step2 x)]
  have step3 : ∀ x : ZMod p, ∑ y : ZMod p, χ x * χ y * (if x ^ 2 = y ^ 2 then (p : ℤ) - 1 else -1)
      = (p : ℤ) * (∑ y : ZMod p, (if x ^ 2 = y ^ 2 then χ x * χ y else 0)) - χ x * ∑ y : ZMod p, χ y := by
    intro x
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl (fun y _ => ?_)
    split_ifs <;> ring
  rw [Finset.sum_congr rfl (fun x _ => step3 x), Finset.sum_sub_distrib, ← Finset.mul_sum,
    quadraticChar_sum_zero hch]
  simp only [mul_zero, Finset.sum_const_zero, sub_zero]
  rw [Finset.sum_congr rfl (fun x _ => diag_sum p hp2 x)]
  rw [Finset.sum_ite, Finset.sum_const_zero, zero_add, Finset.sum_const, nsmul_eq_mul]
  have hc : (Finset.univ.filter (fun x : ZMod p => ¬ x = 0)).card = p - 1 := by
    rw [Finset.filter_ne' Finset.univ 0, Finset.card_erase_of_mem (Finset.mem_univ _),
      Finset.card_univ, ZMod.card]
  rw [hc]
  have hp1 : 1 ≤ p := (Fact.out : p.Prime).one_le
  push_cast [Nat.cast_sub hp1]
  ring
