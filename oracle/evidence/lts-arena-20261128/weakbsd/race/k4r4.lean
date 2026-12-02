import Mathlib
/-! KBK process r2 (closes, not wrappers): the point-count bridge for the 32a class. Over ANY finite field,
y² = x³ + A x and y² = x³ + A u⁴ x have the same number of affine points (x,y) ↦ (u²x, u³y). With A = -1 and
u = 1 + i ((1+i)⁴ = -4) this is #(y²=x³+4x)(F_p) = #(y²=x³-x)(F_p) for p ≡ 1 mod 4 - the L-coefficient match
that closes 32a1 by transfer from the CLEAN E32 close. -/

theorem card_quartic_twist {K : Type*} [Field K] [Fintype K] [DecidableEq K] (A u : K) (hu : u ≠ 0) :
    (Finset.univ.filter (fun q : K × K => q.2 ^ 2 = q.1 ^ 3 + A * q.1)).card =
      (Finset.univ.filter (fun q : K × K => q.2 ^ 2 = q.1 ^ 3 + A * u ^ 4 * q.1)).card := by
  have hu2 : u ^ 2 ≠ 0 := pow_ne_zero _ hu
  have hu3 : u ^ 3 ≠ 0 := pow_ne_zero _ hu
  refine Finset.card_bij (fun q _ => (u ^ 2 * q.1, u ^ 3 * q.2)) ?_ ?_ ?_
  · intro q hq
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq ⊢
    linear_combination u ^ 6 * hq
  · intro a _ b _ h
    simp only [Prod.mk.injEq] at h
    exact Prod.ext (mul_left_cancel₀ hu2 h.1) (mul_left_cancel₀ hu3 h.2)
  · intro b hb
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb
    refine ⟨(b.1 / u ^ 2, b.2 / u ^ 3), ?_, ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      simp only [div_pow]
      field_simp
      linear_combination hb
    · ext
      · simp only; field_simp
      · simp only; field_simp

/-- (1+i)⁴ = -4 in any commutative ring with i² = -1. -/
theorem one_add_i_pow_four {R : Type*} [CommRing R] (i : R) (hi : i ^ 2 = -1) : (1 + i) ^ 4 = -4 := by
  linear_combination (i ^ 2 + 4 * i + 5) * hi


open Finset in
/-- affine count of y² = x³ + A x as a character sum (p odd). -/
theorem cnt_Ax (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) (A : ZMod p) :
    ((univ.filter fun q : ZMod p × ZMod p => q.2 ^ 2 = q.1 ^ 3 + A * q.1).card : ℤ) =
      ∑ x : ZMod p, (quadraticChar (ZMod p) (x ^ 3 + A * x) + 1) := by
  have hF : ringChar (ZMod p) ≠ 2 := by rw [ZMod.ringChar_zmod_n]; exact hp2
  rw [card_filter, Fintype.sum_prod_type]
  push_cast
  refine sum_congr rfl fun x _ => ?_
  rw [← quadraticChar_card_sqrts hF (x ^ 3 + A * x), Set.toFinset_setOf]
  push_cast [card_filter]
  rfl

open Finset in
/-- p ≡ 3 mod 4: the character sum of x³ + A x vanishes for EVERY A (x ↦ -x, χ(-1) = -1). -/
theorem sum_chi_Ax_three (p : ℕ) [Fact p.Prime] (hp : p % 4 = 3) (A : ZMod p) :
    ∑ x : ZMod p, quadraticChar (ZMod p) (x ^ 3 + A * x) = 0 := by
  have hp2 : p ≠ 2 := by omega
  have hF : ringChar (ZMod p) ≠ 2 := by rw [ZMod.ringChar_zmod_n]; exact hp2
  have hneg : quadraticChar (ZMod p) (-1) = -1 := by
    rw [quadraticChar_neg_one hF, ZMod.card]
    exact ZMod.χ₄_nat_three_mod_four hp
  have h := Equiv.sum_comp (Equiv.neg (ZMod p)) (fun x => quadraticChar (ZMod p) (x ^ 3 + A * x))
  simp only [Equiv.neg_apply] at h
  have hx : ∀ x : ZMod p, quadraticChar (ZMod p) ((-x) ^ 3 + A * (-x)) =
      -quadraticChar (ZMod p) (x ^ 3 + A * x) := fun x => by
    rw [show (-x) ^ 3 + A * (-x) = (-1) * (x ^ 3 + A * x) by ring, map_mul, hneg, neg_one_mul]
  rw [Finset.sum_congr rfl (fun x _ => hx x), Finset.sum_neg_distrib] at h
  linarith

open Finset in
/-- GENERAL count equality for y² = x³ + A x vs y² = x³ + B x over F_p (p odd): either p ≡ 3 mod 4, or B = A u⁴. -/
theorem card_Ax_eq (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) (A B : ZMod p)
    (hAB : p % 4 = 3 ∨ ∃ u : ZMod p, u ≠ 0 ∧ B = A * u ^ 4) :
    (univ.filter fun q : ZMod p × ZMod p => q.2 ^ 2 = q.1 ^ 3 + A * q.1).card =
      (univ.filter fun q : ZMod p × ZMod p => q.2 ^ 2 = q.1 ^ 3 + B * q.1).card := by
  rcases hAB with h3 | ⟨u, hu, rfl⟩
  · have e : ((univ.filter fun q : ZMod p × ZMod p => q.2 ^ 2 = q.1 ^ 3 + A * q.1).card : ℤ) =
        (univ.filter fun q : ZMod p × ZMod p => q.2 ^ 2 = q.1 ^ 3 + B * q.1).card := by
      rw [cnt_Ax p hp2, cnt_Ax p hp2, sum_add_distrib, sum_add_distrib, sum_chi_Ax_three p h3,
        sum_chi_Ax_three p h3]
    exact_mod_cast e
  · exact card_quartic_twist A u hu

/-- 32a1 (y² = x³ + 4x) and 32a (y² = x³ - x) have the same affine count mod EVERY odd prime. -/
theorem card_32a1_eq_32a (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) :
    (Finset.univ.filter fun q : ZMod p × ZMod p => q.2 ^ 2 = q.1 ^ 3 + (-1) * q.1).card =
      (Finset.univ.filter fun q : ZMod p × ZMod p => q.2 ^ 2 = q.1 ^ 3 + 4 * q.1).card := by
  apply card_Ax_eq p hp2
  by_cases h3 : p % 4 = 3
  · exact Or.inl h3
  · right
    obtain ⟨i, hi⟩ := ZMod.exists_sq_eq_neg_one_iff.2 h3
    refine ⟨1 + i, ?_, ?_⟩
    · intro h0
      have : i = -1 := by linear_combination h0
      rw [this] at hi
      have h2 : (2 : ZMod p) = 0 := by linear_combination (-1) * hi
      have : (2 : ZMod p) ≠ 0 := by
        intro h
        have := (CharP.cast_eq_zero_iff (ZMod p) p 2).1 (by exact_mod_cast h)
        exact hp2 ((Nat.prime_dvd_prime_iff_eq (Fact.out) Nat.prime_two).1 this)
      exact this h2
    · have hi' : i ^ 2 = -1 := by rw [sq]; exact hi.symm
      linear_combination one_add_i_pow_four i hi'

#print axioms card_32a1_eq_32a
