import Mathlib
/-! KBK process r10: the 2-ISOGENY CHARACTER-SUM IDENTITY (unlocks every 2-isogenous transfer, e.g. 32a3/32a4).
Over F_p (p odd), for b ≠ 0:  Σ_x χ(x(x²+ax+b)) = Σ_X χ(X(X²-2aX+a²-4b)).
Proof: group x ≠ 0 by X = x + a + b/x; the fiber over X has 1 + χ((a-X)²-4b) points; χ(x(x²+ax+b)) = χ(X). -/

open Finset

theorem two_isog_charsum (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) (a b : ZMod p) (hb : b ≠ 0) :
    ∑ x : ZMod p, quadraticChar (ZMod p) (x * (x ^ 2 + a * x + b)) =
      ∑ X : ZMod p, quadraticChar (ZMod p) (X * (X ^ 2 - 2 * a * X + a ^ 2 - 4 * b)) := by
  have hF : ringChar (ZMod p) ≠ 2 := by rw [ZMod.ringChar_zmod_n]; exact hp2
  have h2 : (2 : ZMod p) ≠ 0 := by
    intro h
    have := (CharP.cast_eq_zero_iff (ZMod p) p 2).1 (by exact_mod_cast h)
    exact hp2 ((Nat.prime_dvd_prime_iff_eq (Fact.out) Nat.prime_two).1 this)
  set χ := quadraticChar (ZMod p) with hχ
  set T : ZMod p → ZMod p := fun x => x + a + b * x⁻¹ with hT
  set S := univ.filter (fun x : ZMod p => x ≠ 0) with hS
  -- step A: LHS = Σ_{x ≠ 0} χ (T x)
  have hA : ∑ x : ZMod p, χ (x * (x ^ 2 + a * x + b)) = ∑ x ∈ S, χ (T x) := by
    rw [hS, sum_filter]
    refine sum_congr rfl fun x _ => ?_
    by_cases hx : x = 0
    · simp [hx, hχ]
    · rw [if_pos hx]
      have e : x * (x ^ 2 + a * x + b) = x ^ 2 * T x := by
        simp only [hT]; first | (field_simp; ring) | field_simp
      rw [e, map_mul, quadraticChar_sq_one' hx, one_mul]
  -- step C: fiber counts
  have hcount : ∀ X : ZMod p, ((S.filter fun x => T x = X).card : ℤ) = χ ((a - X) ^ 2 - 4 * b) + 1 := by
    intro X
    rw [← quadraticChar_card_sqrts hF ((a - X) ^ 2 - 4 * b), Set.toFinset_setOf]
    congr 1
    refine card_bij (fun x _ => 2 * x + (a - X)) ?_ ?_ ?_
    · intro x hx
      simp only [hS, mem_filter, mem_univ, true_and, hT] at hx ⊢
      obtain ⟨hx0, hxX⟩ := hx
      have : x ^ 2 + (a - X) * x + b = 0 := by
        have := congrArg (· * x) hxX
        field_simp at this
        linear_combination this
      linear_combination 4 * this
    · intro x _ y _ h
      have : 2 * (x - y) = 0 := by linear_combination h
      rcases mul_eq_zero.1 this with h' | h'
      · exact absurd h' h2
      · linear_combination h'
    · intro s hs
      simp only [mem_filter, mem_univ, true_and] at hs
      set x := (s - (a - X)) / 2 with hxdef
      have h2x : 2 * x = s - (a - X) := by rw [hxdef]; field_simp
      have h4 : (4 : ZMod p) ≠ 0 := by
        have := mul_ne_zero h2 h2; norm_num at this; exact this
      have hq : x ^ 2 + (a - X) * x + b = 0 := by
        have h4q : 4 * (x ^ 2 + (a - X) * x + b) = 0 := by
          linear_combination (2 * x + (s - (a - X)) + 2 * (a - X)) * h2x + hs
        exact (mul_eq_zero.1 h4q).resolve_left h4
      have hx0 : x ≠ 0 := by
        intro h0
        rw [h0] at hq
        exact hb (by linear_combination hq)
      refine ⟨x, ?_, ?_⟩
      · simp only [hS, mem_filter, mem_univ, true_and, hT]
        refine ⟨hx0, ?_⟩
        have hb' : b = -(x ^ 2) - (a - X) * x := by linear_combination hq
        rw [hb']
        field_simp
        ring
      · linear_combination h2x
  -- step D: assemble
  rw [hA, ← sum_fiberwise S T (fun x => χ (T x))]
  have hfib : ∀ X : ZMod p, ∑ x ∈ S.filter (fun x => T x = X), χ (T x) =
      (χ ((a - X) ^ 2 - 4 * b) + 1) * χ X := by
    intro X
    rw [sum_congr rfl (fun x hx => by rw [(mem_filter.1 hx).2]), sum_const, nsmul_eq_mul, hcount X]
  rw [sum_congr rfl (fun X _ => hfib X)]
  simp only [add_mul, one_mul, sum_add_distrib]
  rw [quadraticChar_sum_zero hF, add_zero]
  refine sum_congr rfl fun X _ => ?_
  rw [← map_mul]
  congr 1
  ring


open Finset in
/-- x³ - 16x and x³ - x have the same character sum (X = 4t, χ(64) = 1). -/
theorem sum_chi_16 (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) :
    ∑ X : ZMod p, quadraticChar (ZMod p) (X * (X ^ 2 - 16)) =
      ∑ t : ZMod p, quadraticChar (ZMod p) (t * (t ^ 2 - 1)) := by
  have h2 : (2 : ZMod p) ≠ 0 := by
    intro h
    have := (CharP.cast_eq_zero_iff (ZMod p) p 2).1 (by exact_mod_cast h)
    exact hp2 ((Nat.prime_dvd_prime_iff_eq (Fact.out) Nat.prime_two).1 this)
  have h4 : (4 : ZMod p) ≠ 0 := by have := mul_ne_zero h2 h2; norm_num at this; exact this
  have h8 : (8 : ZMod p) ≠ 0 := by have := mul_ne_zero h4 h2; norm_num at this; exact this
  rw [← Equiv.sum_comp (Equiv.mulLeft₀ (4 : ZMod p) h4)]
  refine sum_congr rfl fun t _ => ?_
  show quadraticChar (ZMod p) (4 * t * ((4 * t) ^ 2 - 16)) = _
  rw [show 4 * t * ((4 * t) ^ 2 - 16) = 8 ^ 2 * (t * (t ^ 2 - 1)) by ring, map_mul,
    quadraticChar_sq_one' h8, one_mul]

open Finset in
/-- 32a4 (y² = x³ - 11x + 14) and 32a3 (y² = x³ - 11x - 14) have 32a's character sum, for every odd p. -/
theorem sum_chi_32a34 (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) (e : ZMod p) (he : e = 1 ∨ e = -1) :
    ∑ x : ZMod p, quadraticChar (ZMod p) (x ^ 3 + (-11) * x + 14 * e) =
      ∑ t : ZMod p, quadraticChar (ZMod p) (t * (t ^ 2 - 1)) := by
  have he2 : e ^ 2 = 1 := by rcases he with rfl | rfl <;> ring
  -- shift x = y + 2e: x³ - 11x + 14e = y(y² + 6e y + 1)
  rw [← Equiv.sum_comp (Equiv.addRight (2 * e))]
  have s1 : ∀ y : ZMod p, (y + 2 * e) ^ 3 + (-11) * (y + 2 * e) + 14 * e = y * (y ^ 2 + 6 * e * y + 1) := by
    intro y; rcases he with rfl | rfl <;> ring
  simp only [Equiv.coe_addRight, s1]
  rw [two_isog_charsum p hp2 (6 * e) 1 one_ne_zero]
  -- X(X² - 12eX + 32) with X = Z + 4e: Z(Z² - 16)
  rw [← Equiv.sum_comp (Equiv.addRight (4 * e))]
  have s2 : ∀ Z : ZMod p, (Z + 4 * e) * ((Z + 4 * e) ^ 2 - 2 * (6 * e) * (Z + 4 * e) + (6 * e) ^ 2 - 4 * 1) =
      Z * (Z ^ 2 - 16) := by
    intro Z; rcases he with rfl | rfl <;> ring
  simp only [Equiv.coe_addRight, s2]
  exact sum_chi_16 p hp2

#print axioms sum_chi_32a34
