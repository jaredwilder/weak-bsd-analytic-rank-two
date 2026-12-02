import FormalConjectures.WeakBSDPriv.E32Close
open Finset

noncomputable def T36 (p : ℕ) [Fact p.Prime] (t : ZMod p) : ℤ :=
  ∑ x : ZMod p, quadraticChar (ZMod p) (x ^ 3 + t)

theorem T36_twist3 (p : ℕ) [Fact p.Prime] (t u : ZMod p) (hu : u ≠ 0) :
    T36 p (u ^ 3 * t) = quadraticChar (ZMod p) u * T36 p t := by
  unfold T36
  have hre : ∑ x : ZMod p, quadraticChar (ZMod p) (x ^ 3 + u ^ 3 * t)
      = ∑ y : ZMod p, quadraticChar (ZMod p) ((u * y) ^ 3 + u ^ 3 * t) :=
    (Fintype.sum_equiv (Equiv.mulLeft₀ u hu) _ _ (fun y => rfl)).symm
  rw [hre, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun y _ => ?_)
  have e : (u * y) ^ 3 + u ^ 3 * t = u ^ 2 * (u * (y ^ 3 + t)) := by ring
  rw [e, map_mul, map_mul, map_pow, quadraticChar_sq_one hu, one_mul]

theorem T36_twist6 (p : ℕ) [Fact p.Prime] (t u : ZMod p) (hu : u ≠ 0) :
    T36 p (u ^ 6 * t) = T36 p t := by
  have := T36_twist3 p t (u ^ 2) (pow_ne_zero 2 hu)
  rw [← pow_mul] at this
  rw [this, map_pow, quadraticChar_sq_one hu, one_mul]

theorem T36_zero (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) : T36 p 0 = 0 := by
  have hch : ringChar (ZMod p) ≠ 2 := by rw [ZMod.ringChar_zmod_n]; exact hp2
  unfold T36
  have : ∀ x : ZMod p, quadraticChar (ZMod p) (x ^ 3 + 0) = quadraticChar (ZMod p) x := by
    intro x
    rw [add_zero, map_pow]
    by_cases hx : x = 0
    · simp [hx]
    · rcases quadraticChar_dichotomy hx with h | h <;> rw [h] <;> norm_num
  rw [Finset.sum_congr rfl (fun x _ => this x), quadraticChar_sum_zero hch]

theorem T36_sum (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) : ∑ t : ZMod p, T36 p t = 0 := by
  have hch : ringChar (ZMod p) ≠ 2 := by rw [ZMod.ringChar_zmod_n]; exact hp2
  unfold T36
  rw [Finset.sum_comm]
  apply Finset.sum_eq_zero
  intro x _
  rw [← quadraticChar_sum_zero hch]
  exact Fintype.sum_equiv (Equiv.addLeft (x ^ 3)) _ _ (fun t => rfl)

theorem T36_chi_sum (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) :
    ∑ t : ZMod p, quadraticChar (ZMod p) t * T36 p t = 0 := by
  have hch : ringChar (ZMod p) ≠ 2 := by rw [ZMod.ringChar_zmod_n]; exact hp2
  unfold T36
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  have h : ∀ x : ZMod p, ∑ t : ZMod p, quadraticChar (ZMod p) t * quadraticChar (ZMod p) (x ^ 3 + t)
      = (if x = 0 then (p : ℤ) else 0) - 1 := by
    intro x
    by_cases hx : x = 0
    · subst hx
      have hterm : ∀ t : ZMod p, quadraticChar (ZMod p) t * quadraticChar (ZMod p) ((0 : ZMod p) ^ 3 + t)
          = 1 - if t = 0 then 1 else 0 := by
        intro t
        by_cases ht : t = 0
        · simp [ht]
        · rw [← map_mul, show t * ((0 : ZMod p) ^ 3 + t) = t ^ 2 by ring, quadraticChar_sq_one' ht]
          simp [ht]
      rw [Finset.sum_congr rfl (fun t _ => hterm t), Finset.sum_sub_distrib]
      simp [ZMod.card]
    · have hc : -x ^ 3 ≠ 0 := neg_ne_zero.mpr (pow_ne_zero 3 hx)
      rw [if_neg hx, zero_sub, ← sum_quadraticChar_mul_shift hch hc]
      refine Finset.sum_congr rfl (fun t _ => ?_)
      rw [← map_mul]; congr 1; ring
  rw [Finset.sum_congr rfl (fun x _ => h x), Finset.sum_sub_distrib]
  simp [ZMod.card]

theorem T36_chi_sq (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) :
    ∑ t : ZMod p, quadraticChar (ZMod p) t * T36 p t ^ 2 = 0 := by
  have hch : ringChar (ZMod p) ≠ 2 := by rw [ZMod.ringChar_zmod_n]; exact hp2
  obtain ⟨r, hr⟩ := quadraticChar_exists_neg_one hch
  have hr0 : r ≠ 0 := by intro h; rw [h, quadraticChar_zero] at hr; norm_num at hr
  have hS : ∑ t : ZMod p, quadraticChar (ZMod p) t * T36 p t ^ 2
      = ∑ t : ZMod p, quadraticChar (ZMod p) (r ^ 3 * t) * T36 p (r ^ 3 * t) ^ 2 :=
    (Fintype.sum_equiv (Equiv.mulLeft₀ (r ^ 3) (pow_ne_zero 3 hr0)) _ _ (fun t => rfl)).symm
  have hT : ∀ t : ZMod p, quadraticChar (ZMod p) (r ^ 3 * t) * T36 p (r ^ 3 * t) ^ 2
      = -(quadraticChar (ZMod p) t * T36 p t ^ 2) := by
    intro t
    rw [T36_twist3 p t r hr0, map_mul, map_pow, hr]; ring
  rw [Finset.sum_congr rfl (fun t _ => hT t), Finset.sum_neg_distrib] at hS
  linarith

theorem cube_roots (p : ℕ) [Fact p.Prime] {ω : ZMod p} (hω3 : ω ^ 3 = 1) (hω1 : ω ≠ 1)
    {x : ZMod p} (hx : x ≠ 0) :
    (univ.filter (fun y : ZMod p => x ^ 3 = y ^ 3)) = {x, ω * x, ω ^ 2 * x} ∧
    (univ.filter (fun y : ZMod p => x ^ 3 = y ^ 3)).card = 3 := by
  have hsum : ω ^ 2 + ω + 1 = 0 := by
    have : (ω - 1) * (ω ^ 2 + ω + 1) = 0 := by linear_combination hω3
    rcases mul_eq_zero.mp this with h | h
    · exact absurd (sub_eq_zero.mp h) hω1
    · exact h
  have hω0 : ω ≠ 0 := by rintro rfl; norm_num at hω3
  have hset : (univ.filter (fun y : ZMod p => x ^ 3 = y ^ 3)) = {x, ω * x, ω ^ 2 * x} := by
    ext y
    simp only [mem_filter, mem_univ, true_and, mem_insert, mem_singleton]
    constructor
    · intro h
      have : (y - x) * (y - ω * x) * (y - ω ^ 2 * x) = 0 := by
        linear_combination (-1 : ZMod p) * h + (x ^ 2 * y - x * y ^ 2) * hsum + (x ^ 2 * y - x ^ 3) * hω3
      rcases mul_eq_zero.mp this with h1 | h1
      · rcases mul_eq_zero.mp h1 with h2 | h2
        · exact Or.inl (sub_eq_zero.mp h2)
        · exact Or.inr (Or.inl (sub_eq_zero.mp h2))
      · exact Or.inr (Or.inr (sub_eq_zero.mp h1))
    · rintro (rfl | rfl | rfl)
      · rfl
      · rw [mul_pow, hω3, one_mul]
      · rw [mul_pow, ← pow_mul, show 2 * 3 = 3 * 2 by rfl, pow_mul, hω3, one_pow, one_mul]
  refine ⟨hset, ?_⟩
  rw [hset]
  have h12 : ω ^ 2 ≠ 1 := by
    intro h
    apply hω1
    have : ω = ω ^ 3 := by rw [show ω ^ 3 = ω ^ 2 * ω by ring, h, one_mul]
    rw [this, hω3]
  have hω2 : ω ≠ ω ^ 2 := by
    intro h; apply hω1
    have : ω * (ω - 1) = 0 := by linear_combination -h
    rcases mul_eq_zero.mp this with h' | h'
    · exact absurd h' hω0
    · exact sub_eq_zero.mp h'
  rw [card_insert_of_notMem, card_insert_of_notMem, card_singleton]
  · simp only [mem_singleton]
    intro h; exact hω2 (mul_right_cancel₀ hx h)
  · simp only [mem_insert, mem_singleton, not_or]
    constructor
    · intro h; exact hω1 (mul_right_cancel₀ hx (by rw [one_mul]; exact h.symm))
    · intro h; exact h12 (mul_right_cancel₀ hx (by rw [one_mul]; exact h.symm))
