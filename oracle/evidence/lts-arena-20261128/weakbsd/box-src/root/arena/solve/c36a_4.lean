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

theorem T36_moment (p : ℕ) [hp : Fact p.Prime] (hp2 : p ≠ 2) {ω : ZMod p} (hω3 : ω ^ 3 = 1)
    (hω1 : ω ≠ 1) : ∑ t : ZMod p, T36 p t ^ 2 = 2 * p * (p - 1) := by
  have hch : ringChar (ZMod p) ≠ 2 := by rw [ZMod.ringChar_zmod_n]; exact hp2
  set χ := quadraticChar (ZMod p) with hχ
  have step1 : ∀ t : ZMod p, T36 p t ^ 2
      = ∑ x : ZMod p, ∑ y : ZMod p, χ ((x ^ 3 + t) * (y ^ 3 + t)) := by
    intro t
    unfold T36
    rw [sq, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl (fun x _ => Finset.sum_congr rfl (fun y _ => ?_))
    rw [← map_mul]
  have inner : ∀ x y : ZMod p, ∑ t : ZMod p, χ ((x ^ 3 + t) * (y ^ 3 + t))
      = if x ^ 3 = y ^ 3 then (p : ℤ) - 1 else -1 := by
    intro x y
    split_ifs with h
    · rw [h]
      have hterm : ∀ t : ZMod p, χ ((y ^ 3 + t) * (y ^ 3 + t)) = 1 - if t = -y ^ 3 then 1 else 0 := by
        intro t
        by_cases ht : t = -y ^ 3
        · rw [if_pos ht, ht]; simp [hχ]
        · have hne : y ^ 3 + t ≠ 0 := by
            intro h'; apply ht; linear_combination h'
          rw [← sq, quadraticChar_sq_one' hne]; simp [ht]
      rw [Finset.sum_congr rfl (fun t _ => hterm t), Finset.sum_sub_distrib]
      simp [ZMod.card]
    · have hab : -x ^ 3 ≠ -y ^ 3 := by intro h'; apply h; linear_combination -h'
      rw [← sum_quadraticChar_two_roots hch hab]
      refine Finset.sum_congr rfl (fun t _ => ?_)
      congr 1; ring
  have hrow : ∀ x : ZMod p, ∑ y : ZMod p, (if x ^ 3 = y ^ 3 then (p : ℤ) - 1 else -1)
      = if x = 0 then 0 else 2 * (p : ℤ) := by
    intro x
    have e1 : ∑ y : ZMod p, (if x ^ 3 = y ^ 3 then (p : ℤ) - 1 else -1)
        = ((univ.filter fun y : ZMod p => x ^ 3 = y ^ 3).card : ℤ) * p - p := by
      rw [show (∑ y : ZMod p, if x ^ 3 = y ^ 3 then (p : ℤ) - 1 else -1)
          = ∑ y : ZMod p, ((if x ^ 3 = y ^ 3 then (p : ℤ) else 0) - 1) from
          Finset.sum_congr rfl (fun y _ => by split_ifs <;> ring)]
      rw [Finset.sum_sub_distrib, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      simp [ZMod.card]
    rw [e1]
    by_cases hx : x = 0
    · subst hx
      have : (univ.filter fun y : ZMod p => (0 : ZMod p) ^ 3 = y ^ 3) = {0} := by
        ext y
        simp only [mem_filter, mem_univ, true_and, mem_singleton]
        constructor
        · intro h
          exact (pow_eq_zero_iff (n := 3) (by norm_num)).mp (by rw [← h]; ring)
        · rintro rfl; rfl
      rw [if_pos rfl, this]; simp
    · rw [if_neg hx, (cube_roots p hω3 hω1 hx).2]; push_cast; ring
  rw [Finset.sum_congr rfl (fun t _ => step1 t), Finset.sum_comm]
  rw [Finset.sum_congr rfl (fun x _ => Finset.sum_comm)]
  rw [Finset.sum_congr rfl (fun x _ => Finset.sum_congr rfl (fun y _ => inner x y))]
  rw [Finset.sum_congr rfl (fun x _ => hrow x)]
  rw [Finset.sum_ite, Finset.sum_const_zero, zero_add, Finset.sum_const, nsmul_eq_mul]
  have hc : (Finset.univ.filter (fun x : ZMod p => ¬ x = 0)).card = p - 1 := by
    rw [Finset.filter_ne' Finset.univ 0, Finset.card_erase_of_mem (Finset.mem_univ _),
      Finset.card_univ, ZMod.card]
  rw [hc]
  have hp1 : 1 ≤ p := hp.out.one_le
  push_cast [Nat.cast_sub hp1]
  ring

theorem U36_sum (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) : ∑ s : ZMod p, T36 p (s ^ 2) = 0 := by
  rw [sum_sq_fiber p hp2 (T36 p)]
  simp only [add_mul, one_mul, Finset.sum_add_distrib, T36_chi_sum p hp2, T36_sum p hp2, add_zero]

theorem U36_sq_sum (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) {ω : ZMod p} (hω3 : ω ^ 3 = 1)
    (hω1 : ω ≠ 1) : ∑ s : ZMod p, T36 p (s ^ 2) ^ 2 = 2 * p * (p - 1) := by
  rw [sum_sq_fiber p hp2 (fun t => T36 p t ^ 2)]
  simp only [add_mul, one_mul, Finset.sum_add_distrib, T36_chi_sq p hp2, T36_moment p hp2 hω3 hω1,
    zero_add]

theorem card_affine_36 (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) :
    ((univ.filter (fun xy : ZMod p × ZMod p => xy.2 ^ 2 = xy.1 ^ 3 + 1)).card : ℤ)
      = p + T36 p 1 := by
  have hch : ringChar (ZMod p) ≠ 2 := by rw [ZMod.ringChar_zmod_n]; exact hp2
  have hfib : ∀ x : ZMod p, ((univ.filter (fun y : ZMod p => y ^ 2 = x ^ 3 + 1)).card : ℤ)
      = quadraticChar (ZMod p) (x ^ 3 + 1) + 1 := by
    intro x
    have h := quadraticChar_card_sqrts hch (x ^ 3 + 1)
    rw [← h]; congr 2; ext y; simp
  have hsplit : ((univ.filter (fun xy : ZMod p × ZMod p => xy.2 ^ 2 = xy.1 ^ 3 + 1)).card : ℤ)
      = ∑ x : ZMod p, ((univ.filter (fun y : ZMod p => y ^ 2 = x ^ 3 + 1)).card : ℤ) := by
    rw [Finset.card_filter, Fintype.sum_prod_type]
    push_cast
    refine Finset.sum_congr rfl (fun x _ => ?_)
    rw [Finset.card_filter]; push_cast; rfl
  rw [hsplit, Finset.sum_congr rfl (fun x _ => hfib x), Finset.sum_add_distrib]
  unfold T36
  simp [ZMod.card]; ring

theorem T36_one_even (p : ℕ) [hp : Fact p.Prime] (hp2 : p ≠ 2) {ω : ZMod p} (hω3 : ω ^ 3 = 1)
    (hω1 : ω ≠ 1) : T36 p 1 % 2 = 0 := by
  set χ := quadraticChar (ZMod p)
  have hterm : ∀ x : ZMod p, Even (χ (x ^ 3 + 1) + (if x ^ 3 + 1 = 0 then 1 else 0) - 1) := by
    intro x
    by_cases hz : x ^ 3 + 1 = 0
    · rw [hz, if_pos rfl]; simp [χ]
    · rw [if_neg hz]
      rcases quadraticChar_dichotomy hz with h | h <;> rw [h] <;> decide
  have hE : Even (∑ x : ZMod p, (χ (x ^ 3 + 1) + (if x ^ 3 + 1 = 0 then 1 else 0) - 1)) :=
    Finset.even_sum _ (fun x _ => hterm x)
  rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.sum_filter] at hE
  have hcnt : (univ.filter (fun x : ZMod p => x ^ 3 + 1 = 0)) = univ.filter (fun y : ZMod p => (-1 : ZMod p) ^ 3 = y ^ 3) := by
    apply Finset.filter_congr
    intro x _
    constructor
    · intro h; linear_combination -h
    · intro h; linear_combination -h
  rw [hcnt] at hE
  simp only [Finset.sum_const, nsmul_eq_mul, mul_one, Finset.card_univ, ZMod.card] at hE
  rw [(cube_roots p hω3 hω1 (neg_ne_zero.mpr one_ne_zero)).2] at hE
  have hodd : p % 2 = 1 := Nat.odd_iff.mp (hp.out.odd_of_ne_two hp2)
  have hT : T36 p 1 = ∑ x : ZMod p, χ (x ^ 3 + 1) := rfl
  rw [hT]
  rw [Int.even_iff] at hE
  push_cast at hE
  generalize ∑ x : ZMod p, χ (x ^ 3 + 1) = S at hE ⊢
  omega
