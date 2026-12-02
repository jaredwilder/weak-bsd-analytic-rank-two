
/-! /solve step 21 (/winner): JACOBSTHAL'S TWO-SQUARE IDENTITY for y² = x³ - x, every prime p ≡ 1 mod 4:
S(1)² + S(r)² = 4p for any non-residue r  (so (S(1)/2)² + (S(r)/2)² = p and |a_p(E32)| = |S(1)| = 2|a|). -/

lemma sum_sq_fiber (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) (f : ZMod p → ℤ) :
    ∑ u : ZMod p, f (u ^ 2) = ∑ t : ZMod p, (quadraticChar (ZMod p) t + 1) * f t := by
  have hch : ringChar (ZMod p) ≠ 2 := by rw [ZMod.ringChar_zmod_n]; exact hp2
  rw [← Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.univ) (g := fun u : ZMod p => u ^ 2)
    (fun _ _ => Finset.mem_univ _)]
  refine Finset.sum_congr rfl (fun t _ => ?_)
  rw [Finset.sum_congr rfl (fun u hu => by rw [(Finset.mem_filter.mp hu).2]), Finset.sum_const,
    nsmul_eq_mul]
  congr 1
  have h := quadraticChar_card_sqrts hch t
  rw [← h]; congr 2; ext y; simp

lemma S_zero (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) : S p 0 = 0 := by
  have hch : ringChar (ZMod p) ≠ 2 := by rw [ZMod.ringChar_zmod_n]; exact hp2
  unfold S
  have : ∀ x : ZMod p, quadraticChar (ZMod p) (x ^ 3 - 0 * x) = quadraticChar (ZMod p) x := by
    intro x
    rw [zero_mul, sub_zero, map_pow]
    by_cases hx : x = 0
    · simp [hx]
    · rcases quadraticChar_dichotomy hx with h | h <;> rw [h] <;> norm_num
  rw [Finset.sum_congr rfl (fun x _ => this x), quadraticChar_sum_zero hch]

theorem jacobsthal_two_squares (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2)
    (hp4 : quadraticChar (ZMod p) (-1) = 1) {r : ZMod p} (hr : quadraticChar (ZMod p) r = -1) :
    S p 1 ^ 2 + S p r ^ 2 = 4 * p := by
  have hch : ringChar (ZMod p) ≠ 2 := by rw [ZMod.ringChar_zmod_n]; exact hp2
  have hr0 : r ≠ 0 := by intro h; rw [h, quadraticChar_zero] at hr; norm_num at hr
  set χ := quadraticChar (ZMod p)
  -- the second moment in S-notation
  have hM : ∑ t : ZMod p, S p t ^ 2 = 2 * p * (p - 1) := by
    have := jacobsthal_second_moment p hp2
    rw [hp4] at this; unfold S; rw [this]; ring
  -- squares: Σ_u S(u²)² = (p-1) S(1)²
  have hA : ∑ u : ZMod p, S p (u ^ 2) ^ 2 = (p - 1) * S p 1 ^ 2 := by
    have : ∀ u : ZMod p, S p (u ^ 2) ^ 2 = (1 - if u = 0 then 1 else 0) * S p 1 ^ 2 := by
      intro u
      by_cases hu : u = 0
      · simp [hu, S_zero p hp2]
      · have h := S_twist p 1 u hu
        rw [one_mul] at h
        rw [h, mul_pow, quadraticChar_sq_one hu]; simp [hu]
    rw [Finset.sum_congr rfl (fun u _ => this u), ← Finset.sum_mul, Finset.sum_sub_distrib]
    simp [ZMod.card]
  -- non-squares: Σ_u S(r u²)² = (p-1) S(r)²
  have hB : ∑ u : ZMod p, S p (r * u ^ 2) ^ 2 = (p - 1) * S p r ^ 2 := by
    have : ∀ u : ZMod p, S p (r * u ^ 2) ^ 2 = (1 - if u = 0 then 1 else 0) * S p r ^ 2 := by
      intro u
      by_cases hu : u = 0
      · simp [hu, S_zero p hp2]
      · rw [S_twist p r u hu, mul_pow, quadraticChar_sq_one hu]; simp [hu]
    rw [Finset.sum_congr rfl (fun u _ => this u), ← Finset.sum_mul, Finset.sum_sub_distrib]
    simp [ZMod.card]
  -- fibres: Σ_u f(u²) = Σ (χt+1) f t ; Σ_u f(r u²) = Σ (1-χt) f t
  have hA' := sum_sq_fiber p hp2 (fun t => S p t ^ 2)
  have hB' : ∑ u : ZMod p, S p (r * u ^ 2) ^ 2 = ∑ t : ZMod p, (1 - χ t) * S p t ^ 2 := by
    rw [sum_sq_fiber p hp2 (fun t => S p (r * t) ^ 2)]
    refine Fintype.sum_equiv (Equiv.mulLeft₀ r hr0) _ (fun y => (1 - χ y) * S p y ^ 2) (fun t => ?_)
    change _ = (1 - χ (r * t)) * S p (r * t) ^ 2
    have : χ (r * t) = - χ t := by rw [map_mul, hr]; ring
    rw [this]; ring
  have key : (p - 1 : ℤ) * (S p 1 ^ 2 + S p r ^ 2) = (p - 1) * (4 * p) := by
    have e1 := hA.symm.trans hA'
    have e2 := hB.symm.trans hB'
    have : (p - 1 : ℤ) * S p 1 ^ 2 + (p - 1) * S p r ^ 2 = 2 * ∑ t : ZMod p, S p t ^ 2 := by
      rw [e1, e2, ← Finset.sum_add_distrib, Finset.mul_sum]
      refine Finset.sum_congr rfl (fun t _ => ?_); ring
    rw [hM] at this; linarith
  have hp1 : (p - 1 : ℤ) ≠ 0 := by
    have := (Fact.out : p.Prime).two_le; omega
  exact mul_left_cancel₀ hp1 key
