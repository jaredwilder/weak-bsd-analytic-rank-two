/-! /solve#5: THE 2-ISOGENY COUNT LAW. Over any finite field of odd characteristic, for b ≠ 0,
  Σ χ(x(x²+ax+b)) = Σ χ(x(x²−2ax+a²−4b)),
so y² = x(x²+ax+b) and its 2-isogenous partner have the same number of points (same a_p). -/
open Finset

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

/-- #{x : x² − t x + b = 0} = χ(t² − 4b) + 1. -/
theorem card_quad_roots (hF : ringChar F ≠ 2) (t b : F) :
    ((univ.filter fun x : F => x ^ 2 - t * x + b = 0).card : ℤ) = quadraticChar F (t ^ 2 - 4 * b) + 1 := by
  have h2 : (2 : F) ≠ 0 := Ring.two_ne_zero hF
  rw [← quadraticChar_card_sqrts hF (t ^ 2 - 4 * b)]
  congr 1
  rw [Set.toFinset_setOf]
  refine Finset.card_bij (fun x _ => 2 * x - t) ?_ ?_ ?_
  · intro x hx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
    linear_combination 4 * hx
  · intro x _ y _ h
    have : 2 * x = 2 * y := by linear_combination h
    exact mul_left_cancel₀ h2 this
  · intro y hy
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy
    refine ⟨(y + t) / 2, ?_, ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      field_simp
      linear_combination hy
    · field_simp; ring

theorem sum_chi_isog (hF : ringChar F ≠ 2) (a b : F) (hb : b ≠ 0) :
    ∑ x : F, quadraticChar F (x * (x ^ 2 + a * x + b)) =
      ∑ x : F, quadraticChar F (x * (x ^ 2 - 2 * a * x + (a ^ 2 - 4 * b))) := by
  set χ := quadraticChar F
  -- Step 1: drop x = 0 and divide out x²
  have step1 : ∑ x : F, χ (x * (x ^ 2 + a * x + b)) =
      ∑ x ∈ univ.erase (0 : F), χ (x + b / x + a) := by
    rw [← Finset.sum_erase_add _ _ (Finset.mem_univ (0 : F))]
    simp only [zero_mul, χ, quadraticChar_zero, add_zero]
    refine Finset.sum_congr rfl fun x hx => ?_
    have hx0 : x ≠ 0 := Finset.ne_of_mem_erase hx
    rw [show x * (x ^ 2 + a * x + b) = x ^ 2 * (x + b / x + a) by field_simp; ring, map_mul,
      quadraticChar_sq_one' hx0, one_mul]
  -- Step 2: fiber over t = x + b/x
  have step2 : ∑ x ∈ univ.erase (0 : F), χ (x + b / x + a) =
      ∑ t : F, ((univ.filter fun x : F => x ^ 2 - t * x + b = 0).card : ℤ) * χ (t + a) := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := fun x => x + b / x) (t := univ) (fun _ _ => Finset.mem_univ _)]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [Finset.sum_congr rfl (g := fun _ => χ (t + a)) (fun x hx => by
      rw [(Finset.mem_filter.mp hx).2])]
    rw [Finset.sum_const, nsmul_eq_mul]
    congr 2
    apply Finset.card_bij (fun x _ => x)
    · intro x hx
      simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true] at hx
      obtain ⟨hx0, hxt⟩ := hx
      have : x ^ 2 - t * x + b = 0 := by rw [← hxt]; field_simp; ring
      simpa using this
    · intro x _ y _ h; exact h
    · intro y hy
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy
      have hy0 : y ≠ 0 := by rintro rfl; simp at hy; exact hb hy
      refine ⟨y, ?_, rfl⟩
      simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true]
      refine ⟨hy0, ?_⟩
      field_simp
      first | linear_combination -hy | linear_combination 2 * hy | linear_combination hy
  -- Step 3: card = χ(t²−4b)+1, split, kill Σ χ(t+a)
  have step3 : ∑ t : F, ((univ.filter fun x : F => x ^ 2 - t * x + b = 0).card : ℤ) * χ (t + a) =
      ∑ t : F, χ ((t ^ 2 - 4 * b) * (t + a)) := by
    simp_rw [card_quad_roots hF, add_mul, one_mul, Finset.sum_add_distrib, map_mul]
    have hz : ∑ t : F, χ (t + a) = 0 := by
      rw [show ∑ t : F, χ (t + a) = ∑ u : F, χ u from
        Fintype.sum_equiv (Equiv.addRight a) _ _ (fun _ => rfl)]
      exact quadraticChar_sum_zero hF
    rw [hz, add_zero]
  -- Step 4: shift u = t + a
  rw [step1, step2, step3]
  refine Fintype.sum_equiv (Equiv.addRight a) _ _ (fun t => ?_)
  simp only [Equiv.coe_addRight]
  congr 1
  ring

