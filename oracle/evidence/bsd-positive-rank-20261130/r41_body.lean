section JacPart

/-! /solve#2 step 11: THE AFFINE COUNT TWIST, for every a and every odd prime p.
#{y² = x³ + a x} = p + Σ χ(x³ + a x)  (general Jacobsthal), and with twist_charsum:
#{y² = x³ - n²x} - p = χ(n)·(#{y² = x³ - x} - p). This is the ZMod-p core of E5_count_twist. -/

theorem card_affine_jacobsthal (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) (a : ZMod p) :
    ((univ.filter (fun xy : ZMod p × ZMod p => xy.2 ^ 2 = xy.1 ^ 3 + a * xy.1)).card : ℤ)
      = p + ∑ x : ZMod p, quadraticChar (ZMod p) (x ^ 3 + a * x) := by
  have hch : ringChar (ZMod p) ≠ 2 := by rw [ZMod.ringChar_zmod_n]; exact hp2
  have hfib : ∀ x : ZMod p, ((univ.filter (fun y : ZMod p => y ^ 2 = x ^ 3 + a * x)).card : ℤ)
      = quadraticChar (ZMod p) (x ^ 3 + a * x) + 1 := by
    intro x
    have h := quadraticChar_card_sqrts hch (x ^ 3 + a * x)
    rw [← h]; congr 2; ext y; simp
  have hsplit : ((univ.filter (fun xy : ZMod p × ZMod p => xy.2 ^ 2 = xy.1 ^ 3 + a * xy.1)).card : ℤ)
      = ∑ x : ZMod p, ((univ.filter (fun y : ZMod p => y ^ 2 = x ^ 3 + a * x)).card : ℤ) := by
    rw [Finset.card_filter, Fintype.sum_prod_type]
    push_cast
    refine Finset.sum_congr rfl (fun x _ => ?_)
    rw [Finset.card_filter]; push_cast; rfl
  rw [hsplit, Finset.sum_congr rfl (fun x _ => hfib x), Finset.sum_add_distrib]
  simp [ZMod.card]; ring

theorem twist_charsum2 {p : ℕ} [Fact p.Prime] (n : ZMod p) (hn : n ≠ 0) :
    ∑ x : ZMod p, quadraticChar (ZMod p) (x ^ 3 + (-n ^ 2) * x) =
      quadraticChar (ZMod p) n * ∑ t : ZMod p, quadraticChar (ZMod p) (t ^ 3 + (-1) * t) := by
  rw [Finset.mul_sum]
  refine Fintype.sum_equiv (Equiv.mulLeft₀ n hn).symm _ _ (fun x => ?_)
  simp only [Equiv.mulLeft₀_symm_apply]
  set t := n⁻¹ * x with ht
  have hx : x = n * t := by rw [ht, ← mul_assoc, mul_inv_cancel₀ hn, one_mul]
  rw [hx, show (n * t) ^ 3 + (-n ^ 2) * (n * t) = n ^ 3 * (t ^ 3 + (-1) * t) by ring, map_mul]
  have h3 : quadraticChar (ZMod p) (n ^ 3) = quadraticChar (ZMod p) n := by
    rw [map_pow, show (3 : ℕ) = 2 + 1 by rfl, pow_succ, quadraticChar_sq_one hn, one_mul]
  rw [h3]

/-- THE AFFINE COUNT TWIST: #E_n(F_p)_aff - p = χ(n)·(#E_1(F_p)_aff - p), every odd p ∤ n. -/
theorem affine_count_twist (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) (n : ZMod p) (hn : n ≠ 0) :
    ((univ.filter (fun xy : ZMod p × ZMod p => xy.2 ^ 2 = xy.1 ^ 3 + (-n ^ 2) * xy.1)).card : ℤ) - p =
      quadraticChar (ZMod p) n *
        (((univ.filter (fun xy : ZMod p × ZMod p => xy.2 ^ 2 = xy.1 ^ 3 + (-1) * xy.1)).card : ℤ) - p) := by
  rw [card_affine_jacobsthal p hp2, card_affine_jacobsthal p hp2, twist_charsum2 n hn]
  ring
end JacPart

/- /solve#2 step 12: E5_count_twist COMPOSED. Three inputs: (1) the minimal-model count bridge for E_5
(clone of E32_red_count_odd, OPEN), (2) affine_count_twist (CLEAN, t3_r39), (3) reciprocity (5/p) = (p/5)
(OPEN, Mathlib legendreSym.quadratic_reciprocity_one_mod_four). -/
section E5count
open Finset

/-- GAP 1: Mathlib's minimal-model count for E_5 = ZMod p affine count + 1, p ∤ 10. -/
theorem E5_red_count (p : ℕ) [hpF : Fact p.Prime] (hp2 : p ≠ 2) (hp5 : p ≠ 5) :
    let w := (Rat.HeightOneSpectrum.primesEquiv (R := NumberField.RingOfIntegers ℚ)).symm ⟨p, hpF.out⟩
    Nat.card (((E5Q.baseChange (w.adicCompletion ℚ)).minimal (w.adicCompletionIntegers ℚ)).reduction
        (w.adicCompletionIntegers ℚ)).toAffine.Point =
      (univ.filter fun xy : ZMod p × ZMod p => xy.2 ^ 2 = xy.1 ^ 3 + (-(5 : ZMod p) ^ 2) * xy.1).card + 1 := by
  sorry

/-- GAP 2: quadratic reciprocity at 5 (5 ≡ 1 mod 4): χ_p(5) = χ₅(p). -/
theorem chi5_reciprocity (p : ℕ) [hpF : Fact p.Prime] (hp2 : p ≠ 2) (hp5 : p ≠ 5) :
    quadraticChar (ZMod p) (5 : ZMod p) = χ5 p := by
  have h := legendreSym.quadratic_reciprocity_one_mod_four (p := 5) (q := p) (by norm_num) hp2
  unfold legendreSym at h
  change quadraticChar (ZMod p) (5 : ZMod p) = quadraticChar (ZMod 5) ((p : ℕ) : ZMod 5)
  have e1 : (((5 : ℕ) : ℤ) : ZMod p) = (5 : ZMod p) := by push_cast; rfl
  have e2 : (((p : ℕ) : ℤ) : ZMod 5) = ((p : ℕ) : ZMod 5) := by push_cast; rfl
  rw [e1, e2] at h
  exact h

theorem E5_count_twist_composed (p : ℕ) [hpF : Fact p.Prime] (hp2 : p ≠ 2) (hp5 : p ≠ 5) :
    let v := (Rat.HeightOneSpectrum.primesEquiv (R := NumberField.RingOfIntegers ℚ)).symm ⟨p, hpF.out⟩
    (p : ℤ) + 1 - Nat.card (((E5Q.baseChange (v.adicCompletion ℚ)).minimal (v.adicCompletionIntegers ℚ)).reduction
        (v.adicCompletionIntegers ℚ)).toAffine.Point =
      χ5 p * ((p : ℤ) + 1 - Nat.card (((E32Q.baseChange (v.adicCompletion ℚ)).minimal
        (v.adicCompletionIntegers ℚ)).reduction (v.adicCompletionIntegers ℚ)).toAffine.Point) := by
  intro v
  have h5 := E5_red_count p hp2 hp5
  have h1 := E32_red_count_odd p hp2
  simp only at h5 h1
  rw [h5, h1]
  have h5ne : (5 : ZMod p) ≠ 0 := by
    intro h
    have : ((5 : ℕ) : ZMod p) = 0 := by exact_mod_cast h
    rw [ZMod.natCast_eq_zero_iff] at this
    exact hp5 ((Nat.prime_dvd_prime_iff_eq hpF.out (by norm_num)).1 this)
  have ht := affine_count_twist p hp2 (5 : ZMod p) h5ne
  rw [← chi5_reciprocity p hp2 hp5]
  have hfil : (univ.filter fun xy : ZMod p × ZMod p => xy.2 ^ 2 = xy.1 ^ 3 - xy.1) =
      (univ.filter fun xy : ZMod p × ZMod p => xy.2 ^ 2 = xy.1 ^ 3 + (-1) * xy.1) := by
    apply Finset.filter_congr; intro xy _; constructor <;> intro h <;> linear_combination h
  rw [hfil]
  push_cast
  linear_combination -ht
end E5count
