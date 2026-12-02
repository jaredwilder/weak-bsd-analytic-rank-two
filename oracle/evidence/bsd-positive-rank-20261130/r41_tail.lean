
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
