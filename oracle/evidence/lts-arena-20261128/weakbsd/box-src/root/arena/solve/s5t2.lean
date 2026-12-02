import Mathlib
/-! /solve run 5 step 2 (/thinkbigger): the GENERAL bridge. In any DVR O whose units are exactly the
valuation-1 elements of some valuation w with w ≤ 1 on O, an element of value exp(-1) is irreducible,
so it generates the maximal ideal. Applies at every prime p, every curve. -/
open WithZero IsDiscreteValuationRing

theorem irreducible_of_val_exp_neg_one {O : Type*} [CommRing O] [IsDomain O]
    (w : O →* ℤᵐ⁰) (hle : ∀ x, w x ≤ 1) (hunit : ∀ x, IsUnit x ↔ w x = 1)
    {ϖ : O} (h : w ϖ = exp (-1 : ℤ)) : Irreducible ϖ := by
  refine ⟨fun hu => ?_, fun a b hab => ?_⟩
  · have := (hunit ϖ).1 hu
    rw [h] at this
    exact absurd (exp_injective (this.trans exp_zero.symm)) (by norm_num)
  · have hm : w a * w b = exp (-1 : ℤ) := by rw [← map_mul, ← hab, h]
    have ha0 : w a ≠ 0 := by intro h0; rw [h0, zero_mul] at hm; exact exp_ne_zero hm.symm
    have hb0 : w b ≠ 0 := by intro h0; rw [h0, mul_zero] at hm; exact exp_ne_zero hm.symm
    rw [← exp_log ha0, ← exp_log hb0, ← exp_add] at hm
    have hs := exp_injective hm
    have la : log (w a) ≤ 0 := by
      have := hle a; rw [← exp_log ha0, ← exp_zero] at this; exact exp_le_exp.1 this
    have lb : log (w b) ≤ 0 := by
      have := hle b; rw [← exp_log hb0, ← exp_zero] at this; exact exp_le_exp.1 this
    rcases (show log (w a) = 0 ∨ log (w b) = 0 by omega) with h0 | h0
    · left; rw [hunit, ← exp_log ha0, h0, exp_zero]
    · right; rw [hunit, ← exp_log hb0, h0, exp_zero]

theorem maximalIdeal_eq_of_val {O : Type*} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
    (w : O →* ℤᵐ⁰) (hle : ∀ x, w x ≤ 1) (hunit : ∀ x, IsUnit x ↔ w x = 1)
    {ϖ : O} (h : w ϖ = exp (-1 : ℤ)) : IsLocalRing.maximalIdeal O = Ideal.span {ϖ} :=
  (irreducible_of_val_exp_neg_one w hle hunit h).maximalIdeal_eq
