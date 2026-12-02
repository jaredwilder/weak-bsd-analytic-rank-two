import FormalConjectures.Millennium.BSD
/-! /solve step 13 (/kbk rapid r1): #{(x,y) ∈ F_p² : y² = x³ - x} = p for every prime p ≡ 3 mod 4
(so #E32(F_p) = p + 1 and a_p = 0, matching heckeCoeff_eq_zero_of_mod_four). -/
open Finset

#check @quadraticChar_card_sqrts
#check @quadraticChar_neg_one
#check @ZMod.χ₄_nat_three_mod_four

theorem charSum_E32_eq_zero (p : ℕ) [Fact p.Prime] (hp : p % 4 = 3) :
    ∑ x : ZMod p, quadraticChar (ZMod p) (x ^ 3 - x) = 0 := by
  have hch : ringChar (ZMod p) ≠ 2 := by rw [ZMod.ringChar_zmod_n]; omega
  have hneg : quadraticChar (ZMod p) (-1) = -1 := by
    rw [quadraticChar_neg_one hch, ZMod.card p]
    exact ZMod.χ₄_nat_three_mod_four hp
  have hS : ∑ x : ZMod p, quadraticChar (ZMod p) (x ^ 3 - x)
      = ∑ x : ZMod p, quadraticChar (ZMod p) ((-x) ^ 3 - (-x)) :=
    (Fintype.sum_equiv (Equiv.neg (ZMod p)) _ _ (fun x => rfl)).symm
  have hT : ∀ x : ZMod p, quadraticChar (ZMod p) ((-x) ^ 3 - (-x))
      = - quadraticChar (ZMod p) (x ^ 3 - x) := by
    intro x
    have : (-x) ^ 3 - (-x) = (-1) * (x ^ 3 - x) := by ring
    rw [this, map_mul, hneg, neg_one_mul]
  rw [Finset.sum_congr rfl (fun x _ => hT x), Finset.sum_neg_distrib] at hS
  linarith

theorem card_affine_E32 (p : ℕ) [Fact p.Prime] (hp : p % 4 = 3) :
    ((univ.filter (fun xy : ZMod p × ZMod p => xy.2 ^ 2 = xy.1 ^ 3 - xy.1)).card : ℤ) = p := by
  have hch : ringChar (ZMod p) ≠ 2 := by rw [ZMod.ringChar_zmod_n]; omega
  have hfib : ∀ x : ZMod p, ((univ.filter (fun y : ZMod p => y ^ 2 = x ^ 3 - x)).card : ℤ)
      = quadraticChar (ZMod p) (x ^ 3 - x) + 1 := by
    intro x
    have h := quadraticChar_card_sqrts hch (x ^ 3 - x)
    rw [← h]; congr 2; ext y; simp
  have hsplit : ((univ.filter (fun xy : ZMod p × ZMod p => xy.2 ^ 2 = xy.1 ^ 3 - xy.1)).card : ℤ)
      = ∑ x : ZMod p, ((univ.filter (fun y : ZMod p => y ^ 2 = x ^ 3 - x)).card : ℤ) := by
    rw [Finset.card_filter, Fintype.sum_prod_type]
    push_cast
    refine Finset.sum_congr rfl (fun x _ => ?_)
    rw [Finset.card_filter]; push_cast; rfl
  rw [hsplit, Finset.sum_congr rfl (fun x _ => hfib x), Finset.sum_add_distrib,
    charSum_E32_eq_zero p hp]
  simp [ZMod.card]
