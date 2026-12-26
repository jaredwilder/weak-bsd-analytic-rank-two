import Mathlib

/-! Orders along an exact sequence of finite groups: #X = #ker f * #range f, and in a six-term exact
sequence 0 -> X1 -> ... -> X6 -> 0 the alternating product of orders is 1. Applied to the snake sequence
0 -> ker tM -> ker tN -> ker tC -> coker tM -> coker tN -> coker tC -> 0 of 0 -> M -> N -> C -> 0 with C
finite (#ker tC = #coker tC by I63b), it gives pseudo-isomorphism invariance of the Euler characteristic
#ker T / #coker T that Mazur's formula reads L_p(E,0) through. -/

section Six
variable {X₁ X₂ X₃ X₄ X₅ X₆ : Type*} [AddCommGroup X₁] [AddCommGroup X₂] [AddCommGroup X₃]
  [AddCommGroup X₄] [AddCommGroup X₅] [AddCommGroup X₆]

theorem card_eq_ker_mul_range {A B : Type*} [AddCommGroup A] [AddCommGroup B] [Finite A] (f : A →+ B) :
    Nat.card A = Nat.card f.ker * Nat.card f.range := by
  rw [AddSubgroup.card_eq_card_quotient_mul_card_addSubgroup f.ker, mul_comm,
    Nat.card_congr (QuotientAddGroup.quotientKerEquivRange f).toEquiv]

theorem card_eq_range_of_injective {A B : Type*} [AddCommGroup A] [AddCommGroup B] (f : A →+ B)
    (hf : Function.Injective f) : Nat.card A = Nat.card f.range :=
  Nat.card_congr (Equiv.ofInjective f hf) |>.trans (by rfl)

theorem six_term_card (f₁ : X₁ →+ X₂) (f₂ : X₂ →+ X₃) (f₃ : X₃ →+ X₄) (f₄ : X₄ →+ X₅) (f₅ : X₅ →+ X₆)
    (h₁ : Function.Injective f₁) (e₂ : f₁.range = f₂.ker) (e₃ : f₂.range = f₃.ker)
    (e₄ : f₃.range = f₄.ker) (e₅ : f₄.range = f₅.ker) (h₆ : Function.Surjective f₅)
    [Finite X₂] [Finite X₃] [Finite X₄] [Finite X₅] :
    Nat.card X₁ * Nat.card X₃ * Nat.card X₅ = Nat.card X₂ * Nat.card X₄ * Nat.card X₆ := by
  have c1 := card_eq_range_of_injective f₁ h₁
  have c2 := card_eq_ker_mul_range f₂
  have c3 := card_eq_ker_mul_range f₃
  have c4 := card_eq_ker_mul_range f₄
  have c5 := card_eq_ker_mul_range f₅
  have c6 : Nat.card X₆ = Nat.card f₅.range := by
    rw [AddMonoidHom.range_eq_top.mpr h₆]
    exact (Nat.card_congr (AddSubgroup.topEquiv).toEquiv).symm
  rw [← e₂] at c2
  rw [← e₃] at c3
  rw [← e₄] at c4
  rw [← e₅] at c5
  rw [c1, c2, c3, c4, c5, c6]
  ring

end Six

#print axioms card_eq_ker_mul_range
#print axioms six_term_card
