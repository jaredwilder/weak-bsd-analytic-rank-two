import Mathlib
/-! /solve#6 step 3: B1's finite-group heart, PROVED: for a finite abelian group N,
|N / 2N| = |N[2]| (kernel and cokernel of ×2 have the same size). -/

theorem card_quot_two_eq_card_ker (N : Type*) [AddCommGroup N] [Finite N] :
    Nat.card (N ⧸ (zsmulAddGroupHom (α := N) 2).range) =
      Nat.card (zsmulAddGroupHom (α := N) 2).ker := by
  set f := zsmulAddGroupHom (α := N) 2
  have h1 : Nat.card N = Nat.card f.ker * Nat.card f.range := by
    rw [← Nat.card_congr (QuotientAddGroup.quotientKerEquivRange f).toEquiv]
    exact (AddSubgroup.card_eq_card_quotient_mul_card_addSubgroup f.ker).trans (mul_comm _ _)
  have h2 : Nat.card N = Nat.card (N ⧸ f.range) * Nat.card f.range :=
    AddSubgroup.card_eq_card_quotient_mul_card_addSubgroup f.range
  have hpos : 0 < Nat.card f.range := Nat.card_pos
  rw [h1] at h2
  exact (Nat.eq_of_mul_eq_mul_right hpos h2).symm

#print axioms card_quot_two_eq_card_ker
