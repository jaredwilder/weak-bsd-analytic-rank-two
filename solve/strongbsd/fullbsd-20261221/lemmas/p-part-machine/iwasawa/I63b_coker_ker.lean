import Mathlib

/-! For an endomorphism of a finite abelian group, the cokernel and kernel have the same size. With
phi = gamma - 1 on a finite Gamma-module B: #B/(gamma-1)B = #B^gamma, so with the procyclic injection
(I62) #H^1_cont(Gamma, B) <= #B^Gamma - the size bound in Mazur's control theorem. -/

theorem coker_card_eq_ker_card {B : Type*} [AddCommGroup B] [Finite B] (φ : B →+ B) :
    Nat.card (B ⧸ φ.range) = Nat.card φ.ker := by
  have h1 := AddSubgroup.card_eq_card_quotient_mul_card_addSubgroup φ.range
  have h2 := AddSubgroup.card_eq_card_quotient_mul_card_addSubgroup φ.ker
  have h3 : Nat.card (B ⧸ φ.ker) = Nat.card φ.range :=
    Nat.card_congr (QuotientAddGroup.quotientKerEquivRange φ).toEquiv
  have hpos : 0 < Nat.card φ.range := Nat.card_pos
  rw [h3] at h2
  have e : Nat.card (B ⧸ φ.range) * Nat.card φ.range = Nat.card φ.ker * Nat.card φ.range := by
    rw [← h1, h2, mul_comm]
  exact Nat.eq_of_mul_eq_mul_right hpos e

/-- gamma - 1 as an additive endomorphism of a G-module. -/
def gammaMinusOne {G B : Type*} [Group G] [AddCommGroup B] [DistribMulAction G B] (γ : G) : B →+ B :=
  AddMonoidHom.mk' (fun b => γ • b - b) (by intro x y; simp only [smul_add]; abel)

theorem mem_ker_gammaMinusOne {G B : Type*} [Group G] [AddCommGroup B] [DistribMulAction G B]
    (γ : G) (b : B) : b ∈ (gammaMinusOne (B := B) γ).ker ↔ γ • b = b := by
  simp [gammaMinusOne, AddMonoidHom.mem_ker, sub_eq_zero]

/-- **#B/(gamma-1)B = #B^gamma for a finite module B.** -/
theorem coinvariants_card_eq_invariants {G B : Type*} [Group G] [AddCommGroup B] [DistribMulAction G B]
    [Finite B] (γ : G) :
    Nat.card (B ⧸ (gammaMinusOne (B := B) γ).range) = Nat.card {b : B // γ • b = b} := by
  rw [coker_card_eq_ker_card]
  exact Nat.card_congr (Equiv.subtypeEquivRight (fun b => mem_ker_gammaMinusOne γ b))

#print axioms coker_card_eq_ker_card
#print axioms coinvariants_card_eq_invariants
