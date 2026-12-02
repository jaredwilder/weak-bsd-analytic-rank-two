import FormActionSymm
/-!
EXACT PROPER NON-EQUIVALENCE of all three Gauss reduced form
classes of discriminant -31, by elementary integer Diophantine
obstructions. Stronger than mere enumeration and h=3 upper bound.

Proof that (2,±1,4) cannot represent 1:
8(2x²±xy+4y²)=(4x±y)²+31y².
Proof that (2,-1,4) cannot map to (2,1,4):
the leading coeff forces γ=0, then determinant +1 and
middle coeff imply 4αβ=2, impossible in integers.

No general ideal-class correspondence, GZK, or BSD claimed.
-/
namespace GPT6CM31GaussDescent
open GPT6HeegnerLocal
set_option maxHeartbeats 100000000
set_option maxRecDepth 10000

theorem form_two_no_norm_one (b α γ:ℤ)
    (hb : b=1 ∨ b=-1) :
    2*α^2+b*α*γ+4*γ^2≠1 := by
  intro heq
  have hgamma : γ=0 ∨ γ≤-1 ∨ 1≤γ := by omega
  rcases hb with rfl|rfl
  · have hs : (4*α+γ)^2+31*γ^2=8 := by nlinarith [heq]
    rcases hgamma with hz|hz|hz
    · subst γ
      omega
    · nlinarith [sq_nonneg (4*α+γ)]
    · nlinarith [sq_nonneg (4*α+γ)]
  · have hs : (4*α-γ)^2+31*γ^2=8 := by nlinarith [heq]
    rcases hgamma with hz|hz|hz
    · subst γ
      omega
    · nlinarith [sq_nonneg (4*α-γ)]
    · nlinarith [sq_nonneg (4*α-γ)]

theorem form_two_norm_two_forces_gamma_zero (b α γ:ℤ)
    (hb : b=1 ∨ b=-1)
    (heq : 2*α^2+b*α*γ+4*γ^2=2) :
    γ=0 := by
  by_contra hn
  have hgamma : γ≤-1 ∨ 1≤γ := by omega
  rcases hb with rfl|rfl
  · have hs : (4*α+γ)^2+31*γ^2=16 := by nlinarith [heq]
    rcases hgamma with hz|hz <;> nlinarith [sq_nonneg (4*α+γ)]
  · have hs : (4*α-γ)^2+31*γ^2=16 := by nlinarith [heq]
    rcases hgamma with hz|hz <;> nlinarith [sq_nonneg (4*α-γ)]

theorem form_two_not_equiv_to_unit (b:ℤ)
    (hb:b=1∨b=-1) :
    ¬ProperlyEquivalent (2,b,4) (1,1,8) := by
  rintro ⟨α,β,γ,δ,hdet,hf⟩
  have hA := congrArg Prod.fst hf
  dsimp [formTransform] at hA
  exact form_two_no_norm_one b α γ hb (by nlinarith [hA])

theorem unit_not_equiv_to_form_two (b:ℤ)
    (hb:b=1∨b=-1) :
    ¬ProperlyEquivalent (1,1,8) (2,b,4) := by
  intro heq
  exact form_two_not_equiv_to_unit b hb
    (properlyEquivalent_symmetric (1,1,8) (2,b,4) heq)

theorem form_two_minus_not_equiv_to_plus :
    ¬ProperlyEquivalent (2,-1,4) (2,1,4) := by
  rintro ⟨α,β,γ,δ,hdet,hf⟩
  have hA := congrArg Prod.fst hf
  dsimp [formTransform] at hA
  have hgamma : γ=0 :=
    form_two_norm_two_forces_gamma_zero (-1) α γ
      (Or.inr rfl) (by nlinarith [hA])
  have hB := congrArg (fun F:ℤ×ℤ×ℤ=>F.2.1) hf
  dsimp [formTransform] at hB
  rw [hgamma] at hB hdet
  have hdet2 : α*δ=1 := by nlinarith [hdet]
  have hparity : 4*(α*β)=2 := by nlinarith [hB,hdet2]
  omega

theorem three_reduced_minus31_classes_pairwise_inequivalent :
    (¬ProperlyEquivalent (1,1,8) (2,-1,4)) ∧
    (¬ProperlyEquivalent (1,1,8) (2,1,4)) ∧
    (¬ProperlyEquivalent (2,-1,4) (2,1,4)) := by
  exact ⟨unit_not_equiv_to_form_two (-1) (Or.inr rfl),
    unit_not_equiv_to_form_two 1 (Or.inl rfl),
    form_two_minus_not_equiv_to_plus⟩

#print axioms form_two_no_norm_one
#print axioms form_two_norm_two_forces_gamma_zero
#print axioms three_reduced_minus31_classes_pairwise_inequivalent
end GPT6CM31GaussDescent
