import Mathlib
/-!
DIRECT ARITHMETIC GROSS–ZAGIER STRIKE ON ACTUAL RANK-THREE E2605.
For genuine conductor N=217152800, the first suitable imaginary
quadratic fundamental discriminant is D=-31; the class group has three
reduced positive-definite primitive form representatives. This module
proves an EXACT elementary classification of all reduced positive
binary integral forms with discriminant -31 (NOT merely a numerical
list). It also kernel-checks THREE actual level-N Heegner embeddings,
with discriminant -31 and conductor dividing first coefficient.
No GZK theorem, no Heegner height vanishing, no claimed BSD close.
-/
namespace GPT6GZKFullStrike
set_option maxHeartbeats 100000000
set_option maxRecDepth 20000

/-- Elementary positive definite Gauss reduction convention;
inequalities are written in integers to avoid hidden natAbs coercions. -/
def IsReducedDiscriminant31 (a : ℕ) (b : ℤ) (c : ℕ) : Prop :=
    0 < a ∧
    -(a:ℤ) ≤ b ∧ b ≤ (a:ℤ) ∧
    a ≤ c ∧
    b^2 - 4 * (a:ℤ) * (c:ℤ) = -31 ∧
    ((b = -(a:ℤ) ∨ a = c) → 0 ≤ b)

theorem reduced_a_le_three (a c:ℕ) (b:ℤ)
    (h:IsReducedDiscriminant31 a b c) : a ≤ 3 := by
  rcases h with ⟨ha,hbl,hbr,hac,hdis,htie⟩
  have hn : (0:ℤ) ≤ a := by exact_mod_cast Nat.zero_le a
  have hh : (a:ℤ) ≤ c := by exact_mod_cast hac
  have hsq : b^2 ≤ (a:ℤ)^2 := by
    have hz : (0:ℤ) ≤ ((a:ℤ)-b)*((a:ℤ)+b) :=
      mul_nonneg (by omega) (by omega)
    nlinarith
  have hbound : 3*(a:ℤ)^2 ≤ 31 := by
    nlinarith [mul_nonneg hn (sub_nonneg.mpr hh)]
  by_contra hb
  have hlow : 4 ≤ a := by omega
  have hlowz : (4:ℤ) ≤ (a:ℤ) := by exact_mod_cast hlow
  nlinarith

theorem reduced_forms_complete (a c:ℕ) (b:ℤ)
    (h:IsReducedDiscriminant31 a b c) :
      (a=1 ∧ b=1 ∧ c=8) ∨
      (a=2 ∧ b=1 ∧ c=4) ∨
      (a=2 ∧ b=-1 ∧ c=4) := by
  have ha := reduced_a_le_three a c b h
  rcases h with ⟨ha0,hbl,hbr,hac,hdisc,htie⟩
  have hb : -3 ≤ b ∧ b ≤ 3 := by omega
  interval_cases a <;> interval_cases b <;> norm_num at * <;> omega

theorem three_gauss_forms_exist :
    IsReducedDiscriminant31 1 1 8 ∧
    IsReducedDiscriminant31 2 1 4 ∧
    IsReducedDiscriminant31 2 (-1) 4 := by
  norm_num [IsReducedDiscriminant31]

def E2605_Conductor : ℕ := 217152800

/-- Three explicit primitive positive imaginary quadratic forms whose
first coefficients are multiples of ACTUAL conductor N. Their reduced
equivalence classes correspond to 1, α, α⁻¹ of Cl(-31), but reduction
equivalence is externally checked by PARI; it is NOT asserted here. -/
def HeegnerLevelForm (A:ℕ) (B:ℤ) (C:ℕ) : Prop :=
  0 < A ∧ 0 < C ∧
  E2605_Conductor ∣ A ∧
  (B^2 - 4*(A:ℤ)*(C:ℤ) = -31) ∧
  Nat.gcd A (Nat.gcd B.natAbs C) = 1

theorem true_heegner_level_form_0 :
    HeegnerLevelForm 217152800 (-26390863) 801829 := by
  norm_num [HeegnerLevelForm,E2605_Conductor,Nat.gcd]

theorem true_heegner_level_form_1 :
    HeegnerLevelForm 1520069600 (-26390863) 114547 := by
  norm_num [HeegnerLevelForm,E2605_Conductor,Nat.gcd]

theorem true_heegner_level_form_2 :
    HeegnerLevelForm 1520069600 1710831537 481383311 := by
  norm_num [HeegnerLevelForm,E2605_Conductor,Nat.gcd]

theorem heegner_forms_distinct :
    ((217152800:ℕ),(-26390863:ℤ),(801829:ℕ)) ≠
       ((1520069600:ℕ),(-26390863:ℤ),(114547:ℕ)) ∧
    ((1520069600:ℕ),(-26390863:ℤ),(114547:ℕ)) ≠
       ((1520069600:ℕ),(1710831537:ℤ),(481383311:ℕ)) := by
  norm_num

#print axioms reduced_a_le_three
#print axioms reduced_forms_complete
#print axioms three_gauss_forms_exist
#print axioms true_heegner_level_form_0
#print axioms true_heegner_level_form_1
#print axioms true_heegner_level_form_2
#print axioms heegner_forms_distinct
end GPT6GZKFullStrike
