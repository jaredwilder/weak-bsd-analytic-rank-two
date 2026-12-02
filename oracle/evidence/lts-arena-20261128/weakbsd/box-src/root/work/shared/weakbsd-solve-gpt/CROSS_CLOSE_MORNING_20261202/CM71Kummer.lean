import QuadraticTrace
/-! Genuine rank-three rational quotient embeds in continuous H¹ over
the alternate Heegner field, at p=3. This closes the field-change
mismatch in the previous rational descent formulation. -/
namespace CrossCloseMorning
open WeierstrassCurve WeierstrassCurve.Affine CrossCloseElliptic
open CrossCloseKummerFp CrossCloseDescent CrossCloseOdd CrossCloseKrull
open groupCohomology
local instance : Fact (∀ r : ℚ, r^2≠(-71:ℚ)+0*r) :=
  ⟨fun r h => by nlinarith [sq_nonneg r]⟩
noncomputable section
local instance (priority := 2000) : Algebra K71 L71 := AlgebraicClosure.instAlgebra K71
local instance : DecidableEq K71 := Classical.decEq _
local instance : DecidableEq L71 := Classical.decEq _
local instance : IsGalois K71 L71 := IsAlgClosure.isGalois _ _
local instance : Fact (Nat.Prime 3) := ⟨by decide⟩
abbrev E0 := CrossCloseE2605.E
abbrev EK := (curve B71).toAffine
abbrev Geo71 := (EK.baseChange L71).Point

theorem E0_base_eq : E0.baseChange K71 = EK.baseChange K71 := by
  ext <;> norm_num [E0,CrossCloseE2605.E,FearlessSquarefreeAnalytic.W,
    FearlessSquarefreeCoeff.EnQ,curve,WeierstrassCurve.baseChange]

theorem geo71_divisible (P:Geo71) : ∃ Q:Geo71,3 • Q=P := by
  revert P
  change ∀ P:(EK.baseChange L71).Point, ∃ Q:(EK.baseChange L71).Point,3 • Q=P
  rw [base_curve_eq B71]
  exact congruent_triple_surjective _ (by norm_num)

theorem fixed71_divisible (P:fixed G71 Geo71) : ∃ Q:Geo71,3 • Q=P.val :=
  geo71_divisible P.val

def intermediateAt (C:Affine K71) (h:E0.baseChange K71=C) :
    mod3 (A E0) →+ mod3 C.Point := h ▸ quotientEmb E0

theorem intermediateAt_injective (C:Affine K71) (h:E0.baseChange K71=C) :
    Function.Injective (intermediateAt C h) := by
  subst C
  exact quotientEmb_injective E0

def intermediateQuotient : mod3 (A E0) →+ mod3 (EK.baseChange K71).Point :=
  intermediateAt _ E0_base_eq

theorem intermediateQuotient_injective : Function.Injective intermediateQuotient :=
  intermediateAt_injective _ E0_base_eq

def K71RationalKummer : mod3 (A E0) →+ H1 R71 :=
  (rationalKummer EK 3 fixed71_divisible).comp intermediateQuotient

theorem K71RationalKummer_injective : Function.Injective K71RationalKummer :=
  (rationalKummer_injective EK 3 fixed71_divisible).comp intermediateQuotient_injective

theorem K71RationalKummer_continuous (x:mod3 (A E0)) :
    K71RationalKummer x ∈ contClasses G71 Geo71 3 := by
  obtain ⟨P,hP⟩ := QuotientAddGroup.mk_surjective (intermediateQuotient x)
  change rationalKummer EK 3 fixed71_divisible (intermediateQuotient x) ∈ _
  rw [←hP]
  change fixedClass G71 Geo71 3 fixed71_divisible (rationalFixedHom EK P) ∈ _
  unfold fixedClass
  exact actual_elliptic_kummer_class_continuous EK 3 _ _

theorem K71_rational_card_lower :
    27 ≤ Nat.card (mod3 (A E0)) := CrossCloseE2605.rank3_mod_lower 3

theorem K71_no_actual_descent {U P:Type} [AddCommGroup U] [Module F U]
    (D:DescentData F (H1 R71) U P)
    (hlocal:∀ x, K71RationalKummer x ∈ D.S) : False := by
  let f : mod3 (A E0) → D.S := fun x => ⟨K71RationalKummer x,hlocal x⟩
  have hf : Function.Injective f :=
    fun x y h => K71RationalKummer_injective (congrArg Subtype.val h)
  have hc := D.card_same
  haveI : Finite D.S := Nat.finite_of_card_ne_zero (by rw [hc]; decide)
  have hh := Nat.card_le_card_of_injective f hf
  rw [hc] at hh
  have := K71_rational_card_lower
  omega

theorem E2605_first_moment_of_K71_descent {U P:Type} [AddCommGroup U] [Module F U]
    (hsystem:FearlessExplicitClose.H 1≠0 →
      ∃ D:DescentData F (H1 R71) U P,∀ x,K71RationalKummer x∈D.S) :
    FearlessExplicitClose.H 1=0 := by
  by_contra hn
  obtain ⟨D,hD⟩ := hsystem hn
  exact K71_no_actual_descent D hD

#print axioms geo71_divisible
#print axioms intermediateQuotient_injective
#print axioms K71RationalKummer_injective
#print axioms K71RationalKummer_continuous
#print axioms K71_rational_card_lower
#print axioms K71_no_actual_descent
#print axioms E2605_first_moment_of_K71_descent
end
end CrossCloseMorning
