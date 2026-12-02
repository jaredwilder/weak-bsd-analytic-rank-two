import SeedSaturation
import HeegnerFullResidual
import KrullKummer
import Mathlib
/-! Genuine finite generation and primitive non-torsion seed in the
actual K31 quadratic Heegner field, without using admitted Mordell-Weil. -/
namespace BSDSeedSaturation
open WeierstrassCurve WeierstrassCurve.Affine CrossCloseElliptic CrossCloseKummerFp CrossCloseKrull CrossCloseOdd
open CrossCloseHeegner31
open groupCohomology
set_option maxHeartbeats 10000000
set_option maxRecDepth 20000
local instance : Fact (∀ r:ℚ,r^2 ≠ (-31:ℚ)+0*r) := ⟨fun r h => by nlinarith [sq_nonneg r]⟩
noncomputable section
local instance : DecidableEq K31 := Classical.decEq _
local instance (priority := 2000) : Algebra K31 L31 := AlgebraicClosure.instAlgebra K31
local instance : DecidableEq L31 := Classical.decEq _
local instance : IsGalois K31 L31 := IsAlgClosure.isGalois _ _
local instance : Fact (Nat.Prime 3) := ⟨by decide⟩
abbrev E31 := (curve (6786025:K31)).toAffine
abbrev MW31 := (E31.baseChange K31).Point
abbrev Geo31 := (E31.baseChange L31).Point

theorem E31_base_self : E31.baseChange K31 = E31 := by
  ext <;> simp
theorem E31_rational_base_eq :
    CrossCloseE2605.E.baseChange K31=E31 := by
  ext <;> norm_num [CrossCloseE2605.E,FearlessSquarefreeAnalytic.W,
    FearlessSquarefreeCoeff.EnQ,curve,WeierstrassCurve.baseChange]

theorem actual_K31_mordell_weil_finite : AddGroup.FG MW31 := by
  haveI : (E31.baseChange K31).IsElliptic := by
    rw [E31_base_self]
    exact curve_elliptic _ (by norm_num)
  exact WeierstrassCurve.Affine.fg_point_of_numberField

theorem geo31_divisible (P:Geo31) : ∃ Q:Geo31,3 • Q=P := by
  revert P
  change ∀ P:(E31.baseChange L31).Point, ∃ Q:(E31.baseChange L31).Point,3 • Q=P
  rw [base_curve_eq (6786025:K31)]
  exact congruent_triple_surjective _ (by norm_num)

theorem fixed31_divisible (P:fixed G31 Geo31) : ∃ Q:Geo31,3 • Q=P.val :=
  geo31_divisible P.val

abbrev MW31Mod3 := MW31 ⧸ (nsmulAddMonoidHom (α:=MW31) 3).range

noncomputable def Kummer31 : MW31Mod3 →+ H G31 Geo31 3 :=
  rationalKummer E31 3 fixed31_divisible

theorem Kummer31_injective : Function.Injective Kummer31 :=
  rationalKummer_injective E31 3 fixed31_divisible

theorem Kummer31_continuous (x:MW31Mod3) :
    Kummer31 x ∈ contClasses G31 Geo31 3 := by
  obtain ⟨P,rfl⟩ := QuotientAddGroup.mk_surjective x
  change fixedClass G31 Geo31 3 fixed31_divisible (rationalFixedHom E31 P) ∈ _
  unfold fixedClass
  exact actual_elliptic_kummer_class_continuous E31 3 _ _

/-- ANY actual infinite-order point over K31 has a primitive 3-power
division whose actual continuous mod-3 Kummer class is nonzero.
No claim that the divided point inherits Heegner Euler-system relations. -/
theorem actual_K31_nontorsion_seed_saturation (P:MW31)
    (hP:∀ n:ℕ,0<n → n • P≠0) :
    ∃ k:ℕ, ∃ Q:MW31, (3^k:ℕ) • Q=P ∧
      (∀ R:MW31,3 • R≠Q) ∧ (∀ n:ℕ,0<n → n • Q≠0) ∧
      Kummer31 (QuotientAddGroup.mk Q)≠0 ∧
      Kummer31 (QuotientAddGroup.mk Q)∈contClasses G31 Geo31 3 := by
  haveI : AddGroup.FG MW31 := actual_K31_mordell_weil_finite
  obtain ⟨k,Q,hQ,hprim,hnt⟩:=maximal_three_power_division P hP
  refine ⟨k,Q,hQ,hprim,hnt,?_,Kummer31_continuous _⟩
  intro hz
  have hzero : (QuotientAddGroup.mk Q : MW31Mod3)=0 :=
    Kummer31_injective (by simpa only [map_zero] using hz : Kummer31 (QuotientAddGroup.mk Q)=Kummer31 0)
  obtain ⟨R,hR⟩ := (QuotientAddGroup.eq_zero_iff Q).mp hzero
  exact hprim R hR

#print axioms actual_K31_mordell_weil_finite
#print axioms E31_rational_base_eq
#print axioms geo31_divisible
#print axioms Kummer31_injective
#print axioms Kummer31_continuous
#print axioms actual_K31_nontorsion_seed_saturation
end
end BSDSeedSaturation
