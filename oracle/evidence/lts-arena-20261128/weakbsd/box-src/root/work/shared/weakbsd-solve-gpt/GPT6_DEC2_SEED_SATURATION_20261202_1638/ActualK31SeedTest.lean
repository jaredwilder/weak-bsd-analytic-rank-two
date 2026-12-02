import ActualK31NoThreeTorsion
import KummerThreeIndependentFromRank3
import ActualHeegnerSelection
import Mathlib
/-! For ANY genuine nonzero continuous seed in the actual K31 E2605
mod-3 H1, there exists a rational-point Kummer test outside its span.
The seed is not substituted by an arbitrary point. Finite-normal
coset selection is then unconditional once the given seed is nonzero
and continuous; arithmetic Frobenius realization remains separate. -/
namespace BSDSeedSaturation
open WeierstrassCurve WeierstrassCurve.Affine CrossCloseElliptic CrossCloseKummerFp CrossCloseKrull CrossCloseOdd CrossCloseHeegner31 CrossCloseSah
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
abbrev E0 := CrossCloseE2605.E
abbrev QMW3 := GPT6ActualAuxProduct.mod31_3 (GPT6ActualAuxProduct.A31 E0)
abbrev R31 := Rep.ofDistribMulAction (ZMod 3) G31 T
abbrev C31 := cocycles₁ R31

def transport31 (C:Affine K31) (h:E0.baseChange K31=C) :
    QMW3 →+ GPT6ActualAuxProduct.mod31_3 C.Point :=
  h ▸ GPT6ActualAuxProduct.quotientEmb31 E0

theorem transport31_injective (C:Affine K31) (h:E0.baseChange K31=C) :
    Function.Injective (transport31 C h) := by
  subst C
  exact GPT6ActualAuxProduct.quotientEmb31_injective E0

def rationalK31Quotient : QMW3 →+ MW31Mod3 :=
  transport31 _ (E31_rational_base_eq.trans E31_base_self.symm)

def actualRationalKummer31 : QMW3 →+ H G31 Geo31 3 :=
  Kummer31.comp rationalK31Quotient

theorem actualRationalKummer31_injective : Function.Injective actualRationalKummer31 :=
  Kummer31_injective.comp (transport31_injective _ _)

theorem rationalK31_card_lower : 27≤Nat.card QMW3 := by
  have hh:=CrossCloseE2605.rank3_mod_lower 3
  exact hh

/-- For an arbitrary given seed and arbitrary second class, the actual
rank-three rational Kummer image escapes their joint span. -/
theorem actualK31_rational_test_outside_two (u v:H G31 Geo31 3) :
    ∃ x:QMW3, actualRationalKummer31 x ∉
      Submodule.span (ZMod 3) ({u,v}:Set (H G31 Geo31 3)) := by
  haveI : Finite QMW3 := Nat.finite_of_card_ne_zero (by
    have hh:=rationalK31_card_lower
    omega)
  let S:=Submodule.span (ZMod 3) ({u,v}:Set (H G31 Geo31 3))
  by_contra hn
  push Not at hn
  let f:QMW3→S := fun x => ⟨actualRationalKummer31 x,hn x⟩
  have hf:Function.Injective f := by
    intro x y he
    exact actualRationalKummer31_injective (congrArg Subtype.val he)
  let sf:(ZMod 3 × ZMod 3)→S := fun t =>
    ⟨t.1 • u+t.2 • v,Submodule.mem_span_pair.mpr ⟨t.1,t.2,rfl⟩⟩
  have hsurj:Function.Surjective sf := by
    intro w
    obtain ⟨a,b,he⟩:=Submodule.mem_span_pair.mp w.property
    exact ⟨(a,b),Subtype.ext he⟩
  haveI : Finite S := Finite.of_surjective sf hsurj
  have hl:=Nat.card_le_card_of_injective f hf
  have hr:=Nat.card_le_card_of_surjective sf hsurj
  rw [Nat.card_prod,Nat.card_zmod] at hr
  norm_num at hr
  have h27:=rationalK31_card_lower
  omega

theorem actualK31_rational_test_outside_seed (u:H G31 Geo31 3) :
    ∃ x:QMW3, actualRationalKummer31 x ∉
      Submodule.span (ZMod 3) ({u}:Set (H G31 Geo31 3)) := by
  obtain ⟨x,hx⟩:=actualK31_rational_test_outside_two u u
  refine ⟨x,?_⟩
  simpa using hx

/-- Any given nonzero continuous seed admits an actual independent
rational test cocycle whose projected evaluation is 0 while the seed
evaluation is 1 on a suitable finite-normal coset in any given residual
coset. No test-point existence or continuity assumption. -/
theorem actualK31_prescribed_seed_rational_test_finite
    (c:C31) (hc:H1π _ c≠0)
    (hcc:LocallyConstantMap G31 T (c:G31→T))
    (l:T→ₗ[ZMod 3] ZMod 3) (hl:l≠0)
    (g:G31) :
    ∃ (x:QMW3) (d:C31),
      H1π _ d=actualRationalKummer31 x ∧
      H1π _ d∉Submodule.span (ZMod 3) ({H1π _ c}:Set (H1 R31)) ∧
      ∃ L:IntermediateField K31 L31,FiniteDimensional K31 L ∧ Normal K31 L ∧
      ∃ n∈actionKernel G31 T,
        ∀ q∈L.fixingSubgroup,n*q∈actionKernel G31 T ∧
          l (GPT62Morning.evalFun c (g*(n*q)))=1 ∧
          l (GPT62Morning.evalFun d (g*(n*q)))=0 := by
  obtain ⟨x,hx⟩:=actualK31_rational_test_outside_seed (H1π _ c)
  have hxd := Kummer31_continuous (rationalK31Quotient x)
  change actualRationalKummer31 x ∈
    (contCocycles G31 Geo31 3).map (H1π R31).hom at hxd
  obtain ⟨d,hdd,hd⟩:=hxd
  change LocallyConstantMap G31 T (d:G31→T) at hdd
  have hdoutside : H1π _ d∉Submodule.span (ZMod 3) ({H1π _ c}:Set (H1 R31)) := by
    change (H1π R31).hom d ∉ _
    rwa [hd]
  have hcoutside : H1π _ c∉Submodule.span (ZMod 3) ({H1π _ d}:Set (H1 R31)) := by
    intro he
    obtain ⟨r,hr⟩:=Submodule.mem_span_singleton.mp he
    have hr0:r≠0 := by
      intro hz
      rw [hz,zero_smul] at hr
      exact hc hr.symm
    apply hdoutside
    apply Submodule.mem_span_singleton.mpr
    refine ⟨r⁻¹,?_⟩
    rw [←hr,smul_smul,inv_mul_cancel₀ hr0,one_smul]
  have hd0:H1π _ d≠0 := by
    intro h
    apply hdoutside
    rw [h]
    exact Submodule.zero_mem _
  obtain ⟨L,hfin,hnorm,n,hn,hsel⟩:=
    GPT62Morning.independent_pair_actual_finite (b:=B) (by norm_num)
      heegner_three_nonsquare c d hcoutside hd0 hcc hdd l hl g 1 0
  exact ⟨x,d,hd,hdoutside,L,hfin,hnorm,n,hn,hsel⟩

#print axioms actualRationalKummer31_injective
#print axioms rationalK31_card_lower
#print axioms actualK31_rational_test_outside_two
#print axioms actualK31_rational_test_outside_seed
#print axioms actualK31_prescribed_seed_rational_test_finite
end
end BSDSeedSaturation
