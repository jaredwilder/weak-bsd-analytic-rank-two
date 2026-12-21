import Mathlib.RepresentationTheory.Homological.ContCohomology.LowDegree

/-!
# Sha campaign, step 2b: H¹ classes are cocycles modulo coboundaries

FormalConjectures' Sha lives in `continuousCohomology 1 A`, an abstract homology object in
`TopModuleCat`. Mathlib builds that category's homology from explicit kernels and cokernels
(`TopModuleCat.isLimitKer`, `TopModuleCat.isColimitCoker`). Reusing that left homology data:

* `classOf`: a degree-1 cocycle ↦ its H¹ class;
* `classOf_surjective`: every H¹ class comes from a cocycle;
* `classOf_eq_zero_iff`: a class is zero iff its cocycle is a coboundary;
* `classOf_add`, `classOf_nsmul`: the class map is additive.

Inventor: Jared Wilder. Built on Mathlib's continuous cohomology (Hill, Yang, Xie).
-/

namespace FullBSDSha

open CategoryTheory Limits TopRep ContRepresentation ContinuousCohomology

variable {k G : Type*} [Ring k] [Group G] [TopologicalSpace k] [TopologicalSpace G]
  [IsTopologicalGroup G] (A : TopRep k G)

set_option allowUnsafeReducibility true in
attribute [local reducible] CategoryTheory.Functor.mapHomologicalComplex

/-- The short complex at degree 1 of the homogeneous cochains. -/
noncomputable abbrev S1 : ShortComplex (TopModuleCat k) := (homogeneousCochains A).sc 1

set_option backward.isDefEq.respectTransparency false in
/-- Mathlib's explicit left homology data for it: kernel of `g`, cokernel of the lift of `f`. -/
noncomputable def D1 : (S1 A).LeftHomologyData :=
  ⟨_, _, _, _, _, TopModuleCat.isLimitKer _, by simp, TopModuleCat.isColimitCoker _⟩

/-- The H¹ class of a degree-1 cocycle. -/
noncomputable def classOf (x : (D1 A).K) : continuousCohomology 1 A :=
  (D1 A).homologyIso.inv ((D1 A).π x)

theorem classOf_surjective : Function.Surjective (classOf A) := by
  intro c
  obtain ⟨x, hx⟩ := TopModuleCat.cokerπ_surjective _ ((D1 A).homologyIso.hom c)
  refine ⟨x, ?_⟩
  have h : (D1 A).π x = (D1 A).homologyIso.hom c := hx
  unfold classOf
  rw [h]
  first
    | exact Iso.hom_inv_id_apply _ _
    | simp

theorem classOf_add (x y : (D1 A).K) : classOf A (x + y) = classOf A x + classOf A y := by
  unfold classOf
  rw [map_add, map_add]
  rfl

theorem classOf_nsmul (n : ℕ) (x : (D1 A).K) : classOf A (n • x) = n • classOf A x := by
  unfold classOf
  rw [map_nsmul, map_nsmul]
  rfl

theorem π_eq_zero_iff (x : (D1 A).K) : (D1 A).π x = 0 ↔ ∃ F, (D1 A).f' F = x := by
  show Submodule.Quotient.mk x = 0 ↔ _
  exact (Submodule.Quotient.mk_eq_zero _).trans Iff.rfl

theorem classOf_eq_zero_iff (x : (D1 A).K) : classOf A x = 0 ↔ ∃ F, (D1 A).f' F = x := by
  rw [← π_eq_zero_iff]
  unfold classOf
  constructor
  · intro h
    have := congrArg (D1 A).homologyIso.hom h
    simp only [Iso.inv_hom_id_apply] at this
    exact this.trans (map_zero (ConcreteCategory.hom (D1 A).homologyIso.hom))
  · intro h
    rw [h]
    exact map_zero (ConcreteCategory.hom (D1 A).homologyIso.inv)

theorem D1_f'_apply (F : (S1 A).X₁) : ((D1 A).f' F).1 = (S1 A).f F := by
  have h := ConcreteCategory.congr_hom (D1 A).f'_i F
  rw [ConcreteCategory.comp_apply] at h
  exact h

end FullBSDSha

#print axioms FullBSDSha.classOf_surjective
#print axioms FullBSDSha.classOf_add
#print axioms FullBSDSha.classOf_nsmul
#print axioms FullBSDSha.classOf_eq_zero_iff
#print axioms FullBSDSha.D1_f'_apply
