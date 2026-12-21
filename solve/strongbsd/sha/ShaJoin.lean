import ShaH1

/-!
# Sha campaign, step 2c: H¹ = continuous crossed homomorphisms modulo principal ones,
# and N-torsion classes lift into M[N]

Joins step 1 (`ShaH1`: cocycles ≃ crossed homomorphisms, coboundaries = principal) with Mathlib's
homology. The short complex is taken with explicit indices, `sc' 0 1 2`, so its maps are literally
`d 0 1` and `d 1 2`, and `homologyIsoSc'` identifies its homology with `continuousCohomology 1`.

* `classOfCrossed`: a continuous crossed homomorphism ↦ its H¹ class (additive);
* `classOfCrossed_surjective`: every H¹ class is the class of a continuous crossed homomorphism;
* `classOfCrossed_eq_zero_iff`: the class is zero iff the crossed homomorphism is principal;
* `torsion_class_lift`: if every element is N-divisible and orbit maps g ↦ g·m are continuous, every
  N-torsion H¹ class is the class of a crossed homomorphism with values in M[N].

Inventor: Jared Wilder. Built on Mathlib's continuous cohomology (Hill, Yang, Xie).
-/

namespace FullBSDSha

open CategoryTheory Limits TopRep ContRepresentation ContinuousCohomology

variable {k G : Type*} [Ring k] [Group G] [TopologicalSpace k] [TopologicalSpace G]
  [IsTopologicalGroup G] (A : TopRep k G)

set_option allowUnsafeReducibility true in
attribute [local reducible] CategoryTheory.Functor.mapHomologicalComplex

/-- The degree-1 short complex with explicit indices: `d 0 1` then `d 1 2`. -/
noncomputable abbrev T1 : ShortComplex (TopModuleCat k) := (homogeneousCochains A).sc' 0 1 2

set_option backward.isDefEq.respectTransparency false in
noncomputable def E1 : (T1 A).LeftHomologyData :=
  ⟨_, _, _, _, _, TopModuleCat.isLimitKer _, by simp, TopModuleCat.isColimitCoker _⟩

/-- H¹ in Mathlib's sense is the homology of `T1`. -/
noncomputable def h1Iso : continuousCohomology 1 A ≅ (T1 A).homology :=
  (homogeneousCochains A).homologyIsoSc' 0 1 2 (by simp) (by simp)

/-- The H¹ class of a cocycle in `ker (d 1 2)`. -/
noncomputable def classK (x : (E1 A).K) : continuousCohomology 1 A :=
  (h1Iso A).inv ((E1 A).homologyIso.inv ((E1 A).π x))

theorem classK_surjective : Function.Surjective (classK A) := by
  intro c
  obtain ⟨x, hx⟩ := TopModuleCat.cokerπ_surjective _
    ((E1 A).homologyIso.hom ((h1Iso A).hom c))
  refine ⟨x, ?_⟩
  have h : (E1 A).π x = (E1 A).homologyIso.hom ((h1Iso A).hom c) := hx
  unfold classK
  rw [h]
  simp only [Iso.hom_inv_id_apply]

theorem classK_add (x y : (E1 A).K) : classK A (x + y) = classK A x + classK A y := by
  unfold classK
  rw [map_add, map_add, map_add]

theorem classK_sub (x y : (E1 A).K) : classK A (x - y) = classK A x - classK A y := by
  unfold classK
  rw [map_sub, map_sub, map_sub]

theorem classK_nsmul (n : ℕ) (x : (E1 A).K) : classK A (n • x) = n • classK A x := by
  unfold classK
  rw [map_nsmul, map_nsmul, map_nsmul]

theorem E1_π_eq_zero_iff (x : (E1 A).K) : (E1 A).π x = 0 ↔ ∃ F, (E1 A).f' F = x := by
  show Submodule.Quotient.mk x = 0 ↔ _
  exact (Submodule.Quotient.mk_eq_zero _).trans Iff.rfl

theorem classK_eq_zero_iff (x : (E1 A).K) : classK A x = 0 ↔ ∃ F, (E1 A).f' F = x := by
  rw [← E1_π_eq_zero_iff]
  unfold classK
  constructor
  · intro h
    have h1 := congrArg (h1Iso A).hom h
    simp only [Iso.inv_hom_id_apply] at h1
    have h2 := congrArg (E1 A).homologyIso.hom
      (h1.trans (map_zero (ConcreteCategory.hom (h1Iso A).hom)))
    simp only [Iso.inv_hom_id_apply] at h2
    exact h2.trans (map_zero (ConcreteCategory.hom (E1 A).homologyIso.hom))
  · intro h
    rw [h, map_zero (ConcreteCategory.hom (E1 A).homologyIso.inv)]
    exact map_zero (ConcreteCategory.hom (h1Iso A).inv)

theorem E1_f'_apply (F : (T1 A).X₁) : ((E1 A).f' F).1 = (T1 A).f F := by
  have h := ConcreteCategory.congr_hom (E1 A).f'_i F
  rw [ConcreteCategory.comp_apply] at h
  exact h

/-- The H¹ class of a continuous crossed homomorphism. -/
noncomputable def classOfCrossed (f : crossedHoms A) : continuousCohomology 1 A :=
  classK A ((kerD1Equiv A).symm f)

theorem classOfCrossed_surjective : Function.Surjective (classOfCrossed A) := by
  intro c
  obtain ⟨x, rfl⟩ := classK_surjective A c
  exact ⟨kerD1Equiv A x, congrArg (classK A) ((kerD1Equiv A).symm_apply_apply x)⟩

theorem classOfCrossed_sub (f f' : crossedHoms A) :
    classOfCrossed A (f - f') = classOfCrossed A f - classOfCrossed A f' := by
  unfold classOfCrossed
  rw [map_sub]
  exact classK_sub A _ _

theorem classOfCrossed_nsmul (n : ℕ) (f : crossedHoms A) :
    classOfCrossed A (n • f) = n • classOfCrossed A f := by
  unfold classOfCrossed
  rw [map_nsmul]
  exact classK_nsmul A n _

theorem kerD1Equiv_symm_one (f : crossedHoms A) :
    ((kerD1Equiv A).symm f).1.1 1 = f.1 := by
  have := congrArg Subtype.val ((kerD1Equiv A).apply_symm_apply f)
  exact this

/-- **The class of a crossed homomorphism is zero iff it is principal.** -/
theorem classOfCrossed_eq_zero_iff (f : crossedHoms A) :
    classOfCrossed A f = 0 ↔ ∃ m : A, ∀ g : G, f.1 g = A.ρ g m - m := by
  unfold classOfCrossed
  refine (classK_eq_zero_iff A _).trans ?_
  set x := (kerD1Equiv A).symm f with hx
  have key : (∃ F, (E1 A).f' F = x) ↔ ∃ F, ((homogeneousCochains A).d 0 1).hom F = x.1 := by
    constructor
    · rintro ⟨F, hF⟩
      exact ⟨F, by rw [← hF, E1_f'_apply]; rfl⟩
    · rintro ⟨F, hF⟩
      exact ⟨F, Subtype.ext ((E1_f'_apply A F).trans hF)⟩
  rw [key, mem_range_d0_iff, kerD1Equiv_symm_one]
  exact ⟨fun h => h.2, fun h => ⟨x.2, h⟩⟩

/-- The principal crossed homomorphism of m, when its orbit map is continuous. -/
def principal (m : A) (hm : Continuous fun g : G => A.ρ g m) : crossedHoms A :=
  ⟨⟨fun g => A.ρ g m - m, hm.sub continuous_const⟩, fun g h => by
    show A.ρ (g * h) m - m = (A.ρ g m - m) + A.ρ g (A.ρ h m - m)
    rw [map_sub, map_mul, ContinuousLinearMap.mul_apply]; abel⟩

theorem classOfCrossed_principal (m : A) (hm : Continuous fun g : G => A.ρ g m) :
    classOfCrossed A (principal A m hm) = 0 :=
  (classOfCrossed_eq_zero_iff A _).2 ⟨m, fun _ => rfl⟩

/-- **N-torsion H¹ classes lift into M[N].** -/
theorem torsion_class_lift (n : ℕ) (hdiv : ∀ m : A, ∃ m' : A, n • m' = m)
    (hcont : ∀ m : A, Continuous fun g : G => A.ρ g m)
    (c : continuousCohomology 1 A) (hc : n • c = 0) :
    ∃ f : crossedHoms A, classOfCrossed A f = c ∧ ∀ g : G, n • f.1 g = 0 := by
  obtain ⟨f, rfl⟩ := classOfCrossed_surjective A c
  rw [← classOfCrossed_nsmul, classOfCrossed_eq_zero_iff] at hc
  obtain ⟨m, hm⟩ := hc
  obtain ⟨m', hm'⟩ := hdiv m
  refine ⟨f - principal A m' (hcont m'), ?_, fun g => ?_⟩
  · rw [classOfCrossed_sub, classOfCrossed_principal, sub_zero]
  · show n • (f.1 g - (A.ρ g m' - m')) = 0
    have h := hm g
    have : n • f.1 g = A.ρ g m - m := by simpa using h
    rw [smul_sub, smul_sub, ← map_nsmul (A.ρ g) n m', hm', this, sub_self]

end FullBSDSha

#print axioms FullBSDSha.classK_surjective
#print axioms FullBSDSha.classK_eq_zero_iff
#print axioms FullBSDSha.classOfCrossed_surjective
#print axioms FullBSDSha.classOfCrossed_eq_zero_iff
#print axioms FullBSDSha.classOfCrossed_sub
#print axioms FullBSDSha.classOfCrossed_nsmul
#print axioms FullBSDSha.torsion_class_lift
