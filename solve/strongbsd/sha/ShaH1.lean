import Mathlib.RepresentationTheory.Homological.ContCohomology.LowDegree

/-!
# Sha campaign, step 1: continuous H¹ by crossed homomorphisms

FormalConjectures defines the Tate–Shafarevich group inside Mathlib's continuous cohomology
`continuousCohomology 1 A`, the homology of the homogeneous cochain complex. Mathlib does not yet
describe H¹ by cocycles. This file does it for degree 1:

* `d1_apply`: the degree-1 differential, explicitly:
  (dΦ)(x)(y)(z) = Φ(y)(z) − Φ(x)(z) + Φ(x)(y);
* `kerD1Equiv`: degree-1 cocycles ≃ₗ continuous crossed homomorphisms f(gh) = f(g) + g·f(h),
  via Φ ↦ Φ(1);
* `mem_range_d0_iff`: a cocycle is a coboundary iff its crossed homomorphism is principal,
  f(g) = g·m − m.

Inventor: Jared Wilder. Built on Mathlib's continuous cohomology (Hill, Yang, Xie).
-/

namespace FullBSDSha

open CategoryTheory TopRep ContRepresentation ContinuousCohomology

variable {k G : Type*} [Ring k] [Group G] [TopologicalSpace k] [TopologicalSpace G]
  [IsTopologicalGroup G] (X : TopRep k G)

set_option allowUnsafeReducibility true in
attribute [local reducible] CategoryTheory.Functor.mapHomologicalComplex

/-- The degree-1 differential of the homogeneous cochain complex, explicitly. -/
theorem d1_apply (σ : (homogeneousCochains X).X 1) (x y z : G) :
    (((homogeneousCochains X).d 1 2).hom σ).1 x y z = σ.1 y z - σ.1 x z + σ.1 x y := by
  rw [homogeneousCochains.d_apply X 1 σ]
  simp [d_succ, hom_sub, ContIntertwiningMap.sub_apply, d_zero]
  abel

theorem mem_ker_d1_iff (σ : (homogeneousCochains X).X 1) :
    σ ∈ ((homogeneousCochains X).d 1 2).hom.ker ↔
      ∀ x y z : G, σ.1 y z - σ.1 x z + σ.1 x y = 0 := by
  rw [LinearMap.mem_ker]
  constructor
  · intro h x y z
    rw [← d1_apply]
    have := congrArg (fun τ : (homogeneousCochains X).X 2 => τ.1 x y z) h
    simpa using this
  · intro h
    apply Subtype.ext
    ext x y z
    refine (d1_apply X σ x y z).trans ?_
    simpa using h x y z

/-- Invariance of a homogeneous 1-cochain, unwound. -/
theorem cochain1_invariant (σ : (homogeneousCochains X).X 1) (g x y : G) :
    X.ρ g (σ.1 x y) = σ.1 (g * x) (g * y) := by
  have h := DFunLike.ext_iff.1 (DFunLike.ext_iff.1 ((mem_invariants _).1 σ.2 g) (g * x)) (g * y)
  simpa [mul_assoc] using h

/-- Continuous crossed homomorphisms `f(gh) = f(g) + g·f(h)`. -/
def crossedHoms : Submodule k C(G, X) where
  carrier := {f | ∀ g h, f (g * h) = f g + X.ρ g (f h)}
  add_mem' {f f'} hf hf' g h := by
    simp only [ContinuousMap.add_apply, hf g h, hf' g h, map_add]; abel
  zero_mem' g h := by simp
  smul_mem' c f hf g h := by
    simp only [ContinuousMap.smul_apply, hf g h, smul_add, map_smul]

theorem crossedHom_one {f : C(G, X)} (hf : f ∈ crossedHoms X) : f 1 = 0 := by
  have h := hf 1 1
  simp only [mul_one, map_one, ContinuousLinearMap.one_apply] at h
  have : f 1 + f 1 = f 1 + 0 := by rw [add_zero]; exact h.symm
  exact add_left_cancel this

/-- The homogeneous 1-cochain of a crossed homomorphism: Φ(x)(y) = f(y) − f(x). -/
def cochainOf (f : C(G, X)) : C(G, C(G, X)) where
  toFun x := f - ContinuousMap.const G (f x)
  continuous_toFun := continuous_const.sub (ContinuousMap.continuous_const'.comp f.continuous)

theorem cochainOf_apply (f : C(G, X)) (x y : G) : cochainOf X f x y = f y - f x := rfl

theorem cochainOf_invariant {f : C(G, X)} (hf : f ∈ crossedHoms X) :
    cochainOf X f ∈ ((resolution' X).X 1).ρ.invariants := by
  rw [mem_invariants]
  intro g
  ext x y
  show X.ρ g (cochainOf X f (g⁻¹ * x) (g⁻¹ * y)) = cochainOf X f x y
  rw [cochainOf_apply, cochainOf_apply, map_sub]
  have hy := hf g (g⁻¹ * y)
  have hx := hf g (g⁻¹ * x)
  rw [mul_inv_cancel_left] at hx hy
  rw [show X.ρ g (f (g⁻¹ * y)) = f y - f g by rw [hy]; abel,
    show X.ρ g (f (g⁻¹ * x)) = f x - f g by rw [hx]; abel]
  abel

/-- **Degree-1 cocycles are continuous crossed homomorphisms** (Φ ↦ Φ(1)). -/
noncomputable def kerD1Equiv :
    ((homogeneousCochains X).d 1 2).hom.ker ≃ₗ[k] crossedHoms X where
  toFun σ := ⟨σ.1.1 1, fun g h => by
    have hc := (mem_ker_d1_iff X σ.1).1 σ.2
    have hi := cochain1_invariant X σ.1 g 1 h
    have e1 := hc 1 g (g * h)
    have e2 := hc 1 1 h
    have e3 := hc 1 1 1
    rw [mul_one] at hi
    have h11 : σ.1.1 1 1 = 0 := by
      have := hc 1 1 1; abel_nf at this; simpa using this
    have hx : ∀ x y, σ.1.1 x y = σ.1.1 1 y - σ.1.1 1 x := fun x y => by
      have := hc 1 x y; rw [← sub_eq_zero]; rw [← this]; abel
    rw [hx 1 h, h11, sub_zero] at hi
    rw [hx g (g * h)] at hi
    rw [hi]; abel⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun f := ⟨⟨cochainOf X f.1, cochainOf_invariant X f.2⟩, by
    rw [mem_ker_d1_iff]
    intro x y z
    simp only [cochainOf_apply]
    abel⟩
  left_inv σ := by
    apply Subtype.ext; apply Subtype.ext
    ext x y
    have hc := (mem_ker_d1_iff X σ.1).1 σ.2
    show cochainOf X (σ.1.1 1) x y = σ.1.1 x y
    rw [cochainOf_apply]
    have := hc 1 x y
    symm
    rw [← sub_eq_zero, ← this]; abel
  right_inv f := by
    apply Subtype.ext
    ext y
    show cochainOf X f.1 1 y = f.1 y
    rw [cochainOf_apply, crossedHom_one X f.2, sub_zero]

/-- **Coboundaries are the principal crossed homomorphisms** g ↦ g·m − m. -/
theorem mem_range_d0_iff (σ : (homogeneousCochains X).X 1) :
    (∃ F, ((homogeneousCochains X).d 0 1).hom F = σ) ↔
      σ ∈ ((homogeneousCochains X).d 1 2).hom.ker ∧
        ∃ m : X, ∀ g : G, σ.1 1 g = X.ρ g m - m := by
  constructor
  · rintro ⟨F, rfl⟩
    have hdd : ((homogeneousCochains X).d 1 2).hom (((homogeneousCochains X).d 0 1).hom F) = 0 := by
      have h := (homogeneousCochains X).d_comp_d 0 1 2
      exact congrArg (fun φ => φ.hom F) h
    refine ⟨LinearMap.mem_ker.mpr hdd, F.1 1, fun g => ?_⟩
    rw [homogeneousCochains.d_apply X 0 F]
    simp [d_succ, hom_sub, ContIntertwiningMap.sub_apply, d_zero]
    have h := DFunLike.ext_iff.1 ((mem_invariants _).1 F.2 g) g
    simp only [coind₁_apply_apply, inv_mul_cancel] at h
    rw [← h]
  · rintro ⟨hker, m, hm⟩
    have hc := (mem_ker_d1_iff X σ).1 hker
    have hx : ∀ x y, σ.1 x y = σ.1 1 y - σ.1 1 x := fun x y => by
      have := hc 1 x y; rw [← sub_eq_zero]; rw [← this]; abel
    let F : C(G, X) := ⟨fun g => σ.1 1 g + m, (σ.1 1).continuous.add continuous_const⟩
    have hF : F ∈ ((resolution' X).X 0).ρ.invariants := by
      rw [mem_invariants]
      intro g
      ext x
      show X.ρ g (σ.1 1 (g⁻¹ * x) + m) = σ.1 1 x + m
      rw [hm, hm, sub_add_cancel, sub_add_cancel, ← ContinuousLinearMap.mul_apply, ← map_mul,
        mul_inv_cancel_left]
    refine ⟨⟨F, hF⟩, ?_⟩
    apply Subtype.ext
    ext x y
    rw [homogeneousCochains.d_apply X 0 ⟨F, hF⟩]
    simp [d_succ, hom_sub, ContIntertwiningMap.sub_apply, d_zero, F]
    rw [hx x y]

end FullBSDSha

#print axioms FullBSDSha.d1_apply
#print axioms FullBSDSha.mem_ker_d1_iff
#print axioms FullBSDSha.cochain1_invariant
#print axioms FullBSDSha.crossedHom_one
#print axioms FullBSDSha.cochainOf_invariant
#print axioms FullBSDSha.kerD1Equiv
#print axioms FullBSDSha.mem_range_d0_iff
