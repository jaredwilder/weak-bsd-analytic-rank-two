-- MACHINE-GAP: python -m oracle.sequitur attack --fearless oracle/evidence/solve-strongbsd-20261221/LC34a_fullBSD_Q.lean -> NO_KERNEL in 12 s (its Lean pool box 67428895 is deleted); fired through the Frontier Formalizer's offense_probe.py ask on the live campaign box 67380529
import OAI.NumberTheory.ShaCohomology

open CategoryTheory TopRep ContinuousCohomology

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] {X : TopRep ℤ G}

/-- the homogeneous 1-cochain of a continuous map f : G -> X: c(x)(y) = f y - f x. -/
def crossedCochainFun (f : C(G, X)) : C(G, C(G, X)) :=
  ⟨fun x => f - ContinuousMap.const G (f x),
    continuous_const.sub (ContinuousMap.continuous_const'.comp f.continuous)⟩

@[simp] theorem crossedCochainFun_apply (f : C(G, X)) (x y : G) :
    crossedCochainFun f x y = f y - f x := rfl

/-- invariance of that cochain under the coinduced action, for a crossed homomorphism f:
rho g (c (g^-1 x) (g^-1 y)) = c x y. -/
theorem crossedCochain_invariant (f : C(G, X)) (hf : ∀ g h : G, f (g * h) = f g + X.ρ g (f h))
    (g x y : G) :
    X.ρ g (crossedCochainFun f (g⁻¹ * x) (g⁻¹ * y)) = crossedCochainFun f x y := by
  simp only [crossedCochainFun_apply, map_sub]
  have hx := hf g (g⁻¹ * x)
  have hy := hf g (g⁻¹ * y)
  rw [mul_inv_cancel_left] at hx hy
  rw [show X.ρ g (f (g⁻¹ * y)) = f y - f g by rw [hy]; abel,
    show X.ρ g (f (g⁻¹ * x)) = f x - f g by rw [hx]; abel]
  abel

theorem d_two_apply' (c : TopRep.resolutionX X 2) (x g h : G) :
    ((TopRep.d X 2).hom c) x g h = c g h - (c x h - c x g) := rfl

/-- the cochain of any map f : G -> X is killed by d (it is a coboundary-shaped cochain). -/
theorem d_crossedCochain (f : C(G, X)) (x g h : G) :
    ((TopRep.d X 2).hom (crossedCochainFun f : TopRep.resolutionX X 2)) x g h = 0 := by
  rw [d_two_apply']
  simp only [crossedCochainFun_apply]
  abel


section Cyc
open CategoryTheory.Limits
universe w

theorem cycles_onto_kernel' (C : CochainComplex (TopModuleCat.{w} ℤ) ℕ) (x : C.X 1) (hx : (C.d 1 2).hom x = 0) :
    ∃ z, (C.iCycles 1).hom z = x := by
  let a := C.cyclesIsKernel 1 2 (by simp)
  let b := TopModuleCat.isLimitKer (C.d 1 2)
  let e := a.conePointUniqueUpToIso b
  have h : e.hom ≫ TopModuleCat.kerι (C.d 1 2) = C.iCycles 1 :=
    a.conePointUniqueUpToIso_hom_comp b WalkingParallelPair.zero
  refine ⟨e.inv.hom ⟨x, LinearMap.mem_ker.mpr hx⟩, ?_⟩
  have hc := ConcreteCategory.congr_hom h (e.inv.hom ⟨x, LinearMap.mem_ker.mpr hx⟩)
  rw [← hc, ConcreteCategory.comp_apply, Iso.inv_hom_id_apply]
  rfl

end Cyc

/-- every continuous crossed homomorphism f : G -> X is the eval of a library 1-cocycle. -/
theorem exists_cocycle_of_crossed (f : C(G, X)) (hf : ∀ g h : G, f (g * h) = f g + X.ρ g (f h)) :
    ∃ z : cocycles X 1, ∀ g, OAI.NumberTheory.ShaCohomology.eval z g = f g := by
  let c0 : (homogeneousCochains X).X 1 := ⟨crossedCochainFun f, fun g => by
    ext x y
    exact crossedCochain_invariant f hf g x y⟩
  have hd : ((homogeneousCochains X).d 1 2).hom c0 = 0 := by
    apply Subtype.ext
    rw [homogeneousCochains.d_apply]
    ext x g h
    exact d_crossedCochain f x g h
  obtain ⟨z, hz⟩ := cycles_onto_kernel' _ c0 hd
  refine ⟨z, fun g => ?_⟩
  have h1 : f 1 = 0 := by
    have h := hf 1 1
    rw [mul_one, show X.ρ 1 (f 1) = f 1 by simp] at h
    exact add_eq_left.mp h.symm
  show (((homogeneousCochains X).iCycles 1).hom z).val 1 g = f g
  rw [hz]
  show f g - f 1 = f g
  rw [h1, sub_zero]

#print axioms exists_cocycle_of_crossed
