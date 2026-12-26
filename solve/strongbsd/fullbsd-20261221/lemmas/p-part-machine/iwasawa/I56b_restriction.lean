-- MACHINE-GAP: python -m oracle.sequitur attack --fearless oracle/evidence/solve-strongbsd-20261221/LC34a_fullBSD_Q.lean -> NO_KERNEL in 12 s (its Lean pool box 67428895 is deleted); fired through the Frontier Formalizer's offense_probe.py ask on the live campaign box 67380529
import OAI.NumberTheory.ShaCohomology
import OAI.NumberTheory.ShaFiniteness.Comparator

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


section KummerOnE
open IntermediateField

variable {K : Type} [Field K]

/-- the Galois elements fixing two given algebraic numbers form an open set of the absolute Galois
group (Krull topology): it contains the fixing group of the finite extension they generate. -/
theorem fix_pair_isOpen (x y : AlgebraicClosure K) :
    IsOpen {σ : AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K | σ x = x ∧ σ y = y} := by
  set L : IntermediateField K (AlgebraicClosure K) := IntermediateField.adjoin K {x, y} with hL
  haveI : FiniteDimensional K L := by
    rw [hL]
    exact IntermediateField.finiteDimensional_adjoin (fun z _ => Algebra.IsIntegral.isIntegral z)
  have hopen : IsOpen (L.fixingSubgroup : Set (AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K)) :=
    IntermediateField.fixingSubgroup_isOpen L
  have hxL : x ∈ L := IntermediateField.subset_adjoin K _ (by simp)
  have hyL : y ∈ L := IntermediateField.subset_adjoin K _ (by simp)
  rw [isOpen_iff_forall_mem_open]
  intro σ hσ
  refine ⟨(fun τ => σ * τ) '' (L.fixingSubgroup : Set _), ?_, (Homeomorph.mulLeft σ).isOpenMap _ hopen,
    ⟨1, L.fixingSubgroup.one_mem, mul_one σ⟩⟩
  rintro _ ⟨τ, hτ, rfl⟩
  have hτx : τ x = x := (IntermediateField.mem_fixingSubgroup_iff L τ).mp hτ x hxL
  have hτy : τ y = y := (IntermediateField.mem_fixingSubgroup_iff L τ).mp hτ y hyL
  refine ⟨?_, ?_⟩
  · show σ (τ x) = x
    rw [hτx]; exact hσ.1
  · show σ (τ y) = y
    rw [hτy]; exact hσ.2


/-- orbit maps of a representation into a discrete module are continuous once the stabilizer is open. -/
theorem rep_orbit_continuous {G X : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [AddCommGroup X] [TopologicalSpace X] [DiscreteTopology X] (ρ : G →* AddMonoid.End X) (P : X)
    (hU : IsOpen {σ : G | ρ σ P = P}) : Continuous (fun σ : G => ρ σ P) := by
  rw [continuous_discrete_rng]
  intro y
  rw [isOpen_iff_forall_mem_open]
  intro g hg
  refine ⟨(fun u => g * u) '' {σ : G | ρ σ P = P}, ?_, (Homeomorph.mulLeft g).isOpenMap _ hU,
    ⟨1, by simp, mul_one g⟩⟩
  rintro _ ⟨u, hu, rfl⟩
  show ρ (g * u) P = y
  rw [map_mul]
  show ρ g (ρ u P) = y
  rw [show ρ u P = P from hu]
  exact hg

open scoped Classical in
open WeierstrassCurve.Affine in
/-- the stabilizer of a geometric point of E/Q is open in Gal(Qbar/Q). -/
theorem point_stabilizer_isOpen (E : WeierstrassCurve.Affine K) (P : (E⁄(AlgebraicClosure K)).Point) :
    IsOpen {σ : Field.absoluteGaloisGroup K | Point.map (W' := E) σ.toAlgHom P = P} := by
  rcases P with _ | ⟨x, y, h⟩
  · convert isOpen_univ using 1
    ext σ
    exact ⟨fun _ => trivial, fun _ => rfl⟩
  · have : {σ : Field.absoluteGaloisGroup K | Point.map (W' := E) σ.toAlgHom (Point.some x y h) = Point.some x y h} =
        {σ : AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K | σ x = x ∧ σ y = y} := by
      ext σ
      simp only [Point.map_some, Set.mem_setOf_eq, Point.some.injEq]
      rfl
    rw [this]
    exact fix_pair_isOpen x y


open scoped Classical in
/-- the Kummer cocycle of E/Q on the library's own Galois module: for any geometric point P,
sigma |-> sigma P - P is the eval of a continuous 1-cocycle of E.galoisRepresentation (the module
on which the library's Tate-Shafarevich group is defined). -/
theorem kummer_cocycle_E (E : WeierstrassCurve.Affine K) (P : E.galoisRepresentation) :
    ∃ z : cocycles E.galoisRepresentation 1, ∀ σ,
      OAI.NumberTheory.ShaCohomology.eval z σ = E.galoisRepresentation.ρ σ P - P := by
  letI : DiscreteTopology E.galoisRepresentation := ⟨rfl⟩
  have hU : IsOpen {σ : Field.absoluteGaloisGroup K | E.galoisRepresentation.ρ σ P = P} := point_stabilizer_isOpen E P
  have hc : Continuous (fun σ : Field.absoluteGaloisGroup K => E.galoisRepresentation.ρ σ P) := by
    rw [continuous_discrete_rng]
    intro y
    rw [isOpen_iff_forall_mem_open]
    intro g hg
    refine ⟨(fun u => g * u) '' {σ : Field.absoluteGaloisGroup K | E.galoisRepresentation.ρ σ P = P}, ?_,
      (Homeomorph.mulLeft g).isOpenMap _ hU, ⟨1, by simp, mul_one g⟩⟩
    rintro _ ⟨u, hu, rfl⟩
    show E.galoisRepresentation.ρ (g * u) P = y
    rw [map_mul]
    show E.galoisRepresentation.ρ g (E.galoisRepresentation.ρ u P) = y
    rw [show E.galoisRepresentation.ρ u P = P from hu]
    exact hg
  let f : C(Field.absoluteGaloisGroup K, E.galoisRepresentation) := ⟨fun σ => E.galoisRepresentation.ρ σ P - P, hc.sub continuous_const⟩
  have hf : ∀ g h : Field.absoluteGaloisGroup K, f (g * h) = f g + E.galoisRepresentation.ρ g (f h) := by
    intro g h
    show E.galoisRepresentation.ρ (g * h) P - P = (E.galoisRepresentation.ρ g P - P) + E.galoisRepresentation.ρ g (E.galoisRepresentation.ρ h P - P)
    rw [map_mul]
    show E.galoisRepresentation.ρ g (E.galoisRepresentation.ρ h P) - P = (E.galoisRepresentation.ρ g P - P) + E.galoisRepresentation.ρ g (E.galoisRepresentation.ρ h P - P)
    rw [map_sub]
    abel
  obtain ⟨z, hz⟩ := exists_cocycle_of_crossed f hf
  exact ⟨z, fun σ => hz σ⟩


open scoped Classical in
/-- the n-torsion of E(Qbar) as an additive subgroup. -/
def torsionSub (E : WeierstrassCurve.Affine K) (n : ℕ) : Submodule ℤ E.galoisRepresentation where
  carrier := {P | n • P = 0}
  add_mem' := by
    intro a b ha hb
    simp only [Set.mem_setOf_eq] at *
    rw [smul_add, ha, hb, add_zero]
  zero_mem' := by simp
  smul_mem' := by
    intro c a ha
    simp only [Set.mem_setOf_eq] at *
    rw [smul_comm, ha, smul_zero]

open scoped Classical in
theorem torsionSub_stable (E : WeierstrassCurve.Affine K) (n : ℕ) (σ : Field.absoluteGaloisGroup K)
    (P : E.galoisRepresentation) (hP : P ∈ torsionSub E n) :
    E.galoisRepresentation.ρ σ P ∈ torsionSub E n := by
  show n • E.galoisRepresentation.ρ σ P = 0
  have h : n • P = 0 := hP
  rw [← map_nsmul, h, map_zero]

open scoped Classical in
/-- the Kummer cocycle takes values in E[n]: for c fixed by the Galois group and n P = c,
n (sigma P - P) = sigma c - c = 0. -/
theorem kummer_values_torsion (E : WeierstrassCurve.Affine K) (n : ℕ) (c P : E.galoisRepresentation)
    (hc : ∀ σ : Field.absoluteGaloisGroup K, E.galoisRepresentation.ρ σ c = c) (hP : n • P = c)
    (σ : Field.absoluteGaloisGroup K) :
    E.galoisRepresentation.ρ σ P - P ∈ torsionSub E n := by
  show n • (E.galoisRepresentation.ρ σ P - P) = 0
  rw [smul_sub, ← map_nsmul, hP, hc σ, sub_self]


open scoped Classical in
local instance torsionTop (E : WeierstrassCurve.Affine K) (n : ℕ) :
    TopologicalSpace (torsionSub E n) := ⊥

open scoped Classical in
local instance torsionDisc (E : WeierstrassCurve.Affine K) (n : ℕ) :
    DiscreteTopology (torsionSub E n) := ⟨rfl⟩

open scoped Classical in
/-- E[n] as a continuous Galois representation (discrete, restricted action). -/
noncomputable abbrev torsionRep (E : WeierstrassCurve.Affine K) (n : ℕ) :
    TopRep ℤ (Field.absoluteGaloisGroup K) := .of <|
  .ofMonoidHom {
    toFun σ := { __ := ((E.galoisRepresentation.ρ σ).toLinearMap.restrict
      (fun P hP => torsionSub_stable E n σ P hP)) }
    map_one' := by
      ext P
      show E.galoisRepresentation.ρ 1 P.1 = P.1
      rw [map_one]
      rfl
    map_mul' σ τ := by
      ext P
      show E.galoisRepresentation.ρ (σ * τ) P.1 = E.galoisRepresentation.ρ σ (E.galoisRepresentation.ρ τ P.1)
      rw [map_mul]
      rfl }

open scoped Classical in
/-- **The Kummer class of a rational point**: for c fixed by Gal(Qbar/Q) and P with n P = c, the
cocycle sigma |-> sigma P - P is a continuous 1-cocycle of E[n] (torsionRep). -/
theorem kummer_class (E : WeierstrassCurve.Affine K) (n : ℕ) (c P : E.galoisRepresentation)
    (hc : ∀ σ : Field.absoluteGaloisGroup K, E.galoisRepresentation.ρ σ c = c) (hP : n • P = c) :
    ∃ z : cocycles (torsionRep E n) 1, ∀ σ,
      ((OAI.NumberTheory.ShaCohomology.eval z σ : torsionSub E n) : E.galoisRepresentation) =
        E.galoisRepresentation.ρ σ P - P := by
  letI : DiscreteTopology E.galoisRepresentation := ⟨rfl⟩
  have hU : IsOpen {σ : Field.absoluteGaloisGroup K | E.galoisRepresentation.ρ σ P = P} :=
    point_stabilizer_isOpen E P
  have hc0 : Continuous (fun σ : Field.absoluteGaloisGroup K => E.galoisRepresentation.ρ σ P) := by
    rw [continuous_discrete_rng]
    intro y
    rw [isOpen_iff_forall_mem_open]
    intro g hg
    refine ⟨(fun u => g * u) '' {σ : Field.absoluteGaloisGroup K | E.galoisRepresentation.ρ σ P = P},
      ?_, (Homeomorph.mulLeft g).isOpenMap _ hU, ⟨1, by simp, mul_one g⟩⟩
    rintro _ ⟨u, hu, rfl⟩
    show E.galoisRepresentation.ρ (g * u) P = y
    rw [map_mul]
    show E.galoisRepresentation.ρ g (E.galoisRepresentation.ρ u P) = y
    rw [show E.galoisRepresentation.ρ u P = P from hu]
    exact hg
  letI : DiscreteTopology (torsionRep E n) := ⟨rfl⟩
  let g0 : Field.absoluteGaloisGroup K → torsionSub E n := fun σ =>
    ⟨E.galoisRepresentation.ρ σ P - P, kummer_values_torsion E n c P hc hP σ⟩
  have hg0 : Continuous (fun σ => (g0 σ : torsionRep E n)) := by
    rw [continuous_discrete_rng]
    intro y
    have hpre : (fun σ => (g0 σ : torsionRep E n)) ⁻¹' {y} =
        (fun σ => E.galoisRepresentation.ρ σ P - P) ⁻¹' {((y : torsionSub E n) : E.galoisRepresentation)} := by
      ext σ
      simp only [Set.mem_preimage, Set.mem_singleton_iff]
      constructor
      · intro h; rw [← h]
      · intro h; exact Subtype.ext h
    rw [hpre]
    exact (hc0.sub continuous_const).isOpen_preimage _ (isOpen_discrete _)
  let f : C(Field.absoluteGaloisGroup K, torsionRep E n) := ⟨fun σ => (g0 σ : torsionRep E n), hg0⟩
  have hf : ∀ g h : Field.absoluteGaloisGroup K, f (g * h) = f g + (torsionRep E n).ρ g (f h) := by
    intro g h
    refine @Subtype.ext _ (fun x => x ∈ torsionSub E n) _ _ ?_
    show E.galoisRepresentation.ρ (g * h) P - P =
      (E.galoisRepresentation.ρ g P - P) + E.galoisRepresentation.ρ g (E.galoisRepresentation.ρ h P - P)
    rw [map_mul]
    show E.galoisRepresentation.ρ g (E.galoisRepresentation.ρ h P) - P =
      (E.galoisRepresentation.ρ g P - P) + E.galoisRepresentation.ρ g (E.galoisRepresentation.ρ h P - P)
    rw [map_sub]
    abel
  obtain ⟨z, hz⟩ := exists_cocycle_of_crossed f hf
  refine ⟨z, fun σ => ?_⟩
  rw [hz σ]
  rfl


open scoped Classical in
local instance pointsTop (E : WeierstrassCurve.Affine K) :
    TopologicalSpace (E.baseChange (AlgebraicClosure K)).Point := ⊥

open scoped Classical in
local instance pointsDisc (E : WeierstrassCurve.Affine K) :
    DiscreteTopology (E.baseChange (AlgebraicClosure K)).Point := ⟨rfl⟩

open scoped Classical in
/-- the inclusion E[n] -> E(Qbar) as a morphism of continuous Galois representations
(restricted along the identity, the form ContinuousCohomology.map takes). -/
noncomputable def torsionIncl (E : WeierstrassCurve.Affine K) (n : ℕ) :
    TopRep.res (ContinuousMonoidHom.id (Field.absoluteGaloisGroup K)).toMonoidHom (torsionRep E n) ⟶
      E.galoisRepresentation :=
  TopRep.ofHom
    { toContinuousLinearMap := ⟨(torsionSub E n).subtype, continuous_of_discreteTopology⟩
      isIntertwining' := fun g => by
        ext P
        rfl }

open scoped Classical in
/-- **Kummer classes lie in the Selmer group**: the image of the Kummer class of c in
H^1(G_Q, E(Qbar)) is zero (it is the coboundary of P), so it lies in the library's Sha and the class
is in Sel_n = preimage of Sha. -/
theorem kummer_class_maps_to_zero (E : WeierstrassCurve.Affine K) (n : ℕ) (c P : E.galoisRepresentation)
    (hc : ∀ σ : Field.absoluteGaloisGroup K, E.galoisRepresentation.ρ σ c = c) (hP : n • P = c) :
    ∃ z : cocycles (torsionRep E n) 1,
      (∀ σ, ((OAI.NumberTheory.ShaCohomology.eval z σ : torsionSub E n) : E.galoisRepresentation) =
        E.galoisRepresentation.ρ σ P - P) ∧
      (ContinuousCohomology.map (ContinuousMonoidHom.id _) (torsionIncl E n) 1).hom
        ((ContinuousCohomology.π (torsionRep E n) 1).hom z) = 0 := by
  obtain ⟨z, hz⟩ := kummer_class E n c P hc hP
  refine ⟨z, hz, ?_⟩
  let φ := ContinuousMonoidHom.id (Field.absoluteGaloisGroup K)
  let w := cocyclesMap φ (torsionIncl E n) 1 (X := torsionRep E n) |>.hom z
  have e := ConcreteCategory.congr_hom (π_map φ (torsionIncl E n) 1 (X := torsionRep E n)) z
  change (ContinuousCohomology.map φ (torsionIncl E n) 1 (X := torsionRep E n)).hom
      ((π (torsionRep E n) 1).hom z) = (π E.galoisRepresentation 1).hom w at e
  rw [e]
  refine (OAI.NumberTheory.ShaCohomology.zero_iff _).2 ⟨P, fun g => ?_⟩
  have e2 : ((homogeneousCochains E.galoisRepresentation).iCycles 1).hom w =
      ((cochainsMap φ (torsionIncl E n) (X := torsionRep E n)).f 1).hom
        (((homogeneousCochains (torsionRep E n)).iCycles 1).hom z) :=
    ConcreteCategory.congr_hom (HomologicalComplex.cyclesMap_i (cochainsMap φ (torsionIncl E n)
      (X := torsionRep E n)) 1) _
  unfold OAI.NumberTheory.ShaCohomology.eval OAI.NumberTheory.ShaCohomology.cochain
  rw [e2]
  have h1 := hz g
  unfold OAI.NumberTheory.ShaCohomology.eval OAI.NumberTheory.ShaCohomology.cochain at h1
  show ((((((homogeneousCochains (torsionRep E n)).iCycles 1).hom z).val 1 g : torsionSub E n)) :
    E.galoisRepresentation) = _
  exact h1

/-- kernel of Sel_n -> Sha[n] is the image of B^G / n: an E[n]-valued crossed homomorphism g that is
the B-coboundary of b equals the Kummer cocycle of the invariant point c = n b (section value b). -/
theorem kernel_is_kummer {G B : Type*} [Group G] [AddCommGroup B] [DistribMulAction G B] (n : ℕ) (g : G → B) (hgn : ∀ σ : G, n • g σ = 0) (b : B)
    (hgb : ∀ σ : G, g σ = σ • b - b) :
    (∀ σ : G, σ • (n • b) = n • b) ∧ ∀ σ : G, g σ = σ • b - b := by
  refine ⟨fun σ => ?_, hgb⟩
  have h := hgn σ
  rw [hgb σ, smul_sub, smul_comm n σ b] at h
  exact sub_eq_zero.mp h


open scoped Classical in
/-- **Exactness at H^1(G_Q, E[n])**: a class of E[n] whose image in H^1(G_Q, E(Qbar)) is zero is the
Kummer class of a Galois-fixed point c = n b: its representing cocycle is sigma |-> sigma b - b. -/
theorem selmer_kernel_is_kummer (E : WeierstrassCurve.Affine K) (n : ℕ)
    (x : continuousCohomology 1 (torsionRep E n))
    (hx : (ContinuousCohomology.map (ContinuousMonoidHom.id _) (torsionIncl E n) 1).hom x = 0) :
    ∃ b : E.galoisRepresentation,
      (∀ σ : Field.absoluteGaloisGroup K, E.galoisRepresentation.ρ σ (n • b) = n • b) ∧
      ∀ σ, ((OAI.NumberTheory.ShaCohomology.eval (OAI.NumberTheory.ShaCohomology.rep x) σ :
        torsionSub E n) : E.galoisRepresentation) = E.galoisRepresentation.ρ σ b - b := by
  let φ := ContinuousMonoidHom.id (Field.absoluteGaloisGroup K)
  let z := OAI.NumberTheory.ShaCohomology.rep x
  let w := cocyclesMap φ (torsionIncl E n) 1 (X := torsionRep E n) |>.hom z
  have e := ConcreteCategory.congr_hom (π_map φ (torsionIncl E n) 1 (X := torsionRep E n)) z
  change (ContinuousCohomology.map φ (torsionIncl E n) 1 (X := torsionRep E n)).hom
      ((π (torsionRep E n) 1).hom z) = (π E.galoisRepresentation 1).hom w at e
  rw [OAI.NumberTheory.ShaCohomology.pi_rep, hx] at e
  obtain ⟨b, hb⟩ := (OAI.NumberTheory.ShaCohomology.zero_iff w).1 e.symm
  have e2 : ((homogeneousCochains E.galoisRepresentation).iCycles 1).hom w =
      ((cochainsMap φ (torsionIncl E n) (X := torsionRep E n)).f 1).hom
        (((homogeneousCochains (torsionRep E n)).iCycles 1).hom z) :=
    ConcreteCategory.congr_hom (HomologicalComplex.cyclesMap_i (cochainsMap φ (torsionIncl E n)
      (X := torsionRep E n)) 1) _
  have hval : ∀ σ, ((OAI.NumberTheory.ShaCohomology.eval z σ : torsionSub E n) : E.galoisRepresentation) =
      E.galoisRepresentation.ρ σ b - b := by
    intro σ
    have h := hb σ
    unfold OAI.NumberTheory.ShaCohomology.eval OAI.NumberTheory.ShaCohomology.cochain at h
    rw [e2] at h
    exact h
  have htor : ∀ σ, n • (E.galoisRepresentation.ρ σ b - b) = 0 := by
    intro σ
    rw [← hval σ]
    exact (OAI.NumberTheory.ShaCohomology.eval z σ : torsionSub E n).2
  refine ⟨b, fun σ => ?_, hval⟩
  have h := htor σ
  rw [smul_sub, ← map_nsmul] at h
  exact sub_eq_zero.mp h


open scoped Classical in
theorem eval_nsmul {X : TopRep ℤ (Field.absoluteGaloisGroup K)} (z : cocycles X 1) (n : ℕ)
    (σ : Field.absoluteGaloisGroup K) :
    OAI.NumberTheory.ShaCohomology.eval (n • z) σ = n • OAI.NumberTheory.ShaCohomology.eval z σ := by
  unfold OAI.NumberTheory.ShaCohomology.eval OAI.NumberTheory.ShaCohomology.cochain
  rw [map_nsmul]
  rfl

open scoped Classical in
theorem eval_sub {X : TopRep ℤ (Field.absoluteGaloisGroup K)} (z z' : cocycles X 1)
    (σ : Field.absoluteGaloisGroup K) :
    OAI.NumberTheory.ShaCohomology.eval (z - z') σ =
      OAI.NumberTheory.ShaCohomology.eval z σ - OAI.NumberTheory.ShaCohomology.eval z' σ := by
  unfold OAI.NumberTheory.ShaCohomology.eval OAI.NumberTheory.ShaCohomology.cochain
  rw [map_sub]
  rfl

open scoped Classical in
/-- **Surjectivity of Sel_n -> H^1(G_Q, E)[n] at class level** (E(Qbar) n-divisible): every class y of
H^1(G_Q, E(Qbar)) with n y = 0 is the image of a class of H^1(G_Q, E[n]). -/
theorem n_torsion_class_lifts (E : WeierstrassCurve.Affine K) (n : ℕ)
    (hdiv : ∀ Q : E.galoisRepresentation, ∃ P : E.galoisRepresentation, n • P = Q)
    (y : continuousCohomology 1 E.galoisRepresentation) (hy : n • y = 0) :
    ∃ x : continuousCohomology 1 (torsionRep E n),
      (ContinuousCohomology.map (ContinuousMonoidHom.id _) (torsionIncl E n) 1).hom x = y := by
  letI : DiscreteTopology E.galoisRepresentation := ⟨rfl⟩
  let z := OAI.NumberTheory.ShaCohomology.rep y
  have hnz : (π E.galoisRepresentation 1).hom (n • z) = 0 := by
    rw [map_nsmul, OAI.NumberTheory.ShaCohomology.pi_rep, hy]
  obtain ⟨b, hb⟩ := (OAI.NumberTheory.ShaCohomology.zero_iff (n • z)).1 hnz
  obtain ⟨sb, hsb⟩ := hdiv b
  -- the corrected cocycle f' = eval z - (sigma sb - sb), with values in E[n]
  have hval : ∀ σ, n • (OAI.NumberTheory.ShaCohomology.eval z σ -
      (E.galoisRepresentation.ρ σ sb - sb)) = 0 := by
    intro σ
    rw [smul_sub, ← eval_nsmul, hb σ, smul_sub, ← map_nsmul, hsb]
    abel
  have hU : IsOpen {σ : Field.absoluteGaloisGroup K | E.galoisRepresentation.ρ σ sb = sb} :=
    point_stabilizer_isOpen E sb
  have hc0 : Continuous (fun σ : Field.absoluteGaloisGroup K => E.galoisRepresentation.ρ σ sb) := by
    rw [continuous_discrete_rng]
    intro yy
    rw [isOpen_iff_forall_mem_open]
    intro g hg
    refine ⟨(fun u => g * u) '' {σ : Field.absoluteGaloisGroup K | E.galoisRepresentation.ρ σ sb = sb},
      ?_, (Homeomorph.mulLeft g).isOpenMap _ hU, ⟨1, by simp, mul_one g⟩⟩
    rintro _ ⟨u, hu, rfl⟩
    show E.galoisRepresentation.ρ (g * u) sb = yy
    rw [map_mul]
    show E.galoisRepresentation.ρ g (E.galoisRepresentation.ρ u sb) = yy
    rw [show E.galoisRepresentation.ρ u sb = sb from hu]
    exact hg
  have hcont : Continuous (fun σ => OAI.NumberTheory.ShaCohomology.eval z σ -
      (E.galoisRepresentation.ρ σ sb - sb)) :=
    (OAI.NumberTheory.ShaCohomology.eval z).continuous.sub (hc0.sub continuous_const)
  letI : DiscreteTopology (torsionRep E n) := ⟨rfl⟩
  let g0 : Field.absoluteGaloisGroup K → torsionSub E n := fun σ =>
    ⟨OAI.NumberTheory.ShaCohomology.eval z σ - (E.galoisRepresentation.ρ σ sb - sb), hval σ⟩
  have hg0 : Continuous (fun σ => (g0 σ : torsionRep E n)) := by
    rw [continuous_discrete_rng]
    intro t
    have hpre : (fun σ => (g0 σ : torsionRep E n)) ⁻¹' {t} =
        (fun σ => OAI.NumberTheory.ShaCohomology.eval z σ - (E.galoisRepresentation.ρ σ sb - sb)) ⁻¹'
          {((t : torsionSub E n) : E.galoisRepresentation)} := by
      ext σ
      simp only [Set.mem_preimage, Set.mem_singleton_iff]
      constructor
      · intro h; rw [← h]
      · intro h; exact Subtype.ext h
    rw [hpre]
    exact hcont.isOpen_preimage _ (isOpen_discrete _)
  let f : C(Field.absoluteGaloisGroup K, torsionRep E n) := ⟨fun σ => (g0 σ : torsionRep E n), hg0⟩
  have hf : ∀ g h : Field.absoluteGaloisGroup K, f (g * h) = f g + (torsionRep E n).ρ g (f h) := by
    intro g h
    refine @Subtype.ext _ (fun x => x ∈ torsionSub E n) _ _ ?_
    show OAI.NumberTheory.ShaCohomology.eval z (g * h) - (E.galoisRepresentation.ρ (g * h) sb - sb) =
      (OAI.NumberTheory.ShaCohomology.eval z g - (E.galoisRepresentation.ρ g sb - sb)) +
        E.galoisRepresentation.ρ g (OAI.NumberTheory.ShaCohomology.eval z h - (E.galoisRepresentation.ρ h sb - sb))
    rw [OAI.NumberTheory.ShaCohomology.crossed, map_mul]
    show _ - (E.galoisRepresentation.ρ g (E.galoisRepresentation.ρ h sb) - sb) = _
    rw [map_sub, map_sub]
    abel
  obtain ⟨zt, hzt⟩ := exists_cocycle_of_crossed f hf
  refine ⟨(π (torsionRep E n) 1).hom zt, ?_⟩
  let φ := ContinuousMonoidHom.id (Field.absoluteGaloisGroup K)
  let w := cocyclesMap φ (torsionIncl E n) 1 (X := torsionRep E n) |>.hom zt
  have e := ConcreteCategory.congr_hom (π_map φ (torsionIncl E n) 1 (X := torsionRep E n)) zt
  change (ContinuousCohomology.map φ (torsionIncl E n) 1 (X := torsionRep E n)).hom
      ((π (torsionRep E n) 1).hom zt) = (π E.galoisRepresentation 1).hom w at e
  rw [e, ← OAI.NumberTheory.ShaCohomology.pi_rep y]
  have e2 : ((homogeneousCochains E.galoisRepresentation).iCycles 1).hom w =
      ((cochainsMap φ (torsionIncl E n) (X := torsionRep E n)).f 1).hom
        (((homogeneousCochains (torsionRep E n)).iCycles 1).hom zt) :=
    ConcreteCategory.congr_hom (HomologicalComplex.cyclesMap_i (cochainsMap φ (torsionIncl E n)
      (X := torsionRep E n)) 1) _
  have hw : ∀ σ, OAI.NumberTheory.ShaCohomology.eval w σ =
      OAI.NumberTheory.ShaCohomology.eval z σ - (E.galoisRepresentation.ρ σ sb - sb) := by
    intro σ
    unfold OAI.NumberTheory.ShaCohomology.eval OAI.NumberTheory.ShaCohomology.cochain
    rw [e2]
    have h1 := hzt σ
    unfold OAI.NumberTheory.ShaCohomology.eval OAI.NumberTheory.ShaCohomology.cochain at h1
    show ((((((homogeneousCochains (torsionRep E n)).iCycles 1).hom zt).val 1 σ : torsionSub E n)) :
      E.galoisRepresentation) = _
    rw [h1]
    rfl
  rw [← sub_eq_zero, ← map_sub]
  refine (OAI.NumberTheory.ShaCohomology.zero_iff _).2 ⟨-sb, fun σ => ?_⟩
  rw [eval_sub, hw σ, map_neg]
  abel


open scoped Classical in
/-- **Injectivity of E(Q)/n -> H^1(G_Q, E[n]) at class level**: if the Kummer class of a Galois-fixed
c (built from P with n P = c) is zero, then c = n b for a Galois-fixed b. -/
theorem kummer_class_injective (E : WeierstrassCurve.Affine K) (n : ℕ) (c P : E.galoisRepresentation)
    (hP : n • P = c) (z : cocycles (torsionRep E n) 1)
    (hz : ∀ σ, ((OAI.NumberTheory.ShaCohomology.eval z σ : torsionSub E n) : E.galoisRepresentation) =
      E.galoisRepresentation.ρ σ P - P)
    (h0 : (π (torsionRep E n) 1).hom z = 0) :
    ∃ b : E.galoisRepresentation, (∀ σ, E.galoisRepresentation.ρ σ b = b) ∧ n • b = c := by
  obtain ⟨a, ha⟩ := (OAI.NumberTheory.ShaCohomology.zero_iff z).1 h0
  have ha' : ∀ σ, E.galoisRepresentation.ρ σ P - P =
      E.galoisRepresentation.ρ σ (a : E.galoisRepresentation) - (a : E.galoisRepresentation) := by
    intro σ
    rw [← hz σ, ha σ]
    rfl
  refine ⟨P - (a : E.galoisRepresentation), fun σ => ?_, ?_⟩
  · rw [map_sub]
    have h := ha' σ
    linear_combination (norm := abel) h
  · have hna : n • (a : E.galoisRepresentation) = 0 := (show torsionSub E n from a).2
    rw [smul_sub, hP, hna, sub_zero]


open scoped Classical in
/-- **The Kummer map is additive at class level**: kappa(c1 + c2) = kappa(c1) + kappa(c2) in
H^1(G_K, E[n]), whatever n-th roots P1, P2, P3 are used (n P3 = n P1 + n P2). -/
theorem kummer_class_add (E : WeierstrassCurve.Affine K) (n : ℕ) (P₁ P₂ P₃ : E.galoisRepresentation)
    (hsum : n • P₃ = n • P₁ + n • P₂) (z₁ z₂ z₃ : cocycles (torsionRep E n) 1)
    (h₁ : ∀ σ, ((OAI.NumberTheory.ShaCohomology.eval z₁ σ : torsionSub E n) : E.galoisRepresentation) =
      E.galoisRepresentation.ρ σ P₁ - P₁)
    (h₂ : ∀ σ, ((OAI.NumberTheory.ShaCohomology.eval z₂ σ : torsionSub E n) : E.galoisRepresentation) =
      E.galoisRepresentation.ρ σ P₂ - P₂)
    (h₃ : ∀ σ, ((OAI.NumberTheory.ShaCohomology.eval z₃ σ : torsionSub E n) : E.galoisRepresentation) =
      E.galoisRepresentation.ρ σ P₃ - P₃) :
    (π (torsionRep E n) 1).hom z₃ = (π (torsionRep E n) 1).hom z₁ + (π (torsionRep E n) 1).hom z₂ := by
  have hmem : P₃ - P₁ - P₂ ∈ torsionSub E n := by
    show n • (P₃ - P₁ - P₂) = 0
    rw [smul_sub, smul_sub, hsum]
    abel
  rw [← sub_eq_zero, ← map_add, ← map_sub]
  refine (OAI.NumberTheory.ShaCohomology.zero_iff _).2 ⟨(⟨P₃ - P₁ - P₂, hmem⟩ : torsionSub E n), fun σ => ?_⟩
  refine @Subtype.ext _ (fun x => x ∈ torsionSub E n) _ _ ?_
  rw [eval_sub]
  have hadd : OAI.NumberTheory.ShaCohomology.eval (z₁ + z₂) σ =
      OAI.NumberTheory.ShaCohomology.eval z₁ σ + OAI.NumberTheory.ShaCohomology.eval z₂ σ := by
    unfold OAI.NumberTheory.ShaCohomology.eval OAI.NumberTheory.ShaCohomology.cochain
    rw [map_add]
    rfl
  rw [hadd]
  show ((OAI.NumberTheory.ShaCohomology.eval z₃ σ : torsionSub E n) : E.galoisRepresentation) -
      (((OAI.NumberTheory.ShaCohomology.eval z₁ σ : torsionSub E n) : E.galoisRepresentation) +
        ((OAI.NumberTheory.ShaCohomology.eval z₂ σ : torsionSub E n) : E.galoisRepresentation)) =
      E.galoisRepresentation.ρ σ (P₃ - P₁ - P₂) - (P₃ - P₁ - P₂)
  rw [h₁, h₂, h₃, map_sub, map_sub]
  abel


open scoped Classical in
/-- the K-rational points E(K) inside E(Kbar): the Galois-fixed points. -/
def invSub (E : WeierstrassCurve.Affine K) : AddSubgroup E.galoisRepresentation where
  carrier := {c | ∀ σ : Field.absoluteGaloisGroup K, E.galoisRepresentation.ρ σ c = c}
  zero_mem' := fun σ => map_zero _
  add_mem' := fun ha hb σ => by rw [map_add, ha σ, hb σ]
  neg_mem' := fun ha σ => by rw [map_neg, ha σ]

open scoped Classical in
/-- the Kummer map E(K) -> H^1(G_K, E[n]) as a group homomorphism (E(Kbar) n-divisible). -/
noncomputable def kummerHom (E : WeierstrassCurve.Affine K) (n : ℕ)
    (hdiv : ∀ Q : E.galoisRepresentation, ∃ P : E.galoisRepresentation, n • P = Q) :
    invSub E →+ continuousCohomology 1 (torsionRep E n) where
  toFun c := (π (torsionRep E n) 1).hom
    (Classical.choose (kummer_class E n c.1 (Classical.choose (hdiv c.1)) c.2
      (Classical.choose_spec (hdiv c.1))))
  map_zero' := by
    set P := Classical.choose (hdiv (0 : invSub E).1) with hPdef
    have hP : n • P = 0 := Classical.choose_spec (hdiv (0 : invSub E).1)
    have hz := Classical.choose_spec (kummer_class E n (0 : invSub E).1 P (0 : invSub E).2 hP)
    refine (OAI.NumberTheory.ShaCohomology.zero_iff _).2 ⟨(⟨P, hP⟩ : torsionSub E n), fun σ => ?_⟩
    refine @Subtype.ext _ (fun x => x ∈ torsionSub E n) _ _ ?_
    rw [hz σ]
    rfl
  map_add' c₁ c₂ := by
    exact kummer_class_add E n _ _ _
      (by rw [Classical.choose_spec (hdiv (c₁ + c₂).1), Classical.choose_spec (hdiv c₁.1),
        Classical.choose_spec (hdiv c₂.1)]; rfl) _ _ _
      (Classical.choose_spec (kummer_class E n c₁.1 _ c₁.2 (Classical.choose_spec (hdiv c₁.1))))
      (Classical.choose_spec (kummer_class E n c₂.1 _ c₂.2 (Classical.choose_spec (hdiv c₂.1))))
      (Classical.choose_spec (kummer_class E n (c₁ + c₂).1 _ (c₁ + c₂).2
        (Classical.choose_spec (hdiv (c₁ + c₂).1))))


open scoped Classical in
/-- n kills H^1(G_K, E[n]). -/
theorem nsmul_H1_torsion (E : WeierstrassCurve.Affine K) (n : ℕ)
    (x : continuousCohomology 1 (torsionRep E n)) : n • x = 0 := by
  rw [← OAI.NumberTheory.ShaCohomology.pi_rep x, ← map_nsmul]
  refine (OAI.NumberTheory.ShaCohomology.zero_iff _).2 ⟨0, fun σ => ?_⟩
  rw [eval_nsmul, map_zero, sub_zero]
  refine @Subtype.ext _ (fun y => y ∈ torsionSub E n) _ _ ?_
  show n • ((OAI.NumberTheory.ShaCohomology.eval (OAI.NumberTheory.ShaCohomology.rep x) σ :
    torsionSub E n) : E.galoisRepresentation) = 0
  exact (OAI.NumberTheory.ShaCohomology.eval (OAI.NumberTheory.ShaCohomology.rep x) σ : torsionSub E n).2

open scoped Classical in
/-- the Kummer class does not depend on the chosen root: two cocycles built from roots P, P' of the same
point have the same class (P - P' is n-torsion). -/
theorem kummer_class_root_indep (E : WeierstrassCurve.Affine K) (n : ℕ) (P P' : E.galoisRepresentation)
    (h : n • P = n • P') (z z' : cocycles (torsionRep E n) 1)
    (hz : ∀ σ, ((OAI.NumberTheory.ShaCohomology.eval z σ : torsionSub E n) : E.galoisRepresentation) =
      E.galoisRepresentation.ρ σ P - P)
    (hz' : ∀ σ, ((OAI.NumberTheory.ShaCohomology.eval z' σ : torsionSub E n) : E.galoisRepresentation) =
      E.galoisRepresentation.ρ σ P' - P') :
    (π (torsionRep E n) 1).hom z = (π (torsionRep E n) 1).hom z' := by
  have hmem : P - P' ∈ torsionSub E n := by
    show n • (P - P') = 0
    rw [smul_sub, h, sub_self]
  rw [← sub_eq_zero, ← map_sub]
  refine (OAI.NumberTheory.ShaCohomology.zero_iff _).2 ⟨(⟨P - P', hmem⟩ : torsionSub E n), fun σ => ?_⟩
  refine @Subtype.ext _ (fun y => y ∈ torsionSub E n) _ _ ?_
  rw [eval_sub]
  show ((OAI.NumberTheory.ShaCohomology.eval z σ : torsionSub E n) : E.galoisRepresentation) -
      ((OAI.NumberTheory.ShaCohomology.eval z' σ : torsionSub E n) : E.galoisRepresentation) =
      E.galoisRepresentation.ρ σ (P - P') - (P - P')
  rw [hz σ, hz' σ, map_sub]
  abel


open scoped Classical in
/-- **range of the Kummer map = kernel of H^1(G_K, E[n]) -> H^1(G_K, E(Kbar))**. -/
theorem kummer_range_eq_ker (E : WeierstrassCurve.Affine K) (n : ℕ)
    (hdiv : ∀ Q : E.galoisRepresentation, ∃ P : E.galoisRepresentation, n • P = Q)
    (x : continuousCohomology 1 (torsionRep E n)) :
    x ∈ (kummerHom E n hdiv).range ↔
      (ContinuousCohomology.map (ContinuousMonoidHom.id _) (torsionIncl E n) 1).hom x = 0 := by
  constructor
  · rintro ⟨c, rfl⟩
    set P := Classical.choose (hdiv c.1)
    have hP : n • P = c.1 := Classical.choose_spec (hdiv c.1)
    have hz := Classical.choose_spec (kummer_class E n c.1 P c.2 hP)
    obtain ⟨z', hz', h0⟩ := kummer_class_maps_to_zero E n c.1 P c.2 hP
    have heq := kummer_class_root_indep E n P P rfl _ z' hz hz'
    show (ContinuousCohomology.map (ContinuousMonoidHom.id _) (torsionIncl E n) 1).hom
      ((π (torsionRep E n) 1).hom (Classical.choose (kummer_class E n c.1 P c.2 hP))) = 0
    rw [heq]
    exact h0
  · intro hx
    obtain ⟨b, hfix, hval⟩ := selmer_kernel_is_kummer E n x hx
    let c : invSub E := ⟨n • b, hfix⟩
    refine ⟨c, ?_⟩
    set P := Classical.choose (hdiv c.1)
    have hP : n • P = c.1 := Classical.choose_spec (hdiv c.1)
    have hz := Classical.choose_spec (kummer_class E n c.1 P c.2 hP)
    have heq := kummer_class_root_indep E n P b hP _ (OAI.NumberTheory.ShaCohomology.rep x) hz hval
    show (π (torsionRep E n) 1).hom (Classical.choose (kummer_class E n c.1 P c.2 hP)) = x
    rw [heq, OAI.NumberTheory.ShaCohomology.pi_rep]


open scoped Classical in
/-- the map H^1(G_K, E[n]) -> H^1(G_K, E(Kbar)) as an additive group homomorphism. -/
noncomputable def inclH (E : WeierstrassCurve.Affine K) (n : ℕ) :
    continuousCohomology 1 (torsionRep E n) →+ continuousCohomology 1 E.galoisRepresentation :=
  AddMonoidHomClass.toAddMonoidHom
    ((ContinuousCohomology.map (ContinuousMonoidHom.id _) (torsionIncl E n) 1).hom)

open scoped Classical in
/-- the n-torsion of a subgroup S of H^1(G_K, E(Kbar)). -/
def torsionOf {A : Type*} [AddCommGroup A] (S : AddSubgroup A) (n : ℕ) : AddSubgroup A where
  carrier := {y | y ∈ S ∧ n • y = 0}
  zero_mem' := ⟨S.zero_mem, smul_zero n⟩
  add_mem' := fun ha hb => ⟨S.add_mem ha.1 hb.1, by rw [smul_add, ha.2, hb.2, add_zero]⟩
  neg_mem' := fun ha => ⟨S.neg_mem ha.1, by rw [smul_neg, ha.2, neg_zero]⟩

open scoped Classical in
/-- **The Selmer count**: for any subgroup S of H^1(G_K, E(Kbar)) (S = the Tate-Shafarevich group gives
Sel_n and Sha[n]), with Sel_S = preimage of S in H^1(G_K, E[n]) finite:
#Sel_S = #(image of the Kummer map) * #S[n]. -/
theorem selmer_count (E : WeierstrassCurve.Affine K) (n : ℕ)
    (hdiv : ∀ Q : E.galoisRepresentation, ∃ P : E.galoisRepresentation, n • P = Q)
    (S : AddSubgroup (continuousCohomology 1 E.galoisRepresentation))
    [hfin : Finite (S.comap (inclH E n))] :
    Nat.card (S.comap (inclH E n)) =
      Nat.card (kummerHom E n hdiv).range * Nat.card (torsionOf S n) := by
  -- the restriction Sel_S -> S[n]
  let g : S.comap (inclH E n) →+ torsionOf S n :=
    { toFun := fun x => ⟨inclH E n x.1, x.2, by rw [← map_nsmul, nsmul_H1_torsion, map_zero]⟩
      map_zero' := by ext; simp
      map_add' := fun a b => by ext; simp }
  have hsurj : Function.Surjective g := by
    rintro ⟨y, hyS, hyn⟩
    obtain ⟨x, hx⟩ := n_torsion_class_lifts E n hdiv y hyn
    refine ⟨⟨x, ?_⟩, ?_⟩
    · show inclH E n x ∈ S
      exact (show inclH E n x = y from hx) ▸ hyS
    · ext
      exact hx
  have hker : Nat.card g.ker = Nat.card (kummerHom E n hdiv).range := by
    refine Nat.card_congr
      { toFun := fun x => ⟨x.1.1, (kummer_range_eq_ker E n hdiv x.1.1).mpr
          (congrArg Subtype.val (AddMonoidHom.mem_ker.mp x.2))⟩
        invFun := fun r => ⟨⟨r.1, by
            show inclH E n r.1 ∈ S
            rw [show inclH E n r.1 = 0 from (kummer_range_eq_ker E n hdiv r.1).mp r.2]
            exact S.zero_mem⟩,
          AddMonoidHom.mem_ker.mpr (Subtype.ext ((kummer_range_eq_ker E n hdiv r.1).mp r.2))⟩
        left_inv := fun x => rfl
        right_inv := fun r => rfl }
  rw [AddSubgroup.card_eq_card_quotient_mul_card_addSubgroup g.ker, mul_comm, hker,
    Nat.card_congr (QuotientAddGroup.quotientKerEquivOfSurjective g hsurj).toEquiv]


/-- **Restriction acts on cocycles by precomposition**: for a continuous homomorphism phi : H -> G
(a tower layer's or a decomposition group's Galois group inside Gal(Kbar/K)), the restricted cocycle
evaluates at sigma as the original at phi sigma. -/
theorem eval_restrict {G H : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [Group H] [TopologicalSpace H] [IsTopologicalGroup H] {X : TopRep ℤ G} (φ : H →ₜ* G)
    (z : cocycles X 1) (σ : H) :
    OAI.NumberTheory.ShaCohomology.eval
        ((cocyclesMap φ (𝟙 (TopRep.res φ.toMonoidHom X)) 1 (X := X)).hom z) σ =
      OAI.NumberTheory.ShaCohomology.eval z (φ σ) := by
  have e : ((homogeneousCochains (TopRep.res φ.toMonoidHom X)).iCycles 1).hom
      ((cocyclesMap φ (𝟙 (TopRep.res φ.toMonoidHom X)) 1 (X := X)).hom z) =
      ((cochainsMap φ (𝟙 (TopRep.res φ.toMonoidHom X)) (X := X)).f 1).hom
        (((homogeneousCochains X).iCycles 1).hom z) :=
    ConcreteCategory.congr_hom (HomologicalComplex.cyclesMap_i
      (cochainsMap φ (𝟙 (TopRep.res φ.toMonoidHom X)) (X := X)) 1) _
  unfold OAI.NumberTheory.ShaCohomology.eval OAI.NumberTheory.ShaCohomology.cochain
  rw [e]
  change OAI.NumberTheory.ShaCohomology.cochain z (φ 1) (φ σ) = _
  rw [map_one]

open scoped Classical in
/-- **Restricted Kummer classes are Kummer classes**: the Kummer cocycle of c restricts along any
continuous phi : H -> Gal(Kbar/K) to sigma |-> phi(sigma) P - P. -/
theorem kummer_restrict (E : WeierstrassCurve.Affine K) (n : ℕ) {H : Type} [Group H] [TopologicalSpace H]
    [IsTopologicalGroup H] (φ : H →ₜ* Field.absoluteGaloisGroup K) (c P : E.galoisRepresentation)
    (z : cocycles (torsionRep E n) 1)
    (hz : ∀ σ, ((OAI.NumberTheory.ShaCohomology.eval z σ : torsionSub E n) : E.galoisRepresentation) =
      E.galoisRepresentation.ρ σ P - P) (σ : H) :
    ((OAI.NumberTheory.ShaCohomology.eval
        ((cocyclesMap φ (𝟙 (TopRep.res φ.toMonoidHom (torsionRep E n))) 1 (X := torsionRep E n)).hom z) σ :
          torsionSub E n) : E.galoisRepresentation) =
      E.galoisRepresentation.ρ (φ σ) P - P := by
  rw [eval_restrict φ z σ]
  exact hz (φ σ)

end KummerOnE

#print axioms eval_restrict
#print axioms kummer_restrict
