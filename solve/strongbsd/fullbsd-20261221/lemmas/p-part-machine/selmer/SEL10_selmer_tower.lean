-- MACHINE-GAP: no kernel behind the attack door (pool box 67428895 deleted, sequitur returns NO_KERNEL); Selmer and Sha transition maps up a tower of number fields on the SEL8 base (inlined), hand-written, fired by offense_probe on box 67380529.
import Mathlib
import OAI.NumberTheory.ShaFiniteness.Comparator
import OAI.NumberTheory.ShaCohomology

/-!
# Base change of `E(K̄)` along an algebraic extension `L / K`

For `L / K` algebraic in characteristic `0` (e.g. a layer `ℚ_m` of the cyclotomic `ℤ_p`-tower),
the chosen embedding `ι : K̄ → L̄` (the one `Field.absoluteGaloisGroup.map` uses) is an isomorphism,
and `(x, y) ↦ (ι x, ι y)` is an isomorphism of `G_L`-modules
`res_φ E(K̄) ≅ E_L(L̄)` with `φ = Field.absoluteGaloisGroup.map (algebraMap K L)`.
-/

noncomputable section

namespace OAI.Selmer.BaseChange

open WeierstrassCurve WeierstrassCurve.Affine Field CategoryTheory ContRepresentation
open TopRep ContinuousCohomology

open scoped Classical

variable {K L : Type} [Field K] [Field L] [Algebra K L] (E : WeierstrassCurve.Affine K)

/-- the two ways to base change `E` to `L̄` agree on the nose. -/
theorem baseChange_defeq :
    (E⁄(AlgebraicClosure L)).Point = ((E.baseChange L)⁄(AlgebraicClosure L)).Point := rfl

variable (K L) in
/-- `ι : K̄ → L̄`, the embedding used by `absoluteGaloisGroup.map (algebraMap K L)`. -/
abbrev ι : AlgebraicClosure K →+* AlgebraicClosure L :=
  OAI.NumberTheory.ShaCohomology.lift (algebraMap K L)

variable (K L) in
/-- `ι` as a `K`-algebra map. -/
def ιA : AlgebraicClosure K →ₐ[K] AlgebraicClosure L :=
  { ι K L with
    commutes' := fun x => by
      change ι K L (algebraMap K (AlgebraicClosure K) x) = _
      rw [OAI.NumberTheory.ShaCohomology.lift_base]
      exact (IsScalarTower.algebraMap_apply K L (AlgebraicClosure L) x).symm }

lemma ιA_apply (x : AlgebraicClosure K) : ιA K L x = ι K L x := rfl

variable (K L) in
/-- the restriction `G_L → G_K`. -/
abbrev φ : absoluteGaloisGroup L →ₜ* absoluteGaloisGroup K :=
  absoluteGaloisGroup.map (algebraMap K L)

/-- `ι (φ σ x) = σ (ι x)`. -/
lemma ι_φ (σ : absoluteGaloisGroup L) (x : AlgebraicClosure K) :
    ι K L ((φ K L σ : AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K).toAlgHom x) =
      (σ : AlgebraicClosure L ≃ₐ[L] AlgebraicClosure L).toAlgHom (ι K L x) :=
  OAI.NumberTheory.ShaCohomology.lift_action (algebraMap K L) σ x

/-- `ι` is onto when `L / K` is algebraic (characteristic `0`). -/
theorem ι_surjective [CharZero K] [Algebra.IsAlgebraic K L] : Function.Surjective (ι K L) := by
  letI : Algebra (AlgebraicClosure K) (AlgebraicClosure L) := (ιA K L).toAlgebra
  haveI : IsScalarTower K (AlgebraicClosure K) (AlgebraicClosure L) :=
    IsScalarTower.of_algebraMap_eq fun x => ((ιA K L).commutes x).symm
  haveI : Algebra.IsAlgebraic K (AlgebraicClosure L) := Algebra.IsAlgebraic.trans K L _
  have : Algebra.IsAlgebraic (AlgebraicClosure K) (AlgebraicClosure L) := by
    first
    | exact Algebra.IsAlgebraic.tower_top (K := K) (AlgebraicClosure K)
    | exact Algebra.IsAlgebraic.tower_top K (L := AlgebraicClosure K)
    | exact ⟨fun y => (Algebra.IsAlgebraic.isAlgebraic (R := K) y).tower_top (AlgebraicClosure K)⟩
  haveI : CharZero (AlgebraicClosure K) :=
    (RingHom.charZero_iff (algebraMap K (AlgebraicClosure K)).injective).1 inferInstance
  haveI : Algebra.IsSeparable (AlgebraicClosure K) (AlgebraicClosure L) := inferInstance
  exact IsSepClosed.algebraMap_surjective (AlgebraicClosure K) (AlgebraicClosure L)

/-- the point map `E(K̄) → E_L(L̄)`. -/
def eB : (E⁄(AlgebraicClosure K)).Point →+ ((E.baseChange L)⁄(AlgebraicClosure L)).Point :=
  Point.map (W' := E) (ιA K L)

lemma some_congr' {F : Type*} [Field F] {W'' : Affine F} {a b a' b' : F}
    {h : W''.Nonsingular a b} {h' : W''.Nonsingular a' b'} (ha : a = a') (hb : b = b') :
    (Point.some a b h : W''.Point) = Point.some a' b' h' := by
  subst ha; subst hb; rfl

/-- **`eB` intertwines the actions**: `eB (φ σ • P) = σ • eB P`. -/
theorem eB_intertwines (σ : absoluteGaloisGroup L) (P : E.galoisRepresentation) :
    eB (L := L) E (E.galoisRepresentation.ρ (φ K L σ) P) =
      (E.baseChange L).galoisRepresentation.ρ σ (eB (L := L) E P) := by
  rcases P with _ | ⟨x, y, h⟩
  · rfl
  · exact some_congr' (ι_φ σ x) (ι_φ σ y)

theorem eB_injective : Function.Injective (eB (L := L) E) :=
  Point.map_injective (W' := E) (ιA K L)

theorem eB_surjective [CharZero K] [Algebra.IsAlgebraic K L] :
    Function.Surjective (eB (L := L) E) := by
  rintro (_ | ⟨x', y', h'⟩)
  · exact ⟨0, rfl⟩
  · obtain ⟨x, rfl⟩ := ι_surjective (K := K) (L := L) x'
    obtain ⟨y, rfl⟩ := ι_surjective (K := K) (L := L) y'
    have h : (E⁄(AlgebraicClosure K)).Nonsingular x y :=
      (E.baseChange_nonsingular (ιA K L).injective x y).mp h'
    exact ⟨Point.some x y h, some_congr' rfl rfl⟩

/-! ## The `TopRep` isomorphism `res_φ E(K̄) ≅ E_L(L̄)` and restriction on `H¹` -/

instance discE {F : Type} [Field F] (W : WeierstrassCurve.Affine F) :
    DiscreteTopology W.galoisRepresentation := ⟨rfl⟩

variable (K L) in
/-- `eB` as a continuous intertwining map `res_φ E(K̄) → E_L(L̄)`. -/
def bcHom' : (E.galoisRepresentation.ρ.restrict (φ K L : absoluteGaloisGroup L →* absoluteGaloisGroup K)) →ⁱL
    (E.baseChange L).galoisRepresentation.ρ where
  toFun := eB (L := L) E
  map_add' := map_add (eB (L := L) E)
  map_smul' m P := map_zsmul (eB (L := L) E) m P
  cont := continuous_of_discreteTopology (α := E.galoisRepresentation)
    (β := (E.baseChange L).galoisRepresentation)
  isIntertwining' σ := ContinuousLinearMap.ext fun P => eB_intertwines E σ P

variable (K L) in
/-- the morphism of topological `G_L`-representations. -/
def bcHom : TopRep.res (φ K L : absoluteGaloisGroup L →* absoluteGaloisGroup K) E.galoisRepresentation ⟶
    (E.baseChange L).galoisRepresentation :=
  ConcreteCategory.ofHom (C := TopRep ℤ (absoluteGaloisGroup L)) (bcHom' K L E)

lemma bcHom_apply (P : E.galoisRepresentation) : (bcHom K L E).hom P = eB (L := L) E P := rfl

variable (K L) in
/-- `eB` as an additive equivalence (`L / K` algebraic, characteristic `0`). -/
def eBequiv [CharZero K] [Algebra.IsAlgebraic K L] :
    (E⁄(AlgebraicClosure K)).Point ≃+ ((E.baseChange L)⁄(AlgebraicClosure L)).Point :=
  AddEquiv.ofBijective (eB (L := L) E) ⟨eB_injective E, eB_surjective E⟩

lemma eBequiv_symm_intertwines [CharZero K] [Algebra.IsAlgebraic K L] (σ : absoluteGaloisGroup L)
    (Q : (E.baseChange L).galoisRepresentation) :
    (eBequiv K L E).symm ((E.baseChange L).galoisRepresentation.ρ σ Q) =
      E.galoisRepresentation.ρ (φ K L σ) ((eBequiv K L E).symm Q) := by
  apply (eBequiv K L E).injective
  exact ((eBequiv K L E).apply_symm_apply _).trans
    ((congrArg ((E.baseChange L).galoisRepresentation.ρ σ)
      ((eBequiv K L E).apply_symm_apply Q).symm).trans (eB_intertwines E σ _).symm)

variable (K L) in
def bcInv' [CharZero K] [Algebra.IsAlgebraic K L] : (E.baseChange L).galoisRepresentation.ρ →ⁱL
    (E.galoisRepresentation.ρ.restrict (φ K L : absoluteGaloisGroup L →* absoluteGaloisGroup K)) where
  toFun := (eBequiv K L E).symm
  map_add' := map_add (eBequiv K L E).symm
  map_smul' m P := map_zsmul (eBequiv K L E).symm m P
  cont := continuous_of_discreteTopology (α := (E.baseChange L).galoisRepresentation)
    (β := E.galoisRepresentation)
  isIntertwining' σ := ContinuousLinearMap.ext fun Q => eBequiv_symm_intertwines E σ Q

variable (K L) in
/-- **The base-change isomorphism of topological `G_L`-representations**
`res_φ E(K̄) ≅ E_L(L̄)`, for `L / K` algebraic in characteristic `0`. -/
def bcIso [CharZero K] [Algebra.IsAlgebraic K L] :
    TopRep.res (φ K L : absoluteGaloisGroup L →* absoluteGaloisGroup K) E.galoisRepresentation ≅ (E.baseChange L).galoisRepresentation where
  hom := bcHom K L E
  inv := ConcreteCategory.ofHom (C := TopRep ℤ (absoluteGaloisGroup L)) (bcInv' K L E)
  hom_inv_id := by
    ext P
    exact (eBequiv K L E).symm_apply_apply P
  inv_hom_id := by
    ext Q
    exact (eBequiv K L E).apply_symm_apply Q

variable (K L) in
/-- **Restriction to `L`** composed with the base-change map:
`H¹(G_K, E(K̄)) → H¹(G_L, E_L(L̄))`. -/
abbrev resBC : continuousCohomology 1 E.galoisRepresentation ⟶
    continuousCohomology 1 (E.baseChange L).galoisRepresentation :=
  ContinuousCohomology.map (φ K L) (bcHom K L E) 1

/-- cocycle maps evaluate by `f ∘ z ∘ φ` (generalizes `I56b eval_restrict`). -/
theorem eval_map {G H : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [Group H] [TopologicalSpace H] [IsTopologicalGroup H] {X : TopRep ℤ G} {Y : TopRep ℤ H}
    (ψ : H →ₜ* G) (f : TopRep.res (ψ : H →* G) X ⟶ Y) (z : cocycles X 1) (σ : H) :
    OAI.NumberTheory.ShaCohomology.eval ((cocyclesMap ψ f 1).hom z) σ =
      f.hom (OAI.NumberTheory.ShaCohomology.eval z (ψ σ)) := by
  have e : ((homogeneousCochains Y).iCycles 1).hom ((cocyclesMap ψ f 1).hom z) =
      ((cochainsMap ψ f).f 1).hom (((homogeneousCochains X).iCycles 1).hom z) :=
    ConcreteCategory.congr_hom (HomologicalComplex.cyclesMap_i (cochainsMap ψ f) 1) _
  unfold OAI.NumberTheory.ShaCohomology.eval OAI.NumberTheory.ShaCohomology.cochain
  rw [e]
  change f.hom (OAI.NumberTheory.ShaCohomology.cochain z (ψ 1) (ψ σ)) = _
  rw [map_one]

lemma map_pi {G H : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [Group H] [TopologicalSpace H] [IsTopologicalGroup H] {X : TopRep ℤ G} {Y : TopRep ℤ H}
    (ψ : H →ₜ* G) (f : TopRep.res (ψ : H →* G) X ⟶ Y) (z : cocycles X 1) :
    (ContinuousCohomology.map ψ f 1).hom ((ContinuousCohomology.π X 1).hom z) =
      (ContinuousCohomology.π Y 1).hom ((cocyclesMap ψ f 1).hom z) :=
  ConcreteCategory.congr_hom (ContinuousCohomology.π_map ψ f 1) z

/-- **Local vanishing after base change.** If `x` dies in `H¹` over some `K`-field `K'`, and `K'`
maps into an `L`-field `M` compatibly over `K`, then the base change of `x` to `L` dies over `M`.
(The two routes `G_M → G_K` differ by the choice of lifts; `ShaCohomology.local_coboundary`
absorbs it.) -/
theorem resBC_local_zero (x : continuousCohomology 1 E.galoisRepresentation)
    {K' M : Type} [Field K'] [Field M] [Algebra K K'] [Algebra L M]
    (hx : (ContinuousCohomology.map (absoluteGaloisGroup.map (algebraMap K K')) (𝟙 _)
      (X := E.galoisRepresentation) 1).hom x = 0)
    (b : K' →+* M) (hb : ∀ u : K, b (algebraMap K K' u) = algebraMap L M (algebraMap K L u)) :
    (ContinuousCohomology.map (absoluteGaloisGroup.map (algebraMap L M)) (𝟙 _)
      (X := (E.baseChange L).galoisRepresentation) 1).hom ((resBC K L E).hom x) = 0 := by
  let ψ := absoluteGaloisGroup.map (algebraMap L M)
  let lw := OAI.NumberTheory.ShaCohomology.lift (algebraMap L M)
  let i : AlgebraicClosure K →+* AlgebraicClosure M := lw.comp (ι K L)
  let r : absoluteGaloisGroup M → absoluteGaloisGroup K := fun g => φ K L (ψ g)
  have hi : ∀ u : K, i (algebraMap K _ u) = algebraMap M _ (b (algebraMap K K' u)) := by
    intro u
    change lw (ι K L (algebraMap K _ u)) = _
    rw [OAI.NumberTheory.ShaCohomology.lift_base, OAI.NumberTheory.ShaCohomology.lift_base, hb]
  have hr : ∀ (g : absoluteGaloisGroup M) (u : AlgebraicClosure K),
      i ((r g : AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K).toAlgHom u) =
        (g : AlgebraicClosure M ≃ₐ[M] AlgebraicClosure M).toAlgHom (i u) := by
    intro g u
    change lw (ι K L ((φ K L (ψ g) : AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K).toAlgHom u)) = _
    rw [ι_φ]
    exact OAI.NumberTheory.ShaCohomology.lift_action (algebraMap L M) g (ι K L u)
  obtain ⟨Q, hQ⟩ := OAI.NumberTheory.ShaCohomology.local_coboundary x (algebraMap K K') hx b i hi r hr
  rw [← OAI.NumberTheory.ShaCohomology.pi_rep x, map_pi, map_pi,
    OAI.NumberTheory.ShaCohomology.zero_iff]
  refine ⟨eB (L := L) E Q, fun g => ?_⟩
  rw [eval_map, eval_map]
  change eB (L := L) E (OAI.NumberTheory.ShaCohomology.eval
    (OAI.NumberTheory.ShaCohomology.rep x) (r g)) = _
  exact (congrArg (eB (L := L) E) (hQ g)).trans ((map_sub (eB (L := L) E) _ _).trans
    (congrArg (· - eB (L := L) E Q) (eB_intertwines E (ψ g) Q)))


/-! ## `Ш(E/K) → Ш(E_L/L)` under restriction, for an extension of number fields -/

section Sha

open _root_.NumberField IsDedekindDomain HeightOneSpectrum
open scoped _root_.NumberField _root_.Topology

/-- The extension `K_v → L_w` at finite places `w | v` (copied from OAI
`Adeles.LocalCompletions.finiteCompletionMap`, whose module is not built on the box). -/
def finMap {F E' : Type} [Field F] [NumberField F] [Field E'] [NumberField E'] [Algebra F E']
    (v : HeightOneSpectrum (𝓞 F)) (w : HeightOneSpectrum (𝓞 E')) [w.asIdeal.LiesOver v.asIdeal] :
    v.adicCompletion F →+* w.adicCompletion E' :=
  ((adicCompletion.equiv E' w).symm.toRingHom.comp
    (UniformSpace.Completion.mapRingHom
      (algebraMap (WithVal (v.valuation F)) (WithVal (w.valuation E')))
      (uniformContinuous_algebraMap_liesOver (K := F) (L := E') v w).continuous)).comp
        (adicCompletion.equiv F v).toRingHom

theorem finMap_coe {F E' : Type} [Field F] [NumberField F] [Field E'] [NumberField E'] [Algebra F E']
    (v : HeightOneSpectrum (𝓞 F)) (w : HeightOneSpectrum (𝓞 E')) [w.asIdeal.LiesOver v.asIdeal]
    (x : F) : finMap v w (x : v.adicCompletion F) = (algebraMap F E' x : w.adicCompletion E') := by
  apply adicCompletion.ext
  change UniformSpace.Completion.mapRingHom
    (algebraMap (WithVal (v.valuation F)) (WithVal (w.valuation E'))) _
      ((WithVal.equiv (v.valuation F)).symm x : UniformSpace.Completion _) = _
  rw [UniformSpace.Completion.mapRingHom_coe]
  rfl

variable [NumberField K] [NumberField L]

/-- **Restriction carries `Ш(E/K)` into `Ш(E_L/L)`** (the library's `tateShafarevich`, all
infinite and finite places), through the base-change map `resBC`. -/
theorem resBC_sha (x : continuousCohomology 1 E.galoisRepresentation)
    (hx : x ∈ E.tateShafarevich) : (resBC K L E).hom x ∈ (E.baseChange L).tateShafarevich := by
  obtain ⟨hinf, hfin⟩ := AddSubgroup.mem_inf.1 hx
  rw [ContinuousCohomology.tateShafarevich, AddSubgroup.mem_iInf] at hinf hfin
  refine AddSubgroup.mem_inf.2 ⟨?_, ?_⟩
  · rw [ContinuousCohomology.tateShafarevich, AddSubgroup.mem_iInf]
    intro w
    haveI : w.LiesOver (w.comap (algebraMap K L)) := ⟨rfl⟩
    refine (AddMonoidHom.mem_ker).2 (resBC_local_zero E x
      ((AddMonoidHom.mem_ker).1 (hinf (w.comap (algebraMap K L))))
      (NumberField.LiesOver.completionMap (v := w.comap (algebraMap K L)) (w := w)) ?_)
    intro u
    rw [show algebraMap K (w.comap (algebraMap K L)).Completion u =
      ((WithAbs.toAbs (w.comap (algebraMap K L)).1 u : WithAbs (w.comap (algebraMap K L)).1) :
        (w.comap (algebraMap K L)).Completion) from rfl, NumberField.LiesOver.completionMap_coe]
    first
    | rfl
    | (congr 1; simp [WithAbs.algebraMap_left_apply, WithAbs.algebraMap_right_apply])
  · rw [ContinuousCohomology.tateShafarevich, AddSubgroup.mem_iInf]
    intro w
    haveI : w.asIdeal.LiesOver (w.under (𝓞 K)).asIdeal := ⟨rfl⟩
    refine (AddMonoidHom.mem_ker).2 (resBC_local_zero E x
      ((AddMonoidHom.mem_ker).1 (hfin (w.under (𝓞 K))))
      (finMap (w.under (𝓞 K)) w) ?_)
    intro u
    exact finMap_coe (w.under (𝓞 K)) w u

end Sha

end OAI.Selmer.BaseChange

/-! ## The library-side torsion representation (verbatim from `I56b_restriction.lean`) -/

section Tors

open CategoryTheory TopRep ContinuousCohomology

variable {K : Type} [Field K]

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
instance torsionTop (E : WeierstrassCurve.Affine K) (n : ℕ) :
    TopologicalSpace (torsionSub E n) := ⊥

open scoped Classical in
instance torsionDisc (E : WeierstrassCurve.Affine K) (n : ℕ) :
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
instance pointsTop (E : WeierstrassCurve.Affine K) :
    TopologicalSpace (E.baseChange (AlgebraicClosure K)).Point := ⊥

open scoped Classical in
instance pointsDisc (E : WeierstrassCurve.Affine K) :
    DiscreteTopology (E.baseChange (AlgebraicClosure K)).Point := ⟨rfl⟩

open scoped Classical in
/-- the inclusion E[n] -> E(Qbar) as a morphism of continuous Galois representations
(restricted along the identity, the form ContinuousCohomology.map takes). -/
noncomputable def torsionIncl (E : WeierstrassCurve.Affine K) (n : ℕ) :
    TopRep.res (ContinuousMonoidHom.id (Field.absoluteGaloisGroup K) :
      Field.absoluteGaloisGroup K →* Field.absoluteGaloisGroup K) (torsionRep E n) ⟶
      E.galoisRepresentation :=
  TopRep.ofHom
    { toContinuousLinearMap := ⟨(torsionSub E n).subtype, continuous_of_discreteTopology⟩
      isIntertwining' := fun g => by
        ext P
        rfl }

open scoped Classical in
/-- the map H^1(G_K, E[n]) -> H^1(G_K, E(Kbar)) as an additive group homomorphism. -/
noncomputable def inclH (E : WeierstrassCurve.Affine K) (n : ℕ) :
    continuousCohomology 1 (torsionRep E n) →+ continuousCohomology 1 E.galoisRepresentation :=
  AddMonoidHomClass.toAddMonoidHom
    ((ContinuousCohomology.map (ContinuousMonoidHom.id _) (torsionIncl E n) 1).hom)

end Tors

/-! ## Base change of `E[n]` and of `Sel⁽ⁿ⁾` -/

namespace OAI.Selmer.BaseChange

open WeierstrassCurve WeierstrassCurve.Affine Field CategoryTheory ContRepresentation
open TopRep ContinuousCohomology

open scoped Classical

variable {K L : Type} [Field K] [Field L] [Algebra K L] (E : WeierstrassCurve.Affine K) (n : ℕ)

variable (K L) in
/-- `eB` on `n`-torsion, as a continuous intertwining map. -/
def torsBC' : ((torsionRep E n).ρ.restrict (φ K L : absoluteGaloisGroup L →* absoluteGaloisGroup K))
    →ⁱL (torsionRep (E.baseChange L) n).ρ where
  toFun P := ⟨eB (L := L) E P.1, by
    show n • eB (L := L) E P.1 = 0
    have h : n • P.1 = 0 := P.2
    exact (map_nsmul (eB (L := L) E) n P.1).symm.trans
      ((congrArg (eB (L := L) E) h).trans (map_zero _))⟩
  map_add' P Q := Subtype.ext (map_add (eB (L := L) E) P.1 Q.1)
  map_smul' m P := Subtype.ext (map_zsmul (eB (L := L) E) m P.1)
  cont := continuous_of_discreteTopology (α := torsionSub E n)
    (β := torsionSub (E.baseChange L) n)
  isIntertwining' σ := ContinuousLinearMap.ext fun P => Subtype.ext (eB_intertwines E σ P.1)

variable (K L) in
/-- the morphism `res_φ E[n] → E_L[n]`. -/
def torsBC : TopRep.res (φ K L : absoluteGaloisGroup L →* absoluteGaloisGroup K) (torsionRep E n) ⟶
    torsionRep (E.baseChange L) n :=
  ConcreteCategory.ofHom (C := TopRep ℤ (absoluteGaloisGroup L)) (torsBC' K L E n)

variable (K L) in
/-- restriction on `H¹(·, E[n])`. -/
def torsRes : continuousCohomology 1 (torsionRep E n) →+
    continuousCohomology 1 (torsionRep (E.baseChange L) n) :=
  AddMonoidHomClass.toAddMonoidHom ((ContinuousCohomology.map (φ K L) (torsBC K L E n) 1).hom)

lemma iCycles_cocyclesMap {G H : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [Group H] [TopologicalSpace H] [IsTopologicalGroup H] {X : TopRep ℤ G} {Y : TopRep ℤ H}
    (ψ : H →ₜ* G) (f : TopRep.res (ψ : H →* G) X ⟶ Y) (w : cocycles X 1) :
    ((homogeneousCochains Y).iCycles 1).hom ((cocyclesMap ψ f 1).hom w) =
      ((cochainsMap ψ f).f 1).hom (((homogeneousCochains X).iCycles 1).hom w) :=
  ConcreteCategory.congr_hom (HomologicalComplex.cyclesMap_i (cochainsMap ψ f) 1) _

/-- **Restriction commutes with `E[n] → E`**: `inclH_L ∘ res = resBC ∘ inclH_K`. -/
theorem inclH_torsRes (ξ : continuousCohomology 1 (torsionRep E n)) :
    inclH (E.baseChange L) n (torsRes K L E n ξ) = (resBC K L E).hom (inclH E n ξ) := by
  rw [← OAI.NumberTheory.ShaCohomology.pi_rep ξ]
  change (ContinuousCohomology.map (ContinuousMonoidHom.id (absoluteGaloisGroup L))
      (torsionIncl (E.baseChange L) n) 1).hom ((ContinuousCohomology.map (φ K L) (torsBC K L E n) 1).hom
        ((ContinuousCohomology.π _ 1).hom (OAI.NumberTheory.ShaCohomology.rep ξ))) =
    (ContinuousCohomology.map (φ K L) (bcHom K L E) 1).hom
      ((ContinuousCohomology.map (ContinuousMonoidHom.id (absoluteGaloisGroup K))
        (torsionIncl E n) 1).hom
        ((ContinuousCohomology.π _ 1).hom (OAI.NumberTheory.ShaCohomology.rep ξ)))
  rw [map_pi, map_pi, map_pi, map_pi]
  congr 1
  apply OAI.NumberTheory.ShaCohomology.injective_i
  rw [iCycles_cocyclesMap, iCycles_cocyclesMap, iCycles_cocyclesMap, iCycles_cocyclesMap]
  rfl

variable [NumberField K] [NumberField L]

/-- **Restriction carries `Sel⁽ⁿ⁾(E/K)` into `Sel⁽ⁿ⁾(E_L/L)`** (Selmer group = preimage of the
library's Ш under `H¹(E[n]) → H¹(E)`, as in `I55 selmer_count`). -/
theorem torsRes_selmer (ξ : continuousCohomology 1 (torsionRep E n))
    (hξ : ξ ∈ E.tateShafarevich.comap (inclH E n)) :
    torsRes K L E n ξ ∈ (E.baseChange L).tateShafarevich.comap (inclH (E.baseChange L) n) := by
  rw [AddSubgroup.mem_comap] at hξ ⊢
  rw [inclH_torsRes]
  exact resBC_sha E _ hξ

end OAI.Selmer.BaseChange


/-! ## Selmer and Tate–Shafarevich groups up a tower of number fields -/

namespace OAI.Selmer.Tower

open WeierstrassCurve WeierstrassCurve.Affine Field OAI.Selmer.BaseChange

open scoped Classical

variable (K : ℕ → Type) [∀ n, Field (K n)] [∀ n, NumberField (K n)]
  [∀ n, Algebra (K n) (K (n + 1))] (E : WeierstrassCurve.Affine (K 0))

/-- `E` base changed up the tower: `E_0 = E`, `E_{n+1} = E_n ×_{K_n} K_{n+1}`
(for the cyclotomic `ℤ_p`-tower, `K_n = ℚ_n`). -/
def Etow : (n : ℕ) → WeierstrassCurve.Affine (K n)
  | 0 => E
  | n + 1 => (Etow n).baseChange (K (n + 1))

/-- `Sel⁽ᵐ⁾(E/K_n)`: preimage of the library's `Ш(E_n/K_n)` in `H¹(G_{K_n}, E_n[m])`. -/
abbrev selTow (n m : ℕ) :
    AddSubgroup (continuousCohomology 1 (torsionRep (Etow K E n) m)) :=
  (Etow K E n).tateShafarevich.comap (inclH (Etow K E n) m)

/-- the transition `Sel⁽ᵐ⁾(E/K_n) → Sel⁽ᵐ⁾(E/K_{n+1})` (restriction + base change). -/
abbrev selStep (n m : ℕ) :
    continuousCohomology 1 (torsionRep (Etow K E n) m) →+
      continuousCohomology 1 (torsionRep (Etow K E (n + 1)) m) :=
  torsRes (K n) (K (n + 1)) (Etow K E n) m

/-- **Selmer groups form a directed system up the tower.** -/
theorem selStep_mem (n m : ℕ) (ξ : continuousCohomology 1 (torsionRep (Etow K E n) m))
    (hξ : ξ ∈ selTow K E n m) : selStep K E n m ξ ∈ selTow K E (n + 1) m :=
  torsRes_selmer (Etow K E n) m ξ hξ

/-- the transition on `Ш`. -/
abbrev shaStep (n : ℕ) :
    continuousCohomology 1 (Etow K E n).galoisRepresentation ⟶
      continuousCohomology 1 (Etow K E (n + 1)).galoisRepresentation :=
  resBC (K n) (K (n + 1)) (Etow K E n)

/-- **`Ш` forms a directed system up the tower.** -/
theorem shaStep_mem (n : ℕ) (x : continuousCohomology 1 (Etow K E n).galoisRepresentation)
    (hx : x ∈ (Etow K E n).tateShafarevich) :
    (shaStep K E n).hom x ∈ (Etow K E (n + 1)).tateShafarevich :=
  resBC_sha (Etow K E n) x hx

/-- the two transitions are compatible with `E[m] → E`. -/
theorem step_compat (n m : ℕ) (ξ : continuousCohomology 1 (torsionRep (Etow K E n) m)) :
    inclH (Etow K E (n + 1)) m (selStep K E n m ξ) = (shaStep K E n).hom (inclH (Etow K E n) m ξ) :=
  inclH_torsRes (Etow K E n) m ξ

/-- iterated transition `Sel⁽ᵐ⁾(E/K_n) → Sel⁽ᵐ⁾(E/K_{n+k})`. -/
def selIter (n m : ℕ) : (k : ℕ) → continuousCohomology 1 (torsionRep (Etow K E n) m) →+
    continuousCohomology 1 (torsionRep (Etow K E (n + k)) m)
  | 0 => AddMonoidHom.id _
  | k + 1 => (selStep K E (n + k) m).comp (selIter n m k)

theorem selIter_mem (n m : ℕ) (k : ℕ) (ξ : continuousCohomology 1 (torsionRep (Etow K E n) m))
    (hξ : ξ ∈ selTow K E n m) : selIter K E n m k ξ ∈ selTow K E (n + k) m := by
  induction k with
  | zero => exact hξ
  | succ k ih => exact selStep_mem K E (n + k) m _ ih

end OAI.Selmer.Tower

#print axioms OAI.Selmer.Tower.selStep_mem
#print axioms OAI.Selmer.Tower.shaStep_mem
#print axioms OAI.Selmer.Tower.step_compat
#print axioms OAI.Selmer.Tower.selIter_mem
