import ShaJoin
import ShaKummer2
import FormalConjecturesForMathlib.AlgebraicGeometry.EllipticCurve.TateShafarevich

/-!
# Sha campaign, step 2d: 2-torsion H¹ classes of E(ℚ̄) are E[2]-valued crossed homomorphisms

For FormalConjectures' Galois module `E.galoisRepresentation` (points over the algebraic closure,
discrete topology, absolute Galois group with the Krull topology):

* `orbit_continuous`: σ ↦ σ(P) is continuous for every point P. σ fixes P whenever it fixes the finite
  extension K(x, y), whose fixing subgroup is open (Krull topology);
* `two_torsion_class_lift`: every H¹ class c with 2c = 0 is the class of a continuous crossed
  homomorphism with values in E[2] (halving + `torsion_class_lift`).

Inventor: Jared Wilder.
-/

namespace FullBSDSha

open WeierstrassCurve WeierstrassCurve.Affine Pointwise

open scoped Classical

variable {K : Type*} [Field K] (W : Affine K)

instance : DiscreteTopology W.galoisRepresentation := ⟨rfl⟩

/-- An open subgroup-like set containing 1 that fixes P. -/
theorem stabilizer_open (P : W.galoisRepresentation) :
    ∃ H : Set (Field.absoluteGaloisGroup K), IsOpen H ∧ (1 : Field.absoluteGaloisGroup K) ∈ H ∧
      ∀ τ ∈ H, W.galoisRepresentation.ρ τ P = P := by
  rcases hP : (P : (W⁄(AlgebraicClosure K)).Point) with _ | ⟨x, y, h⟩
  · exact ⟨Set.univ, isOpen_univ, trivial, fun τ _ => rfl⟩
  · let E : IntermediateField K (AlgebraicClosure K) := IntermediateField.adjoin K {x, y}
    have : FiniteDimensional K E := IntermediateField.finiteDimensional_adjoin fun z _ =>
      (Algebra.IsAlgebraic.isAlgebraic z).isIntegral
    refine ⟨(E.fixingSubgroup : Set (AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K)),
      IntermediateField.fixingSubgroup_isOpen E, E.fixingSubgroup.one_mem, fun τ hτ => ?_⟩
    let τ' : AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K := τ
    have hx : τ' x = x := (IntermediateField.mem_fixingSubgroup_iff E τ').1 hτ x
      (IntermediateField.subset_adjoin K _ (Set.mem_insert x {y}))
    have hy : τ' y = y := (IntermediateField.mem_fixingSubgroup_iff E τ').1 hτ y
      (IntermediateField.subset_adjoin K _ (Set.mem_insert_of_mem x rfl))
    show Point.map (W' := W) τ'.toAlgHom (Point.some x y h) = Point.some x y h
    rw [Point.map_some, Point.some.injEq]
    exact ⟨hx, hy⟩

/-- **The Galois orbit map of every point over the algebraic closure is continuous.** -/
theorem orbit_continuous (P : W.galoisRepresentation) :
    Continuous fun σ : Field.absoluteGaloisGroup K => W.galoisRepresentation.ρ σ P := by
  obtain ⟨H, hopen, h1, hfix⟩ := stabilizer_open W P
  rw [continuous_discrete_rng]
  intro Q
  rw [isOpen_iff_forall_mem_open]
  intro σ0 hσ0
  refine ⟨σ0 • H, ?_, hopen.smul σ0, ⟨1, h1, mul_one σ0⟩⟩
  rintro _ ⟨τ, hτ, rfl⟩
  simp only [Set.mem_preimage, Set.mem_singleton_iff, smul_eq_mul] at hσ0 ⊢
  rw [map_mul]
  change W.galoisRepresentation.ρ σ0 (W.galoisRepresentation.ρ τ P) = Q
  rw [hfix τ hτ]
  exact hσ0

/-- **Every 2-torsion H¹ class of E(ℚ̄) is the class of an E[2]-valued continuous crossed
homomorphism.** -/
theorem two_torsion_class_lift [IsAlgClosed (AlgebraicClosure K)]
    [(W⁄(AlgebraicClosure K)).IsElliptic]
    (c : continuousCohomology 1 W.galoisRepresentation) (hc : 2 • c = 0) :
    ∃ f : crossedHoms W.galoisRepresentation, classOfCrossed _ f = c ∧
      ∀ σ, 2 • f.1 σ = 0 :=
  torsion_class_lift _ 2 (fun m => by
      obtain ⟨Q, hQ⟩ := exists_two_smul_eq (W⁄(AlgebraicClosure K)) m
      exact ⟨Q, hQ⟩)
    (orbit_continuous W) c hc

end FullBSDSha

#print axioms FullBSDSha.stabilizer_open
#print axioms FullBSDSha.orbit_continuous
#print axioms FullBSDSha.two_torsion_class_lift
