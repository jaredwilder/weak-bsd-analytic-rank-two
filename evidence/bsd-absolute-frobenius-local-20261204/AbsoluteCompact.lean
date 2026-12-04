import AbsoluteFrob
/-! Globalize the finite-level Frobenius congruences via the actual compact
Krull topology. No chosen lifts or local compatibility axioms. -/
namespace BSDAbsolute
open NumberField
open scoped NumberField Pointwise Topology
set_option maxHeartbeats 1500000
variable {L : Type*} [Field L] [Algebra ℚ L] [IsGalois ℚ L]
local instance (priority := 2000) (M : IntermediateField ℚ L) : Algebra ℚ ↥M := M.algebra'

theorem integral_preimage (M : IntermediateField ℚ L) (x : 𝓞 L) (hx : (x:L) ∈ M) :
    ∃ y : 𝓞 M, algebraMap (𝓞 M) (𝓞 L) y = x := by
  let z : M := ⟨(x:L),hx⟩
  have hz : IsIntegral ℤ z := by
    apply (isIntegral_algebraMap_iff (R:=ℤ) (A:=↥M) (B:=L) (by exact Subtype.val_injective)).mp
    exact x.isIntegral_coe
  let y : 𝓞 M := ⟨z,hz⟩
  exact ⟨y,RingOfIntegers.ext rfl⟩

theorem finite_constraints (P : Ideal (𝓞 L)) [P.IsPrime] (hp : P.under ℤ ≠ ⊥)
    (s : Finset (𝓞 L)) : ∃ g : L ≃ₐ[ℚ] L, ∀ x ∈ s,
      g • x - x ^ Nat.card (ℤ ⧸ P.under ℤ) ∈ P := by
  classical
  let S : Set L := Set.image (fun x : 𝓞 L => (x:L)) (s : Set (𝓞 L))
  letI : Finite S := (s.finite_toSet.image (fun x : 𝓞 L => (x:L))).to_subtype
  let G := FiniteGaloisIntermediateField.adjoin ℚ S
  let M := G.toIntermediateField
  letI : FiniteDimensional ℚ ↥M := G.finiteDimensional
  letI : IsGalois ℚ ↥M := G.isGalois
  obtain ⟨g,hg⟩ := finite_frob_lift P hp M
  refine ⟨g,fun x hx => ?_⟩
  have hxS : (x:L) ∈ S := by
    exact ⟨x,hx,rfl⟩
  have hxM : (x:L) ∈ M := FiniteGaloisIntermediateField.subset_adjoin ℚ S hxS
  obtain ⟨y,rfl⟩ := integral_preimage M x hxM
  exact (frob_on_restriction P M g).mp hg y

theorem constraint_closed (P : Ideal (𝓞 L)) (x : 𝓞 L) :
    IsClosed {g : L ≃ₐ[ℚ] L | g • x - x ^ Nat.card (ℤ ⧸ P.under ℤ) ∈ P} := by
  let G := FiniteGaloisIntermediateField.adjoin ℚ ({(x:L)} : Set L)
  let M := G.toIntermediateField
  letI : FiniteDimensional ℚ ↥M := G.finiteDimensional
  letI : IsGalois ℚ ↥M := G.isGalois
  have hxM : (x:L) ∈ M := FiniteGaloisIntermediateField.subset_adjoin ℚ ({(x:L)}:Set L) (by simp)
  obtain ⟨y,hy⟩ := integral_preimage M x hxM
  let r := AlgEquiv.restrictNormalHom (F:=ℚ) (K₁:=L) ↥M
  let C : Set (↥M ≃ₐ[ℚ] ↥M) :=
    {σ | σ • y - y ^ Nat.card (ℤ ⧸ P.under ℤ) ∈ P.under (𝓞 M)}
  have hC : IsClosed C := isClosed_discrete _
  have hr : Continuous r := InfiniteGalois.restrictNormalHom_continuous M
  have he : {g : L ≃ₐ[ℚ] L | g • x - x ^ Nat.card (ℤ ⧸ P.under ℤ) ∈ P} = r ⁻¹' C := by
    ext g
    simp only [Set.mem_setOf_eq,Set.mem_preimage,C,r,Ideal.under,Ideal.mem_comap,map_sub,map_pow,integral_map_smul,hy]
  rw [he]
  exact hC.preimage hr

theorem absolute_arithmetic_frobenius (P : Ideal (𝓞 L)) [P.IsPrime]
    (hp : P.under ℤ ≠ ⊥) :
    ∃ g : L ≃ₐ[ℚ] L, IsArithFrobAt ℤ g P := by
  let C : 𝓞 L → Set (L ≃ₐ[ℚ] L) :=
    fun x => {g | g • x - x ^ Nat.card (ℤ ⧸ P.under ℤ) ∈ P}
  have hc : ∀ x, IsClosed (C x) := constraint_closed P
  have hfin : ∀ s : Finset (𝓞 L), (⋂ x ∈ s,C x).Nonempty := by
    intro s
    obtain ⟨g,hg⟩ := finite_constraints P hp s
    exact ⟨g,by simpa only [Set.mem_iInter,C,Set.mem_setOf_eq] using hg⟩
  obtain ⟨g,hg⟩ := CompactSpace.iInter_nonempty hc hfin
  refine ⟨g,?_⟩
  intro x
  exact Set.mem_iInter.mp hg x

#print axioms integral_preimage
#print axioms finite_constraints
#print axioms constraint_closed
#print axioms absolute_arithmetic_frobenius
end BSDAbsolute
