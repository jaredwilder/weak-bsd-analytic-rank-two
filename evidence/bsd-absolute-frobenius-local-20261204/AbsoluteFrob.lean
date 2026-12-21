import Mathlib
/-! An actual arithmetic Frobenius at a fixed prime of an infinite Galois
extension of Q. Compactness joins the finite Frobenius constraints. -/
namespace BSDAbsolute
open NumberField
open scoped NumberField Pointwise Topology
set_option maxHeartbeats 700000

variable {L : Type*} [Field L] [Algebra ℚ L] [IsGalois ℚ L]
local instance (priority := 2000) (M : IntermediateField ℚ L) : Algebra ℚ ↥M := M.algebra'

theorem integral_map_smul (M : IntermediateField ℚ L) [hM : Normal ℚ ↥M]
    (g : L ≃ₐ[ℚ] L) (x : 𝓞 M) :
    algebraMap (𝓞 M) (𝓞 L) ((AlgEquiv.restrictNormalHom M g) • x) =
      g • algebraMap (𝓞 M) (𝓞 L) x := by
  apply RingOfIntegers.ext
  exact @AlgEquiv.restrictNormalHom_apply ℚ _ L _ _ M hM g (x:M)

theorem frob_on_restriction (P : Ideal (𝓞 L)) (M : IntermediateField ℚ L) [hM : Normal ℚ ↥M]
    (g : L ≃ₐ[ℚ] L) :
    IsArithFrobAt ℤ (AlgEquiv.restrictNormalHom M g) (P.under (𝓞 M)) ↔
      ∀ x : 𝓞 M, g • algebraMap (𝓞 M) (𝓞 L) x -
        (algebraMap (𝓞 M) (𝓞 L) x) ^ Nat.card (ℤ ⧸ P.under ℤ) ∈ P := by
  change (∀ x : 𝓞 M, (AlgEquiv.restrictNormalHom M g) • x -
    x ^ Nat.card (ℤ ⧸ (P.under (𝓞 M)).under ℤ) ∈ P.under (𝓞 M)) ↔ _
  rw [Ideal.under_under]
  simp only [Ideal.under, Ideal.mem_comap, map_sub, map_pow, integral_map_smul]

theorem finite_frob_lift (P : Ideal (𝓞 L)) [P.IsPrime] (hp : P.under ℤ ≠ ⊥)
    (M : IntermediateField ℚ L) [hfin : FiniteDimensional ℚ ↥M] [hgal : IsGalois ℚ ↥M] :
    ∃ g : L ≃ₐ[ℚ] L, IsArithFrobAt ℤ (AlgEquiv.restrictNormalHom M g) (P.under (𝓞 M)) := by
  letI : NumberField ↥M := NumberField.of_module_finite ℚ ↥M
  letI : IsScalarTower ℤ ℚ ↥M := by
    constructor
    intro z q x
    apply Subtype.ext
    simp [Rat.smul_def, zsmul_eq_mul, Int.cast_smul_eq_zsmul, mul_assoc]
  letI : IsGaloisGroup (↥M ≃ₐ[ℚ] ↥M) ℤ (𝓞 M) := IsGaloisGroup.of_isFractionRing _ _ _ ℚ ↥M
  let Q := P.under (𝓞 M)
  letI : Q.IsPrime := Ideal.IsPrime.under _ _
  have hQ : Q ≠ ⊥ := by
    intro h
    apply hp
    rw [← Ideal.under_under (B:=𝓞 M) P, show P.under (𝓞 M) = Q from rfl, h, Ideal.under_bot]
  letI : Finite (𝓞 M ⧸ Q) := Q.finiteQuotientOfFreeOfNeBot hQ
  obtain ⟨σ,hσ⟩ := IsArithFrobAt.exists_of_isInvariant ℤ (M ≃ₐ[ℚ] M) Q
  obtain ⟨g,hg⟩ := AlgEquiv.restrictNormalHom_surjective (F:=ℚ) (K₁:=M) L σ
  exact ⟨g,hg.symm ▸ hσ⟩

#print axioms finite_frob_lift
#print axioms integral_map_smul
#print axioms frob_on_restriction
end BSDAbsolute
