import AbsoluteCompact
/-! Unramified selected finite Frobenius lifts to a genuine arithmetic
Frobenius at a prime of the ambient infinite Galois extension. -/
namespace BSDAbsolute
open NumberField
open scoped NumberField Pointwise Topology
set_option maxHeartbeats 1500000
variable {L : Type*} [Field L] [Algebra ℚ L] [IsGalois ℚ L]
local instance (priority := 2000) (M : IntermediateField ℚ L) : Algebra ℚ ↥M := M.algebra'

theorem prescribed_frob_lift (M : IntermediateField ℚ L)
    [hfin : FiniteDimensional ℚ ↥M] [hgal : IsGalois ℚ ↥M]
    (Q : Ideal (𝓞 M)) [Q.IsPrime] (hq : Q.under ℤ ≠ ⊥)
    [Algebra.IsUnramifiedAt ℤ Q]
    (σ : M ≃ₐ[ℚ] M) (hσ : IsArithFrobAt ℤ σ Q) :
    ∃ (P : Ideal (𝓞 L)) (g : L ≃ₐ[ℚ] L),
      P.IsPrime ∧ P.under (𝓞 M) = Q ∧
      IsArithFrobAt ℤ g P ∧ AlgEquiv.restrictNormalHom M g = σ := by
  letI : NumberField ↥M := NumberField.of_module_finite ℚ ↥M
  letI : IsScalarTower ℤ ℚ ↥M := by
    constructor
    intro z q x
    apply Subtype.ext
    simp [Rat.smul_def, zsmul_eq_mul, mul_assoc]
  letI : IsGaloisGroup (↥M ≃ₐ[ℚ] ↥M) ℤ (𝓞 M) := IsGaloisGroup.of_isFractionRing _ _ _ ℚ ↥M
  have hb : (⊥ : Ideal (𝓞 L)).under (𝓞 M) ≤ Q := by rw [Ideal.under_bot]; exact bot_le
  obtain ⟨P,_,hP,hPQ⟩ := Ideal.exists_ideal_over_prime_of_isIntegral Q (⊥ : Ideal (𝓞 L)) hb
  letI : P.IsPrime := hP
  change P.under (𝓞 M) = Q at hPQ
  have hp : P.under ℤ ≠ ⊥ := by rw [← Ideal.under_under (B:=𝓞 M) P,hPQ]; exact hq
  obtain ⟨g,hg⟩ := absolute_arithmetic_frobenius P hp
  have hres : IsArithFrobAt ℤ (AlgEquiv.restrictNormalHom M g) Q := by
    rw [← hPQ]
    exact (frob_on_restriction P M g).mpr (fun x => hg _)
  have he := hres.eq_of_isUnramifiedAt hσ (by
    intro x hx
    exact mem_nonZeroDivisors_of_ne_zero (fun h => hx (h ▸ Q.zero_mem)))
  have he' : AlgEquiv.restrictNormalHom M g = σ := by
    apply (IsGaloisGroup.faithful ℤ : FaithfulSMul (↥M ≃ₐ[ℚ] ↥M) (𝓞 M)).eq_of_smul_eq_smul
    intro x
    exact DFunLike.congr_fun he x
  exact ⟨P,g,hP,hPQ,hg,he'⟩

#print axioms prescribed_frob_lift
end BSDAbsolute
