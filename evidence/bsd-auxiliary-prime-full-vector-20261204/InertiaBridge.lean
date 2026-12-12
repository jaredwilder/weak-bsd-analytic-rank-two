import ArbitraryPair
namespace BSDCyclo
open NumberField
open scoped NumberField Pointwise Topology
set_option maxHeartbeats 1500000
section General
variable {L:Type*} [Field L] [Algebra ℚ L] [IsGalois ℚ L]
local instance (priority := 2000) (M : IntermediateField ℚ L) : Algebra ℚ ↥M := M.algebra'

theorem inertia_restrict_one (M:IntermediateField ℚ L)
    [hfin:FiniteDimensional ℚ ↥M] [hgal:IsGalois ℚ ↥M]
    (P:Ideal (𝓞 L)) [P.IsPrime] (g:L ≃ₐ[ℚ] L) (hf:IsArithFrobAt ℤ g P)
    [Algebra.IsUnramifiedAt ℤ (P.under (𝓞 M))]
    (u:L ≃ₐ[ℚ] L) (hu:u∈P.inertia (L ≃ₐ[ℚ] L)) :
    AlgEquiv.restrictNormalHom M u = 1 := by
  letI : NumberField ↥M := NumberField.of_module_finite ℚ ↥M
  letI : IsScalarTower ℤ ℚ ↥M := by
    constructor
    intro z q x
    apply Subtype.ext
    simp [Rat.smul_def,zsmul_eq_mul,mul_assoc]
  letI : IsGaloisGroup (↥M ≃ₐ[ℚ] ↥M) ℤ (𝓞 M) := IsGaloisGroup.of_isFractionRing _ _ _ ℚ ↥M
  let Q:=P.under (𝓞 M)
  letI : Q.IsPrime := Ideal.IsPrime.under _ _
  have huf : IsArithFrobAt ℤ (u*g) P := by
    intro x
    change (u*g) • x - x ^ Nat.card (ℤ ⧸ P.under ℤ) ∈ P
    rw [mul_smul]
    have h1 : u • (g • x) - g • x ∈ P := hu (g • x)
    have h2 := hf x
    have he : u • (g • x) - x ^ Nat.card (ℤ ⧸ P.under ℤ) =
       (u • (g • x) - g • x)+(g • x-x ^ Nat.card (ℤ ⧸ P.under ℤ)) := by ring
    rw [he]
    exact P.add_mem h1 h2
  have ha := (BSDAbsolute.frob_on_restriction P M (u*g)).mpr (fun x => huf _)
  have hb := (BSDAbsolute.frob_on_restriction P M g).mpr (fun x => hf _)
  have he := ha.eq_of_isUnramifiedAt hb (by
    intro x hx
    exact mem_nonZeroDivisors_of_ne_zero (fun h => hx (h ▸ Q.zero_mem)))
  have he' : AlgEquiv.restrictNormalHom M (u*g) = AlgEquiv.restrictNormalHom M g := by
    apply (IsGaloisGroup.faithful ℤ : FaithfulSMul (↥M ≃ₐ[ℚ] ↥M) (𝓞 M)).eq_of_smul_eq_smul
    intro x
    exact DFunLike.congr_fun he x
  rw [map_mul] at he'
  exact mul_right_cancel (he'.trans (one_mul _).symm)

theorem inertia_restrict_one_of_large_prime (M:IntermediateField ℚ L)
    [hfin:FiniteDimensional ℚ ↥M] [hgal:IsGalois ℚ ↥M] [NumberField ↥M]
    (p:ℕ) (hp:p.Prime) (hlarge:(discr M).natAbs < p)
    (P:Ideal (𝓞 L)) [P.IsPrime] (hP:P.under ℤ=Ideal.span {(p:ℤ)})
    (g:L ≃ₐ[ℚ] L) (hf:IsArithFrobAt ℤ g P)
    (u:L ≃ₐ[ℚ] L) (hu:u∈P.inertia (L ≃ₐ[ℚ] L)) :
    AlgEquiv.restrictNormalHom M u = 1 := by
  letI : IsScalarTower ℤ ℚ ↥M := by
    constructor
    intro z q x
    apply Subtype.ext
    simp [Rat.smul_def,zsmul_eq_mul,mul_assoc]
  let Q:=P.under (𝓞 M)
  letI : Q.IsPrime := Ideal.IsPrime.under _ _
  have hqu:Q.under ℤ=Ideal.span {(p:ℤ)} := by
    rw [show Q = P.under (𝓞 M) from rfl,Ideal.under_under,hP]
  have hpd : ¬ (p:ℤ) ∣ discr M := by
    intro hd
    have hdn : p ∣ (discr M).natAbs := Int.natAbs_dvd_natAbs.mpr hd
    exact (not_le_of_gt hlarge) (Nat.le_of_dvd (Int.natAbs_pos.mpr (discr_ne_zero M)) hdn)
  have hp' : Prime (p:ℤ) := by simpa [Int.prime_iff_natAbs_prime] using hp
  have hmem : ((p:ℤ):𝓞 M) ∈ Q := by
    change (p:ℤ) ∈ Q.under ℤ
    rw [hqu]
    exact Ideal.subset_span (by simp)
  have hq : Algebra.IsUnramifiedAt ℤ Q :=
    (not_dvd_discr_iff_forall_mem M (𝓞 M) hp').mp hpd Q inferInstance hmem
  letI : Algebra.IsUnramifiedAt ℤ (P.under (𝓞 M)) := hq
  exact inertia_restrict_one M P g hf u hu

#print axioms inertia_restrict_one
#print axioms inertia_restrict_one_of_large_prime
end General
end BSDCyclo
