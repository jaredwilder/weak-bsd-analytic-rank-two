import AbsolutePrescribed
import ArbitraryLargeRationalPrimes
/-! Remove the discriminant primes from the estate's order-six prime
selection and obtain genuine compatible absolute Frobenius elements. -/
namespace BSDAbsolute
open NumberField
open scoped NumberField Pointwise Topology
set_option maxHeartbeats 2500000
variable {L : Type*} [Field L] [Algebra ℚ L] [IsGalois ℚ L]
local instance (priority := 2000) (M : IntermediateField ℚ L) : Algebra ℚ ↥M := M.algebra'

theorem absolute_order_six_primes (M : IntermediateField ℚ L)
    [hfin : FiniteDimensional ℚ ↥M] [hgal : IsGalois ℚ ↥M]
    (σ : M ≃ₐ[ℚ] M) (ho : orderOf σ = 6) (B : ℕ) :
    ∃ (p : ℕ) (Q : Ideal (𝓞 M)) (P : Ideal (𝓞 L)) (g : L ≃ₐ[ℚ] L),
      p.Prime ∧ B < p ∧ Q.IsPrime ∧ P.IsPrime ∧
      Q.under ℤ = Ideal.span {(p:ℤ)} ∧ P.under (𝓞 M) = Q ∧
      P.under ℤ = Ideal.span {(p:ℤ)} ∧
      IsArithFrobAt ℤ g P ∧ g ∈ MulAction.stabilizer (L ≃ₐ[ℚ] L) P ∧
      (AlgEquiv.restrictNormalHom M g = σ ∨ AlgEquiv.restrictNormalHom M g = σ⁻¹) := by
  letI : NumberField ↥M := NumberField.of_module_finite ℚ ↥M
  letI : IsScalarTower ℤ ℚ ↥M := by
    constructor
    intro z q x
    apply Subtype.ext
    simp [Rat.smul_def, zsmul_eq_mul, mul_assoc]
  obtain ⟨p,Q,hp,hB,hQ,hunder,hf⟩ :=
    GPT62GeneralFrob.arbitrarily_large_actual_rational_frobenius_prime M σ ho (max B (discr M).natAbs)
  letI : Q.IsPrime := hQ
  have hp0 : (p:ℤ) ≠ 0 := by exact_mod_cast hp.ne_zero
  have hq : Q.under ℤ ≠ ⊥ := by rw [hunder]; exact Ideal.span_singleton_eq_bot.not.mpr hp0
  have hpd : ¬ (p:ℤ) ∣ discr M := by
    intro hd
    have hdn : p ∣ (discr M).natAbs := by exact Int.natAbs_dvd_natAbs.mpr hd
    have hpos : 0 < (discr M).natAbs := Int.natAbs_pos.mpr (discr_ne_zero M)
    exact (not_le_of_gt ((le_max_right _ _).trans_lt hB)) (Nat.le_of_dvd hpos hdn)
  have hp' : Prime (p:ℤ) := by simpa [Int.prime_iff_natAbs_prime] using hp
  have hmem : ((p:ℤ):𝓞 M) ∈ Q := by
    change (p:ℤ) ∈ Q.under ℤ
    rw [hunder]
    exact Ideal.subset_span (by simp)
  letI : Algebra.IsUnramifiedAt ℤ Q :=
    (not_dvd_discr_iff_forall_mem M (𝓞 M) hp').mp hpd Q hQ hmem
  rcases hf with hf | hf
  · obtain ⟨P,g,hP,hPQ,hg,hr⟩ := prescribed_frob_lift M Q hq σ hf
    letI : P.IsPrime := hP
    have hpQ : P.under ℤ = Ideal.span {(p:ℤ)} := by rw [← Ideal.under_under (B:=𝓞 M) P,hPQ,hunder]
    exact ⟨p,Q,P,g,hp,(le_max_left _ _).trans_lt hB,hQ,hP,hunder,hPQ,hpQ,hg,hg.mem_stabilizer,Or.inl hr⟩
  · obtain ⟨P,g,hP,hPQ,hg,hr⟩ := prescribed_frob_lift M Q hq σ⁻¹ hf
    letI : P.IsPrime := hP
    have hpQ : P.under ℤ = Ideal.span {(p:ℤ)} := by rw [← Ideal.under_under (B:=𝓞 M) P,hPQ,hunder]
    exact ⟨p,Q,P,g,hp,(le_max_left _ _).trans_lt hB,hQ,hP,hunder,hPQ,hpQ,hg,hg.mem_stabilizer,Or.inr hr⟩

#print axioms absolute_order_six_primes
end BSDAbsolute
