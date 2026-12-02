import SpecifiedCharacterFrobenius
/-! Full prescribed normal order-three subgroup Frobenius selection:
for any Galois number-field extension of degree nine, every chosen
normal subgroup of order three contains actual nonidentity arithmetic
Frobenius elements at infinitely many base primes. No Chebotarev
theorem or arithmetic existence assumption is used. -/
namespace CrossCloseCubic
open NumberField Ideal Filter Set IsDedekindDomain GPT62Cyclic BSDDegreeOne
noncomputable section
set_option maxHeartbeats 1500000
variable (K N:Type*) [Field K] [NumberField K]
  [Field N] [NumberField N] [Algebra K N]
  [FiniteDimensional K N] [IsGalois K N]
variable (H:Subgroup (N≃ₐ[K]N)) [H.Normal]
abbrev normalThreeField := ↥(IntermediateField.fixedField H)

theorem normalThreeField_degrees
    (h9:Module.finrank K N=9) (h3:Nat.card H=3) :
    Module.finrank K (normalThreeField K N H)=3 ∧
    Module.finrank (normalThreeField K N H) N=3 := by
  let L:=normalThreeField K N H
  have hn : Module.finrank L N=3 := by
    exact (IntermediateField.finrank_fixedField_eq_card H).trans h3
  have he := Module.finrank_mul_finrank K L N
  rw [hn,h9] at he
  have hL : Module.finrank K L = 3 := by omega
  exact ⟨hL,hn⟩

theorem normalThreeField_frobenius_mem
    (gL:N≃ₐ[normalThreeField K N H]N) :
    AlgEquiv.restrictScalars K gL ∈ H := by
  let gK : N≃ₐ[K]N := AlgEquiv.restrictScalars K gL
  have hfix : gK ∈ (IntermediateField.fixedField H).fixingSubgroup := by
    rw [IntermediateField.mem_fixingSubgroup_iff]
    intro x hx
    let a:normalThreeField K N H := ⟨x,hx⟩
    change (AlgEquiv.restrictScalars K gL) (algebraMap (normalThreeField K N H) N a) =
        algebraMap (normalThreeField K N H) N a
    exact gL.commutes a
  simpa only [gK,IntermediateField.fixingSubgroup_fixedField H] using hfix

def selectedNormalThreePrime : Set (P (normalThreeField K N H)) :=
  {q | q∈selectedCubicLinePrime K (normalThreeField K N H) N ∧
       ∃ (Q:P N) (g:N≃ₐ[K]N),
         Q.asIdeal.under (O K)=(below K (normalThreeField K N H) q).asIdeal ∧
         IsArithFrobAt (O K) g Q.asIdeal ∧ g∈H ∧ orderOf g=3}

/-- A genuine weak Chebotarev theorem for EVERY prescribed order-three
normal subgroup in ANY degree-nine Galois number-field extension. -/
theorem infinitely_frobenius_in_prescribed_normal_three
    (h9:Module.finrank K N=9) (h3:Nat.card H=3) :
    ¬ (selectedNormalThreePrime K N H).Finite := by
  let L:=normalThreeField K N H
  letI : IsGalois K L := IsGalois.of_fixedField_normal_subgroup H
  obtain ⟨hL,hN⟩:=normalThreeField_degrees K N H h9 h3
  intro hf
  apply infinitely_specified_cubic_line_frobenius K L N hL hN
  apply hf.subset
  intro q hq
  obtain ⟨Q,g,gL,hQg,hbase,hfrob,hg,hne,ho⟩:=hq.2
  refine ⟨hq.1,Q,g,hbase,hfrob,?_,ho⟩
  subst g
  exact normalThreeField_frobenius_mem K N H gL

#print axioms normalThreeField_degrees
#print axioms normalThreeField_frobenius_mem
#print axioms infinitely_frobenius_in_prescribed_normal_three
end
end CrossCloseCubic
