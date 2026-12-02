import K71TrueAffineOrderSix
import AffineCoreFinite
/-! True K71 mod-three Galois affine normal core has finite index,
built from the peer's actual continuous finite-normal rational field.
There is no abstract 'finite extension exists' hypothesis here. -/
namespace GPT62GeneralFrob
open GPT62Morning CrossCloseKrull CrossCloseSah groupCohomology
noncomputable section
set_option maxHeartbeats 1500000
local instance : Fact (∀ r:ℚ,r^2 ≠ (-71:ℚ)+0*r) :=
  ⟨fun r h => by nlinarith [sq_nonneg r]⟩
local instance (priority := 2000) : Algebra K71 L71 := AlgebraicClosure.instAlgebra K71
local instance : Algebra.IsAlgebraic ℚ L71 := Algebra.IsAlgebraic.trans ℚ K71 L71
local instance : IsAlgClosure ℚ L71 := ⟨inferInstance,inferInstance⟩
local instance : IsGalois ℚ L71 := IsAlgClosure.isGalois _ _
local instance : DecidableEq K71 := Classical.decEq _
local instance : DecidableEq L71 := Classical.decEq _
local instance : Fact (Nat.Prime 3) := ⟨by decide⟩

/-- The actual, no-new-assumption K71 finite-index affine core. -/
theorem actual_K71_affine_normal_core_finiteIndex
    (c d:CH71)
    (hcc:LocallyConstantMap H71 VQ71 (evalFun c))
    (hdd:LocallyConstantMap H71 VQ71 (evalFun d)) :
    (rationalAffineCore H71 c d).FiniteIndex := by
  obtain ⟨E,hfin,hnorm,hzero⟩ := rational_finite_level c d hcc hdd
  letI : FiniteDimensional ℚ E := hfin
  letI : Normal ℚ E := hnorm
  letI : Algebra.IsSeparable ℚ E := (Algebra.IsAlgebraic.of_finite ℚ E).isSeparable_of_perfectField
  letI : IsGalois ℚ E := IsGalois.mk
  let U := E.fixingSubgroup
  have hw : IsGalois ℚ (E:Type) := inferInstance
  haveI : U.Normal := @IsGalois.fixingSubgroup_normal_of_isGalois ℚ L71 _ _ _ E (inferInstance : IsGalois ℚ L71) hw
  haveI : U.FiniteIndex := by
    apply Subgroup.finiteIndex_iff.mpr
    rw [← IntermediateField.finrank_eq_fixingSubgroup_index L71 E]
    exact (Module.finrank_pos).ne'
  have hUH : U ≤ H71 := by
    intro z hz
    exact (hzero z hz).2.1
  have hUzero : ∀ (z:GQ71) (hz:z∈U),
      (⟨z,hUH hz⟩:H71) ∈ actionKernel H71 VQ71 ∧
      evalFun c ⟨z,hUH hz⟩=0 ∧ evalFun d ⟨z,hUH hz⟩=0 := by
    intro z hz
    obtain ⟨hact,hH,hc,hd⟩ := hzero z hz
    exact ⟨hact,by convert hc using 1,by convert hd using 1⟩
  exact rationalAffineCore_finiteIndex_of_finite_normal_level
    H71 c d U hUH hUzero

#print axioms actual_K71_affine_normal_core_finiteIndex
end
end GPT62GeneralFrob
