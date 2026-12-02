import AffineCoreOrderSix
/-! Finite-index closure: an actual finite-level normal Galois kernel
whose evaluations vanish forces the constructed normal affine core to
have finite index. This is the exact relation required by Krull theory. -/
namespace GPT62GeneralFrob
open groupCohomology GPT62Morning GPT62NullHeegner CrossCloseSah
noncomputable section
set_option maxHeartbeats 1500000
variable {G M : Type} [Group G] [AddCommGroup M] [Module (ZMod 3) M]
variable (H : Subgroup G) [DistribMulAction H M] [SMulCommClass H (ZMod 3) M]
local instance : Fact (Nat.Prime 3) := ⟨by decide⟩
variable (c d : GPT62Morning.C (G:=H) (M:=M))

theorem rationalAffineCore_finiteIndex_of_finite_normal_level
    (U : Subgroup G) [U.Normal] [U.FiniteIndex]
    (hUH : U ≤ H)
    (hUzero : ∀ (z:G) (hz:z∈U),
      (⟨z,hUH hz⟩ : H) ∈ actionKernel H M ∧
      evalFun c ⟨z,hUH hz⟩=0 ∧ evalFun d ⟨z,hUH hz⟩=0) :
    (rationalAffineCore H c d).FiniteIndex := by
  have hUle : U ≤ globalAffineKernel H c d := by
    intro z hz
    apply Subgroup.mem_map.mpr
    refine ⟨⟨z,hUH hz⟩,hUzero z hz,rfl⟩
  have hUcore : U ≤ rationalAffineCore H c d :=
    Subgroup.normal_le_normalCore.mpr hUle
  exact Subgroup.finiteIndex_of_le hUcore

#print axioms rationalAffineCore_finiteIndex_of_finite_normal_level
end
end GPT62GeneralFrob
