import KummerAffineOrderSix
namespace GPT62GeneralFrob
open groupCohomology GPT62Morning GPT62NullHeegner CrossCloseKrull CrossCloseSah
noncomputable section
set_option maxHeartbeats 1500000
variable {G M : Type} [Group G] [AddCommGroup M] [Module (ZMod 3) M]
variable (H : Subgroup G) [DistribMulAction H M] [SMulCommClass H (ZMod 3) M]
local instance : Fact (Nat.Prime 3) := ⟨by decide⟩
variable (c d : GPT62Morning.C (G:=H) (M:=M)) (g : G) (hg : g ^ 2 ∈ H)
theorem selected_sixth_power_in_affine_kernel
    (hker : (⟨g^2,hg⟩ : H) ∈ actionKernel H M) :
    ∃ h6 : g^6 ∈ H,
      (⟨g^6,h6⟩ : H) ∈ actionKernel H M ∧
      evalFun c ⟨g^6,h6⟩ = 0 ∧
      evalFun d ⟨g^6,h6⟩ = 0 := by
  have h6 : g^6 ∈ H := by
    rw [show g^6 = (g^2)^3 by group]
    exact H.pow_mem hg 3
  have he : (⟨g^6,h6⟩ : H) = (⟨g^2,hg⟩ : H)^3 := by
    apply Subtype.ext
    simp only [Subgroup.coe_pow, Subtype.coe_mk]
    group
  refine ⟨h6, ?_, ?_, ?_⟩
  · rw [he]; exact (actionKernel H M).pow_mem hker 3
  · rw [he]; exact actual_cocycle_cube_zero c _ hker
  · rw [he]; exact actual_cocycle_cube_zero d _ hker
#print axioms selected_sixth_power_in_affine_kernel
end
end GPT62GeneralFrob
