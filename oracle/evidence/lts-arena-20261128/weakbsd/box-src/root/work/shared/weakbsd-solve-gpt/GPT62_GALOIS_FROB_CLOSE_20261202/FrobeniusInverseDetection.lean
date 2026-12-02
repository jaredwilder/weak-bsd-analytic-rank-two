import K71FrobeniusCoset
import GlobalFrobOrderSix
/-! Preservation of actual degree-three Kummer evaluations under the
inverse alternative in order-six Frobenius realization. -/
namespace GPT62GeneralFrob
open groupCohomology GPT62Morning CrossCloseKrull CrossCloseSah
noncomputable section
set_option maxHeartbeats 1500000
variable {G M : Type} [Group G] [AddCommGroup M] [Module (ZMod 3) M]
variable (H : Subgroup G) [DistribMulAction H M] [SMulCommClass H (ZMod 3) M]
local instance : Fact (Nat.Prime 3) := ⟨by decide⟩

variable (c d : GPT62Morning.C (G:=H) (M:=M))
  (l : M →ₗ[ZMod 3] ZMod 3) (g : G) (hg : g ^ 2 ∈ H)

/-- The arithmetic Frobenius inverse has the NEGATIVE of the projected
Kummer square evaluation, so nonzero seed detection and zero test
conditions do not depend on which order-six generator was realized. -/
theorem inverse_square_preserves_detection
    (hker : (⟨g^2,hg⟩ : H) ∈ actionKernel H M)
    (hc : l (evalFun c ⟨g^2,hg⟩) ≠ 0)
    (hd : l (evalFun d ⟨g^2,hg⟩) = 0) :
    ∃ hgi : (g⁻¹)^2 ∈ H,
      (⟨(g⁻¹)^2,hgi⟩ : H) ∈ actionKernel H M ∧
      l (evalFun c ⟨(g⁻¹)^2,hgi⟩) ≠ 0 ∧
      l (evalFun d ⟨(g⁻¹)^2,hgi⟩) = 0 := by
  have hgi : (g⁻¹)^2 ∈ H := by
    simpa only [inv_pow] using H.inv_mem hg
  have he : (⟨(g⁻¹)^2,hgi⟩ : H) = (⟨g^2,hg⟩ : H)⁻¹ := by
    apply Subtype.ext
    simp only [Subgroup.coe_inv, Subtype.coe_mk, inv_pow]
  refine ⟨hgi, ?_, ?_, ?_⟩
  · rw [he]
    exact (actionKernel H M).inv_mem hker
  · rw [he, projected_inv c l (⟨g^2,hg⟩:H) hker]
    exact neg_ne_zero.mpr hc
  · rw [he, projected_inv d l (⟨g^2,hg⟩:H) hker,hd,neg_zero]

#print axioms inverse_square_preserves_detection
end
end GPT62GeneralFrob
