import QuotientOrderSix
import KummerSixthKernel
namespace GPT62GeneralFrob
open groupCohomology GPT62Morning GPT62NullHeegner CrossCloseKrull CrossCloseSah
noncomputable section
set_option maxHeartbeats 1500000
variable {G M : Type} [Group G] [AddCommGroup M] [Module (ZMod 3) M]
variable (H : Subgroup G) [DistribMulAction H M] [SMulCommClass H (ZMod 3) M]
local instance : Fact (Nat.Prime 3) := ⟨by decide⟩

variable (c d : GPT62Morning.C (G:=H) (M:=M)) (g : G) (hg2 : g ^ 2 ∈ H)
variable (N : Subgroup G) [N.Normal] (hNH : N ≤ H)

theorem selected_affine_image_has_order_six
    (hout : g ∉ H)
    (hker : (⟨g^2,hg2⟩ : H) ∈ actionKernel H M)
    (hc : evalFun c ⟨g^2,hg2⟩ ≠ 0)
    (hvan : ∀ (z : G) (hz : z ∈ N), evalFun c (⟨z,hNH hz⟩ : H) = 0)
    (hsat : ∀ (z : G) (hz : z ∈ H),
      (⟨z,hz⟩ : H) ∈ actionKernel H M →
      evalFun c ⟨z,hz⟩ = 0 →
      evalFun d ⟨z,hz⟩ = 0 → z ∈ N) :
    orderOf (QuotientGroup.mk' N g) = 6 := by
  obtain ⟨h6,hker6,hc6,hd6⟩ :=
    selected_sixth_power_in_affine_kernel H c d g hg2 hker
  have h6N : g^6 ∈ N := hsat _ h6 hker6 hc6 hd6
  have h2N : g^2 ∉ N := by
    intro h2N
    apply hc
    have hv := hvan (g^2) h2N
    convert hv using 1
  have h3N : g^3 ∉ N := by
    intro h3N
    have h3H : g^3 ∈ H := hNH h3N
    have h1H : g ∈ H := by
      have hh := H.mul_mem (H.inv_mem hg2) h3H
      simpa only [show (g^2)⁻¹*g^3=g by group] using hh
    exact hout h1H
  exact order_six_in_finite_affine_quotient N g h6N h2N h3N

#print axioms selected_affine_image_has_order_six
end
end GPT62GeneralFrob
