import AffineZeroKernel
import QuotientOrderSix
import KummerSixthKernel
namespace GPT62GeneralFrob
open groupCohomology GPT62Morning GPT62NullHeegner CrossCloseSah
noncomputable section
set_option maxHeartbeats 1500000
variable {G M : Type} [Group G] [AddCommGroup M] [Module (ZMod 3) M]
variable (H : Subgroup G) [DistribMulAction H M] [SMulCommClass H (ZMod 3) M]
local instance : Fact (Nat.Prime 3) := ⟨by decide⟩
variable (c d : GPT62Morning.C (G:=H) (M:=M))

/-- The actual affine-kernel subgroup embedded into the whole rational group. -/
def globalAffineKernel : Subgroup G :=
  (affineZeroKernel c d).map H.subtype

/-- Its normal core is an actual normal subgroup of the rational group. -/
def rationalAffineCore : Subgroup G := (globalAffineKernel H c d).normalCore

instance rationalAffineCore_normal : (rationalAffineCore H c d).Normal :=
  (globalAffineKernel H c d).normalCore_normal

theorem rationalAffineCore_le_H : rationalAffineCore H c d ≤ H :=
  ((globalAffineKernel H c d).normalCore_le).trans
    (Subgroup.map_subtype_le (affineZeroKernel c d))

theorem rationalAffineCore_zero (z:G) (hz:z ∈ rationalAffineCore H c d) :
  ∃ h:z ∈ H,
    (⟨z,h⟩ : H) ∈ actionKernel H M ∧
    evalFun c ⟨z,h⟩=0 ∧ evalFun d ⟨z,h⟩=0 := by
  have hm : z ∈ globalAffineKernel H c d :=
    (globalAffineKernel H c d).normalCore_le hz
  obtain ⟨x,hx,he⟩ := Subgroup.mem_map.mp hm
  subst z
  refine ⟨x.property,?_⟩
  exact hx

/-- If the outside coset together with H covers G, then the selected
g^6 is in the normal core, not only in the affine kernel within H.
The proof requires neither a parity assumption nor Chebotarev. -/
theorem selected_sixth_normalCore
    (g:G) (hg2:g^2∈H)
    (hker:(⟨g^2,hg2⟩:H) ∈ actionKernel H M)
    (hcover:∀ k:G,k∈H ∨ k*g⁻¹∈H) :
    g^6 ∈ rationalAffineCore H c d := by
  obtain ⟨h6,hr,hc,hd⟩ :=
    selected_sixth_power_in_affine_kernel H c d g hg2 hker
  let u:H := ⟨g^6,h6⟩
  have hu : u ∈ affineZeroKernel c d := ⟨hr,hc,hd⟩
  have hconj (k:G) (hk:k∈H) : k*g^6*k⁻¹∈globalAffineKernel H c d := by
    let v:H := ⟨k,hk⟩
    have hv : v*u*v⁻¹∈affineZeroKernel c d :=
      (affineZeroKernel_normal c d).conj_mem u hu v
    apply Subgroup.mem_map.mpr
    refine ⟨v*u*v⁻¹,hv,?_⟩
    rfl
  intro k
  rcases hcover k with hk | hk
  · exact hconj k hk
  · let a := k*g⁻¹
    have ha:a∈H := hk
    convert hconj a ha using 1
    dsimp [a]
    group

/-- True order six in the normal affine quotient, with NO postulated
normal quotient: normalCore constructs it. -/
theorem selected_order_six_in_normal_affine_quotient
    (g:G) (hg2:g^2∈H) (hout:g∉H)
    (hker:(⟨g^2,hg2⟩:H) ∈ actionKernel H M)
    (hc:evalFun c ⟨g^2,hg2⟩≠0)
    (hcover:∀ k:G,k∈H ∨ k*g⁻¹∈H) :
    orderOf (QuotientGroup.mk' (rationalAffineCore H c d) g)=6 := by
  let N := rationalAffineCore H c d
  letI : N.Normal := rationalAffineCore_normal H c d
  have h6 := selected_sixth_normalCore H c d g hg2 hker hcover
  have h2 : g^2∉N := by
    intro h2
    obtain ⟨h,hkernel,hcv,hdv⟩ := rationalAffineCore_zero H c d _ h2
    exact hc (by convert hcv using 1)
  have h3 : g^3∉N := by
    intro h3
    have h3H := rationalAffineCore_le_H H c d h3
    have hh := H.mul_mem (H.inv_mem hg2) h3H
    exact hout (by simpa only [show (g^2)⁻¹*g^3=g by group] using hh)
  exact order_six_in_finite_affine_quotient N g h6 h2 h3

#print axioms selected_sixth_normalCore
#print axioms selected_order_six_in_normal_affine_quotient
end
end GPT62GeneralFrob
