import AffineSixCosetOrder
/-! Concrete subgroup, from the actual two 3-Kummer cocycles and
finite 3-torsion Galois action, whose kernel is precisely simultaneous
vanishing of both cocycles on the action kernel. -/
namespace GPT62GeneralFrob
open groupCohomology GPT62Morning GPT62NullHeegner CrossCloseSah
noncomputable section
set_option maxHeartbeats 1500000
variable {H M : Type} [Group H] [AddCommGroup M] [Module (ZMod 3) M]
  [DistribMulAction H M] [SMulCommClass H (ZMod 3) M]
local instance : Fact (Nat.Prime 3) := ⟨by decide⟩

variable (c d : GPT62Morning.C (G:=H) (M:=M))

def affineZeroKernel : Subgroup H where
  carrier := {x : H | x ∈ actionKernel H M ∧ evalFun c x = 0 ∧ evalFun d x = 0}
  one_mem' := by
    refine ⟨(actionKernel H M).one_mem,?_,?_⟩
    all_goals exact map_one_of_isCocycle₁ (eval_coc _)
  mul_mem' := by
    intro a b ha hb
    refine ⟨(actionKernel H M).mul_mem ha.1 hb.1,?_,?_⟩
    · rw [coc_mul _ (eval_coc c) _ _ ha.1,ha.2.1,hb.2.1,add_zero]
    · rw [coc_mul _ (eval_coc d) _ _ ha.1,ha.2.2,hb.2.2,add_zero]
  inv_mem' := by
    intro a ha
    refine ⟨(actionKernel H M).inv_mem ha.1,?_,?_⟩
    · have h := coc_mul _ (eval_coc c) a a⁻¹ ha.1
      rw [mul_inv_cancel,map_one_of_isCocycle₁ (eval_coc c),ha.2.1,zero_add] at h
      exact h.symm
    · have h := coc_mul _ (eval_coc d) a a⁻¹ ha.1
      rw [mul_inv_cancel,map_one_of_isCocycle₁ (eval_coc d),ha.2.2,zero_add] at h
      exact h.symm

theorem affineZeroKernel_mem_iff (x : H) :
  x ∈ affineZeroKernel c d ↔ x ∈ actionKernel H M ∧ evalFun c x = 0 ∧ evalFun d x = 0 := Iff.rfl

theorem affineZeroKernel_normal : (affineZeroKernel c d).Normal := by
  constructor
  intro a ha g
  obtain ⟨hker,hc,hd⟩ := ha
  refine ⟨conj_mem g a hker,?_,?_⟩
  · rw [coc_conj _ (eval_coc c) g a hker,hc,smul_zero]
  · rw [coc_conj _ (eval_coc d) g a hker,hd,smul_zero]

#print axioms affineZeroKernel_mem_iff
#print axioms affineZeroKernel_normal
end
end GPT62GeneralFrob
