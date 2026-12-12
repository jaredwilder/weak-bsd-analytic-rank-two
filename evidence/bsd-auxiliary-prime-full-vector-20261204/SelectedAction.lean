import K71ActualNatPrime
import K71ActualSquare
import AffineCoreOrderSix
/-! True selected K71 rational-Galois element preserving both
Kummer projected evaluations, not merely its order-six quotient. -/
namespace BSDCyclo
open GPT62Morning GPT62GeneralFrob CrossCloseKrull CrossCloseSah groupCohomology
noncomputable section
set_option maxHeartbeats 1500000
local instance : Fact (∀ r:ℚ,r^2 ≠ (-71:ℚ)+0*r) :=
  ⟨fun r h => by nlinarith [sq_nonneg r]⟩
local instance (priority := 2000) : Algebra K71 L71 := AlgebraicClosure.instAlgebra K71
local instance : DecidableEq K71 := Classical.decEq _
local instance : DecidableEq L71 := Classical.decEq _
local instance : Fact (Nat.Prime 3) := ⟨by decide⟩

theorem selected_kernel_square_seed_action
    (c d:CH71)
    (hc:H1π _ c ∉ Submodule.span (ZMod 3) ({H1π _ d}:Set _))
    (hd:H1π _ d≠0)
    (s:ZMod 3) (hs:s*s=1)
    (hcpar:∀ n:H71,n∈actionKernel H71 VQ71 →
      evalFun c (conjElt H71 complexConj71 conj_normalizes_H71 n)=s • (complexConj71 • evalFun c n))
    (hdpar:∀ n:H71,n∈actionKernel H71 VQ71 →
      evalFun d (conjElt H71 complexConj71 conj_normalizes_H71 n)=s • (complexConj71 • evalFun d n))
    (l:VQ71→ₗ[ZMod 3] ZMod 3) (hl:l≠0)
    (heig:∀ P:VQ71,l (complexConj71 • P)=s*l P) :
    ∃ (g:GQ71) (hg2:g^2∈H71),
      g∉H71 ∧
      (∀ t:VQ71,g • t = complexConj71 • t) ∧
      (⟨g^2,hg2⟩:H71)∈actionKernel H71 VQ71 ∧
      l (evalFun c (⟨g^2,hg2⟩:H71))=1 ∧
      l (evalFun d (⟨g^2,hg2⟩:H71))=0 ∧
      orderOf (QuotientGroup.mk' (rationalAffineCore H71 c d) g)=6 := by
  obtain ⟨n,hn,hout,hval,hker,hc',hd'⟩ :=
    actual_same_sign_square c d hc hd s hs hcpar hdpar l hl heig
  let g := complexConj71*n.val
  have hg2 : g^2∈H71 := by
    rw [←hval]
    exact (squareElt H71 complexConj71 conj_normalizes_H71 n).property
  have hsquare : (⟨g^2,hg2⟩:H71) = squareElt H71 complexConj71 conj_normalizes_H71 n :=
    Subtype.ext hval.symm
  have hker2 : (⟨g^2,hg2⟩:H71)∈actionKernel H71 VQ71 := by
    rw [hsquare]; exact hker
  have hnot : evalFun c (⟨g^2,hg2⟩:H71)≠0 := by
    intro hzero
    have he : l (evalFun c (squareElt H71 complexConj71 conj_normalizes_H71 n))=0 := by
      rw [←hsquare,hzero,map_zero]
    rw [he] at hc'
    exact zero_ne_one hc'
  refine ⟨g,hg2,hout,?_,hker2,?_,?_,?_⟩
  · intro t
    change (complexConj71*n.val) • t = complexConj71 • t
    rw [mul_smul]
    congr 1
    exact hn t
  · rwa [hsquare]
  · rwa [hsquare]
  · exact selected_order_six_in_normal_affine_quotient
      H71 c d g hg2 hout hker2 hnot (H71_outside_coset_covers g hout)

#print axioms selected_kernel_square_seed_action
end
end BSDCyclo
