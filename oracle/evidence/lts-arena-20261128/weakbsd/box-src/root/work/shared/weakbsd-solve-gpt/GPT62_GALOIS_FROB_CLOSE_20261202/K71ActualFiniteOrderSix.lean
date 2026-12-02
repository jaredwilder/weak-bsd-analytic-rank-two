import K71TrueAffineField
import K71TrueAffineOrderSix
/-! True selected order-six automorphism of the finite GALOIS number
field cut out by the real K71 3-torsion representation and Kummer pair.
No assumed finite quotient; it is the actual fixed field. -/
namespace GPT62GeneralFrob
open GPT62Morning CrossCloseKrull CrossCloseSah groupCohomology IntermediateField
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

/-- Actual finite Galois (number) field and exact order-six selected
Gal(E/Q) element, under the explicit Kummer independence and parity
hypotheses already identified by the peer mathematical campaign. -/
theorem actual_K71_finite_field_order_six
    (c d:CH71)
    (hc:H1π _ c ∉ Submodule.span (ZMod 3) ({H1π _ d}:Set _))
    (hd:H1π _ d≠0)
    (hcc:LocallyConstantMap H71 VQ71 (evalFun c))
    (hdd:LocallyConstantMap H71 VQ71 (evalFun d))
    (s:ZMod 3) (hs:s*s=1)
    (hcpar:∀ n:H71,n∈actionKernel H71 VQ71 →
      evalFun c (conjElt H71 complexConj71 conj_normalizes_H71 n)=s • (complexConj71 • evalFun c n))
    (hdpar:∀ n:H71,n∈actionKernel H71 VQ71 →
      evalFun d (conjElt H71 complexConj71 conj_normalizes_H71 n)=s • (complexConj71 • evalFun d n))
    (l:VQ71→ₗ[ZMod 3] ZMod 3) (hl:l≠0)
    (heig:∀ P:VQ71,l (complexConj71 • P)=s*l P) :
    ∃ σ:(K71AffineField c d) ≃ₐ[ℚ] (K71AffineField c d),
      orderOf σ=6 := by
  let N := rationalAffineCore H71 c d
  letI : N.Normal := rationalAffineCore_normal H71 c d
  let C : ClosedSubgroup GQ71 :=
    ⟨N,N.isClosed_of_isOpen (actual_K71_affine_normal_core_open c d hcc hdd)⟩
  obtain ⟨g,hg,horder⟩ :=
    actual_K71_selected_affine_order_six c d hc hd s hs hcpar hdpar l hl heig
  refine ⟨(InfiniteGalois.normalAutEquivQuotient C) (QuotientGroup.mk' N g), ?_⟩
  exact (InfiniteGalois.normalAutEquivQuotient C).orderOf_eq
      (QuotientGroup.mk' N g) |>.trans horder

#print axioms actual_K71_finite_field_order_six
end
end GPT62GeneralFrob
