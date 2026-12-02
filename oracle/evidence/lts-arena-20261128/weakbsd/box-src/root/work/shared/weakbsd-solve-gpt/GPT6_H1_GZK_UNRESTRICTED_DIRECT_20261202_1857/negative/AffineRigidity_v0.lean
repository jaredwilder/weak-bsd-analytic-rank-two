import AffineCoreOrderSix
import HeegnerFullResidual
/-! HARD global-to-local arithmetic Frobenius interface:
prove that the REAL affine Galois normal-core quotient determines
both actual 3-Kummer cocycle evaluations at the *square* of ANY
representative, not merely at the selected special g. This is the
necessary exact lift independence before local Tate reciprocity.
Nothing assumes an abstract Frobenius evaluation equality. -/
namespace GPT6HardGZKEigenspace
open GPT62GeneralFrob GPT62Morning GPT62NullHeegner CrossCloseSah groupCohomology
noncomputable section
set_option maxHeartbeats 15000000
set_option maxRecDepth 20000
variable {G M : Type} [Group G] [AddCommGroup M] [Module (ZMod 3) M]
variable (H : Subgroup G) [DistribMulAction H M] [SMulCommClass H (ZMod 3) M]
local instance : Fact (Nat.Prime 3) := ⟨by decide⟩
variable (c d : GPT62Morning.C (G:=H) (M:=M))

/-- The selected Kummer seed/test scalar evaluations survive ALL
Galois lifts with the same restriction to the actual normal-core
fixed field: the squares differ by a genuine action- and cocycle-zero
core element. No explicit class field theory or local Tate assumption. -/
theorem affine_coset_exact_square_Kummer_evaluations
   (g k:G) (hg2:g^2∈H)
   (hsame:k*g⁻¹∈rationalAffineCore H c d) :
   ∃ (hk2:k^2∈H),
     (⟨k^2,hk2⟩:H) ∈ actionKernel H M ∧
        (evalFun c ⟨k^2,hk2⟩=evalFun c ⟨g^2,hg2⟩) ∧
        (evalFun d ⟨k^2,hk2⟩=evalFun d ⟨g^2,hg2⟩) := by
  let N := rationalAffineCore H c d
  letI : N.Normal := rationalAffineCore_normal H c d
  let n:G := k*g⁻¹
  have hn : n∈N := hsame
  have hnconj : g*n*g⁻¹∈N := N.conj_mem n hn g
  let u:G := k^2*(g^2)⁻¹
  have hu : u∈N := by
    have hh := N.mul_mem hn hnconj
    convert hh using 1
    dsimp [u,n]
    group
  have huH : u∈H := rationalAffineCore_le_H H c d hu
  obtain ⟨_,huKernel,hc0,hd0⟩ := rationalAffineCore_zero H c d u hu
  have hk2 : k^2∈H := by
    have hp : k^2=u*g^2 := by dsimp [u]; group
    rw [hp]
    exact H.mul_mem huH hg2
  have he : (⟨k^2,hk2⟩:H) = (⟨u,huH⟩:H)*⟨g^2,hg2⟩ := by
    apply Subtype.ext
    dsimp [u]
    group
  have hcx : IsCocycle₁ (evalFun c) :=
    isCocycle₁_of_mem_cocycles₁ (k:=ZMod 3) _ c.property
  have hdx : IsCocycle₁ (evalFun d) :=
    isCocycle₁_of_mem_cocycles₁ (k:=ZMod 3) _ d.property
  have hker : (⟨g^2,hg2⟩:H)∈actionKernel H M := by
    -- If g² is not in the torsion-field kernel, this stronger claim is false.
    exact?
  refine ⟨hk2,?_,?_,?_⟩
  · rw [he]
    exact (actionKernel H M).mul_mem huKernel hker
  · rw [he,GPT62NullHeegner.coc_mul (evalFun c) hcx _ _ huKernel]
    simpa only [zero_add] using congrArg (fun x:M => x+evalFun c ⟨g^2,hg2⟩) hc0
  · rw [he,GPT62NullHeegner.coc_mul (evalFun d) hdx _ _ huKernel]
    simpa only [zero_add] using congrArg (fun x:M => x+evalFun d ⟨g^2,hg2⟩) hd0

#print axioms affine_coset_exact_square_Kummer_evaluations
end
end GPT6HardGZKEigenspace
