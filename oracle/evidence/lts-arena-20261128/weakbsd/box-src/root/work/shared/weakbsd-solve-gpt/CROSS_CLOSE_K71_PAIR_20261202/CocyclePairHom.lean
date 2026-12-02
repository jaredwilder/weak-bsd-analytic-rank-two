import IndependentProjection
import ActualNinePrimeSelection
import ActualRationalContinuousCocycles
import CM71Selection
import ProjectedSelection
/-! Genuine scalar projection of two actual elliptic H1 cocycles to a
group hom from the residual-action kernel. -/
namespace CrossClosePair
open CrossCloseNine CrossCloseMorning CrossCloseKummerFp CrossCloseKrull
open CrossCloseSah CrossCloseOdd GPT62Morning groupCohomology
open scoped Topology
noncomputable section
set_option maxHeartbeats 1500000
section Generic
variable {G T:Type} [Group G] [AddCommGroup T] [Module (ZMod 3) T]
  [DistribMulAction G T] [SMulCommClass G (ZMod 3) T]
local instance : Fact (Nat.Prime 3) := ⟨by decide⟩
variable (c d : cocycles₁ (Rep.ofDistribMulAction (ZMod 3) G T))
variable (l:T→ₗ[ZMod 3] ZMod 3)
def projectedPairHom : (actionKernel G T) →* Pair3 where
  toFun g:=Multiplicative.ofAdd
    (l (evalFun c g.val),l (evalFun d g.val))
  map_one' := by
    apply (Multiplicative.toAdd).injective
    apply Prod.ext
    · change l (evalFun c 1)=0
      rw [map_one_of_isCocycle₁ (eval_coc c),map_zero]
    · change l (evalFun d 1)=0
      rw [map_one_of_isCocycle₁ (eval_coc d),map_zero]
  map_mul' x y := by
    apply (Multiplicative.toAdd).injective
    apply Prod.ext
    · change l (evalFun c (x.val*y.val)) =
        l (evalFun c x.val) + l (evalFun c y.val)
      exact projected_mul c l x.val y.val x.property
    · change l (evalFun d (x.val*y.val)) =
        l (evalFun d x.val) + l (evalFun d y.val)
      exact projected_mul d l x.val y.val x.property

#print axioms projectedPairHom
end Generic
end
end CrossClosePair
