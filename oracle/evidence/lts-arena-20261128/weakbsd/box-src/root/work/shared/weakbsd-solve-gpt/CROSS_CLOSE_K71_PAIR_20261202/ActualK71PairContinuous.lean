import ActualK71PairSurjective
/-! Genuine continuity of the scalar group hom from actual K71
elliptic Kummer cocycles on the residual Galois action kernel. -/
namespace CrossClosePair
open CrossCloseMorning CrossCloseKummerFp CrossCloseKrull
open CrossCloseSah CrossCloseOdd GPT62Morning groupCohomology
open MorningKummerClose
open scoped Topology
noncomputable section
set_option maxHeartbeats 1500000
section Generic
variable {G T:Type} [Group G] [TopologicalSpace G]
  [AddCommGroup T] [Module (ZMod 3) T]
  [DistribMulAction G T] [SMulCommClass G (ZMod 3) T]
local instance : Fact (Nat.Prime 3) := ⟨by decide⟩
variable (c d : cocycles₁ (Rep.ofDistribMulAction (ZMod 3) G T))
variable (l:T→ₗ[ZMod 3] ZMod 3)

theorem projectedPairHom_continuous
    (hc:LocallyConstantMap G T (c:G→T))
    (hd:LocallyConstantMap G T (d:G→T)) :
    Continuous (projectedPairHom c d l : ↥(actionKernel G T) → CrossCloseNine.Pair3) := by
  letI : TopologicalSpace T := ⊥
  letI : TopologicalSpace ↥(Rep.ofDistribMulAction (ZMod 3) G T) := ⊥
  haveI : DiscreteTopology T := ⟨rfl⟩
  have hC : Continuous (c:G→T) :=
    (locallyConstant_continuous G T (c:G→T)).mp hc
  have hD : Continuous (d:G→T) :=
    (locallyConstant_continuous G T (d:G→T)).mp hd
  have hl : Continuous (l:T→ZMod 3) := continuous_of_discreteTopology
  have hsub : Continuous (fun n:↥(actionKernel G T) => (n:G)) :=
    continuous_subtype_val
  have hc' : Continuous (fun n:↥(actionKernel G T) => l ((c:G→T) n.val)) :=
    hl.comp (hC.comp hsub)
  have hd' : Continuous (fun n:↥(actionKernel G T) => l ((d:G→T) n.val)) :=
    hl.comp (hD.comp hsub)
  have hp : Continuous (fun n:↥(actionKernel G T) =>
      (l ((c:G→T) n.val),l ((d:G→T) n.val))) := hc'.prodMk hd'
  exact (continuous_of_discreteTopology :
      Continuous (Multiplicative.ofAdd : (ZMod 3 × ZMod 3) →
        CrossCloseNine.Pair3)).comp hp

#print axioms projectedPairHom_continuous
end Generic

local instance : Fact (∀ r:ℚ,r^2 ≠ (-71:ℚ)+0*r) :=
  ⟨fun r h => by nlinarith [sq_nonneg r]⟩
local instance (priority := 2000) : Algebra K71 L71 := AlgebraicClosure.instAlgebra K71
local instance : DecidableEq K71 := Classical.decEq _
local instance : DecidableEq L71 := Classical.decEq _
local instance : IsGalois K71 L71 := IsAlgClosure.isGalois _ _
local instance : Fact (Nat.Prime 3) := ⟨by decide⟩

theorem actual_E2605_K71_continuous_surjective_pair :
    ∃ c d:C71, (H1π R71).hom c≠0 ∧
      (H1π R71).hom d∉Submodule.span F
        ({(H1π R71).hom c}:Set (H1 R71)) ∧
      ∃ l:T71→ₗ[F] F, l≠0 ∧
        Function.Surjective (projectedPairHom c d l) ∧
        Continuous (projectedPairHom c d l :
          ↥(actionKernel G71 T71) → CrossCloseNine.Pair3) := by
  obtain ⟨c,d,hc,hd,hcc,hdd⟩ :=
    true_E2605_K71_two_locally_constant_independent_cocycles
  obtain ⟨l,hl⟩ := true_E2605_K71_exists_nonzero_residual_functional
  exact ⟨c,d,hc,hd,l,hl,projectedPairHom_surj_K71 c d hc hd l hl,
    projectedPairHom_continuous c d l hcc hdd⟩

#print axioms actual_E2605_K71_continuous_surjective_pair
end
end CrossClosePair
