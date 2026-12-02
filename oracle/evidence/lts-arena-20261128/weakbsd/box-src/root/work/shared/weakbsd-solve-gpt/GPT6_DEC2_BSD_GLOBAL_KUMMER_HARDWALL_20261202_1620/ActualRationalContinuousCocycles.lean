import KummerThreeIndependentFromRank3
import CM71Selection
import Mathlib
/-!
Erase two remaining ABSTRACT independent-cocycle/continuity assumptions:
actual rational rank-three E2605 guarantees two actual locally constant
mod3 cocycle representatives whose true cohomology classes are independent.
This is the actual K=-71 elliptic torsion representation, not an invented
space or arbitrary Selmer seed.
-/
namespace MorningKummerClose
open CrossCloseMorning CrossCloseKummerFp CrossCloseKrull CrossCloseDescent
open groupCohomology
set_option maxHeartbeats 10000000
set_option maxRecDepth 20000
noncomputable section
local instance : Fact (∀ r:ℚ,r^2 ≠ (-71:ℚ)+0*r) :=
  ⟨fun r h => by nlinarith [sq_nonneg r]⟩
local instance (priority := 2000) : Algebra K71 L71 := AlgebraicClosure.instAlgebra K71
local instance : DecidableEq K71 := Classical.decEq _
local instance : DecidableEq L71 := Classical.decEq _
local instance : IsGalois K71 L71 := IsAlgClosure.isGalois _ _
local instance : Fact (Nat.Prime 3) := ⟨by decide⟩

/-- Genuine E2605 rational Kummer injection supplies independent
continuous cohomology REPRESENTATIVES, no assumed c,d. -/
theorem true_E2605_K71_two_locally_constant_independent_cocycles :
  ∃ c d : C71, (H1π R71).hom c ≠ 0 ∧
    (H1π R71).hom d ∉
      Submodule.span F ({(H1π R71).hom c}:Set (H1 R71)) ∧
    LocallyConstantMap G71 T71 (c:G71→T71) ∧
    LocallyConstantMap G71 T71 (d:G71→T71) := by
  obtain ⟨x,y,hx,hy,hxc,hyc⟩ := true_E2605_K71_independent_CONTINUOUS_kummer_classes
  change K71RationalKummer x ∈
    (contCocycles G71 Geo71 3).map (H1π R71).hom at hxc
  change K71RationalKummer y ∈
    (contCocycles G71 Geo71 3).map (H1π R71).hom at hyc
  obtain ⟨c,hcc,hcclass⟩ := hxc
  obtain ⟨d,hdd,hdclass⟩ := hyc
  change LocallyConstantMap G71 T71 (c:G71→T71) at hcc
  change LocallyConstantMap G71 T71 (d:G71→T71) at hdd
  refine ⟨c,d,?_,?_,hcc,hdd⟩
  · rw [hcclass]
    exact hx
  · rw [hcclass,hdclass]
    exact hy

#print axioms true_E2605_K71_two_locally_constant_independent_cocycles
end
end MorningKummerClose
