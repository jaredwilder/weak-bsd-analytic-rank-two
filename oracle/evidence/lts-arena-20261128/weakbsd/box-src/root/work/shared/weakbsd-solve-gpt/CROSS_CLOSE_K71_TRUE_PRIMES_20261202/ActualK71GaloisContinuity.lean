import GaloisRestrictionContinuous
import ActualK71ResidualField
import ActualK71PairContinuous
/-! Genuine Krull-topological identification of the E2605 residual
action kernel with Gal(Qbar/F0) for its actual finite three-division
field F0 over K71. This discharges the remaining topological premise
for the specialized degree-nine arithmetic Frobenius selection theorem. -/
namespace CrossClosePair
open CrossCloseMorning CrossCloseKummerFp CrossCloseKrull
open CrossCloseSah CrossCloseOdd GPT62Morning groupCohomology
open MorningKummerClose CrossCloseRestriction
open scoped Topology
noncomputable section
set_option maxHeartbeats 1500000
local instance : Fact (∀ r:ℚ,r^2 ≠ (-71:ℚ)+0*r) :=
  ⟨fun r h => by nlinarith [sq_nonneg r]⟩
local instance (priority := 2000) : Algebra K71 L71 := AlgebraicClosure.instAlgebra K71
local instance : DecidableEq K71 := Classical.decEq _
local instance : DecidableEq L71 := Classical.decEq _
local instance : IsGalois K71 L71 := IsAlgClosure.isGalois _ _
local instance : Fact (Nat.Prime 3) := ⟨by decide⟩
local instance : FiniteDimensional K71 residualField71 := residualField71_finite

theorem residualGaloisEquiv_continuous :
    Continuous (residualGaloisEquiv :
      (L71≃ₐ[residualField71]L71) → residualKernel71) := by
  have he : Continuous (fun g:L71≃ₐ[residualField71]L71 =>
      (residualGaloisEquiv g).val) := by
    convert restrictScalars_continuous residualField71 using 1
    funext g
    exact residualGaloisEquiv_apply g
  have hh := he.subtype_mk (fun g => (residualGaloisEquiv g).property)
  exact hh

#print axioms residualGaloisEquiv_continuous
end
end CrossClosePair
