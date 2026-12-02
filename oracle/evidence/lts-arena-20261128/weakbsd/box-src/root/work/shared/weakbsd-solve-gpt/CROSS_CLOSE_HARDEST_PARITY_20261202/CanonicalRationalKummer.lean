import ActualRationalKummerPlusParity
import KrullKummer
/-! Genuine rational E2605 point Q, algebraic third division, full
continuous canonical Kummer cocycle and AUTOMATIC complex conjugation
parity on residual kernel. No parity or continuity hypothesis. -/
namespace CrossCloseHardParity
open GPT62Morning CrossCloseElliptic CrossCloseKummerFp
open CrossCloseSah CrossCloseKrull groupCohomology
open Filter
open scoped Topology
noncomputable section
set_option maxHeartbeats 1500000
local instance : Fact (∀ r:ℚ,r^2 ≠ (-71:ℚ)+0*r) :=
  ⟨fun r h => by nlinarith [sq_nonneg r]⟩
local instance (priority := 2000) : Algebra K71 L71 := AlgebraicClosure.instAlgebra K71
local instance : Algebra.IsAlgebraic ℚ L71 := Algebra.IsAlgebraic.trans ℚ K71 L71
local instance : IsAlgClosure ℚ L71 := ⟨inferInstance,inferInstance⟩
local instance : IsGalois ℚ L71 := IsAlgClosure.isGalois _ _
local instance : IsGalois K71 L71 := IsAlgClosure.isGalois _ _
local instance : DecidableEq K71 := Classical.decEq _
local instance : DecidableEq L71 := Classical.decEq _
local instance : DecidableEq ℚ := Classical.decEq _
local instance : Fact (Nat.Prime 3) := ⟨by decide⟩

theorem actual_rational_lift_fixed
    (P:RP71) (Q:AQ71) (hQ:3 • Q=actualRationalPoint P) :
    3 • Q ∈ fixed H71 AQ71 := by
  intro g
  change g.val • (3 • Q)=3 • Q
  rw [hQ]
  exact actualRationalPoint_fixed P g.val

theorem actual_H71_point_locally_constant (Q:AQ71) (g:H71) :
    ∀ᶠ h in 𝓝 g, h • Q=g • Q := by
  have ht : Tendsto (Subtype.val : H71 → GQ71) (𝓝 g) (𝓝 (g:GQ71)) :=
    continuous_subtype_val.continuousAt
  have hh := ht.eventually (point_locally_constant EQ71 Q g.val)
  filter_upwards [hh] with h hh'
  exact hh'

theorem actual_K71_canonical_Kummer_continuous
    (P:RP71) (Q:AQ71) (hQ:3 • Q=actualRationalPoint P) :
    LocallyConstantMap H71 VQ71
      (cocycle 3 Q (actual_rational_lift_fixed P Q hQ) : H71 → VQ71) := by
  exact kummer_locallyConstant 3 Q (actual_rational_lift_fixed P Q hQ)
    (actual_H71_point_locally_constant Q)

theorem actual_rational_Kummer_exists_continuous_plus_parity
    (P:RP71) :
    ∃ (Q:AQ71) (hQ:3 • Q=actualRationalPoint P),
      let c : CH71 := cocycle 3 Q (actual_rational_lift_fixed P Q hQ)
      LocallyConstantMap H71 VQ71 (evalFun c) ∧
      ∀ n:H71, n∈actionKernel H71 VQ71 →
        evalFun c (conjElt H71 complexConj71 conj_normalizes_H71 n) =
          complexConj71 • evalFun c n := by
  obtain ⟨Q,hQ⟩ := actualRationalPoint_has_third P
  refine ⟨Q,hQ,?_⟩
  exact ⟨actual_K71_canonical_Kummer_continuous P Q hQ,
    actual_rational_Kummer_plus_parity P Q hQ⟩

#print axioms actual_rational_lift_fixed
#print axioms actual_H71_point_locally_constant
#print axioms actual_K71_canonical_Kummer_continuous
#print axioms actual_rational_Kummer_exists_continuous_plus_parity
end
end CrossCloseHardParity
