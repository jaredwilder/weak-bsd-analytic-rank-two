import TrueContinuation
import ActualK31RankAtLeastThree
namespace BSDExcept
noncomputable section
local instance : Fact (∀ r:ℚ,r^2 ≠ (-31:ℚ)+0*r) := ⟨fun r h=>by nlinarith [sq_nonneg r]⟩
local instance : DecidableEq GPT6ActualAuxProduct.K31 := Classical.decEq _
theorem true_native_rank3_gate :
    3 ≤ Module.finrank ℤ EK.toAffine.Point ∧
    ∃ L : ℂ → ℂ, HasseWeil.HasAnalyticContinuation EK L ∧ L 1 = 0 ∧
      (deriv L 1 = 0 ↔ WeierstrassCurve.Affine.NumberField.WeakBSD CrossCloseE2605.E) := by
  refine ⟨?_, ?_⟩
  · convert GPT6CM31ExactRank.true_E2605_K31_MordellWeil_rank_ge_three using 1
    congr 1
  · obtain ⟨L,hc,hn,hK,hd⟩ := true_native_product_gate
    refine ⟨GPT6ActualAuxProduct.analyticTwistProduct L,hK,?_,?_⟩
    · simp [GPT6ActualAuxProduct.analyticTwistProduct,GPT6ActualAuxProduct.true_E2605_L_center_zero]
    · rw [hd]
      exact GPT6HardClose.E2605_weakBSD_iff_exact_first_half_Mellin_moment_zero.symm
#print axioms true_native_rank3_gate
end
end BSDExcept
