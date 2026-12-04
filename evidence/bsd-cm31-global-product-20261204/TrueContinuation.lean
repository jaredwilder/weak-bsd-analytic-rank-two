import AnalyticProduct
import AuxProductActual
namespace BSDExcept
local instance : Fact (∀ r:ℚ,r^2 ≠ (-31:ℚ)+0*r) := ⟨fun r h=>by nlinarith [sq_nonneg r]⟩
theorem true_native_product_gate :
    ∃ Laux : ℂ → ℂ,
      HasseWeil.HasAnalyticContinuation Et Laux ∧ Laux 1 ≠ 0 ∧
      HasseWeil.HasAnalyticContinuation EK (GPT6ActualAuxProduct.analyticTwistProduct Laux) ∧
      (deriv (GPT6ActualAuxProduct.analyticTwistProduct Laux) 1 = 0 ↔
        FearlessExplicitClose.H 1 = 0) := by
  obtain ⟨L,hc,hn,hd⟩ := GPT6ActualAuxProduct.actual_E2605_E80755_twist_product_full_analytic_gate
  exact ⟨L,hc,hn,native_global_continuation FearlessExplicitClose.continuation hc,hd⟩
#print axioms true_native_product_gate
end BSDExcept
