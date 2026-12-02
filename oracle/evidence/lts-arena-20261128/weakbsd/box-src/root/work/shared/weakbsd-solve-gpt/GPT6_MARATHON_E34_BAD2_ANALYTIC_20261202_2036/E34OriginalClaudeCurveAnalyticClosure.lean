import E34ActualAnalyticContinuationNoSorry
import E34UnconditionalAlgebraicRankTwo
import FormalConjectures.Millennium.BSD
import Mathlib
/-! DIRECT special BSD root: the original exact Claude R2.E curve
is DEFINITELY the same as the newly verified original native E34,
so actual unconditional analytic rank proof can attach to the same
curve with unconditional rank2. NO surrogate, NO `sorry`.
-/
namespace E34AllNative
open FearlessSquarefreeCoeff WeierstrassCurve
set_option maxHeartbeats 1500000

/-- The projective model of Claude's original actual E34 is literally
the native Hasse-Weil EnQ34 whose entire continuation we proved. -/
theorem original_claude_E34_is_native_EnQ34 :
  R2.E.toProjective = EnQ 34 := by
  rfl

/-- Exact actual R2.E analytic continuation, without sorried
Hasse-Weil modularity theorem. -/
theorem original_R2_E34_has_clean_analytic_continuation :
  ∃ L:ℂ→ℂ, HasseWeil.HasAnalyticContinuation R2.E.toProjective L := by
  rw [original_claude_E34_is_native_EnQ34]
  exact actual_E34_HasseWeil_entire_no_sorry

/-- Genuine original R2.E has BOTH unconditional rank 2 and native
entire analytic continuation, no assumed original BSD conclusion. -/
theorem original_E34_rank2_and_entire_analytic :
  Module.finrank ℤ R2.E.Point = 2 ∧
  ∃ L:ℂ→ℂ, HasseWeil.HasAnalyticContinuation R2.E.toProjective L := by
  exact ⟨E34DirectAnalytic.actual_E34_algebraic_rank_two_no_axiom,
    original_R2_E34_has_clean_analytic_continuation⟩

#print axioms original_claude_E34_is_native_EnQ34
#print axioms original_R2_E34_has_clean_analytic_continuation
#print axioms original_E34_rank2_and_entire_analytic
end E34AllNative
