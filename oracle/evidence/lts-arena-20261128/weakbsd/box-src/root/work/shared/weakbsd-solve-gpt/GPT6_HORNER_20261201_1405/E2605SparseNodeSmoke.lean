import GapEncoding
import Audited2605Scale
/-!
One real, certified exponential endpoint at the actual self-dual scale of
E2605, combined with exact sparse Horner arithmetic (two illustrative
nonzero terms, NOT the whole E2605 Euler polynomial). This is a true
end-to-end smoke test of the certificate infrastructure, not an E2605 BSD
proof or the full 100000-coefficient witness.
-/
namespace GPT6FixedPoint
open Real

theorem E2605_real_exp_one_coarse :
    (999000:ℝ)/1000000 ≤ Real.exp (-FearlessExplicit2605.C) ∧
    Real.exp (-FearlessExplicit2605.C) ≤ (1000000:ℝ)/1000000 := by
  obtain ⟨hl,hu⟩ := GPT6Audit.E2605_explicit_scale_bounds
  have hex : (-FearlessExplicit2605.C) + 1 ≤
      Real.exp (-FearlessExplicit2605.C) := Real.add_one_le_exp _
  have hpos : (0:ℝ) ≤ FearlessExplicit2605.C := by linarith
  have hmax : Real.exp (-FearlessExplicit2605.C) ≤ 1 := by
    calc
      _ ≤ Real.exp 0 := Real.exp_le_exp.mpr (by linarith)
      _ = 1 := Real.exp_zero
  constructor <;> norm_num at * <;> linarith

/-- A small concrete polynomial (q + 2*q^17) at the genuine E2605 heat
scale, to establish a working TRUE transcendental-value-to-integer-Horner
pipeline. The full actual E2605 Fourier prefix is a separate task. -/
theorem E2605_two_term_sparse_node_verified :
    ((sparseNodeLower 1000000 999000 1 [(1,16),(2,0)]:ℕ):ℝ)/1000000 ≤
      evaluateTerms (decodeGaps 1 [(1,16),(2,0)])
        (Real.exp (-FearlessExplicit2605.C)) ∧
    evaluateTerms (decodeGaps 1 [(1,16),(2,0)])
      (Real.exp (-FearlessExplicit2605.C)) ≤
      ((sparseNodeUpper 1000000 1000000 1 [(1,16),(2,0)]:ℕ):ℝ)/1000000 := by
  exact decoded_sparse_interval 1000000 999000 1000000 1
    [(1,16),(2,0)] (by norm_num) _ E2605_real_exp_one_coarse.1
      E2605_real_exp_one_coarse.2

#print axioms E2605_real_exp_one_coarse
#print axioms E2605_two_term_sparse_node_verified
end GPT6FixedPoint
