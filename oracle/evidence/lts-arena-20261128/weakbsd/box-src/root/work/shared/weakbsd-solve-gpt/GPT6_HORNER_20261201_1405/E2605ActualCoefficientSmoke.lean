import E2605SparseNodeSmoke
import FearlessClose2605Final
/-!
Upgrade the two-term real Fourier certificate smoke test from illustrative
data to TWO ACTUAL E2605 L-function coefficients. Both coefficient identities
are certified by the real CM-squarefree family coefficient theorem, genuine
Jacobi character evaluation, and finite norm-form lattice counts in Lean.
This still does NOT prove the full 100000-term prefix or E2605 BSD.
-/
namespace GPT6FixedPoint
open FearlessSquarefreeAnalytic
set_option maxRecDepth 10000
set_option maxHeartbeats 10000000

theorem E2605_coefficient_1 :
    (W 2605).LFunction 1 = 1 := by
  have h := FearlessSquarefreeCoeff.En_family_coeff_sqfree 2605 (by decide)
    FearlessClose2605Final.squarefree_2605 (by decide) 1 (by decide)
  change (W 2605).LFunction 1 =
    (FearlessSquarefreeCoeff.χJ 2605) 1 * E32Q.LFunction 1 at h
  rw [E32_LFunction_eq_hc] at h
  have hh : hc 1 = 1 := by decide
  have hchi : (FearlessSquarefreeCoeff.χJ 2605) 1 = 1 := by
    change jacobiSym (1:ℤ) 2605 = 1
    norm_num
  simpa [hh,hchi] using h

theorem E2605_coefficient_17 :
    (W 2605).LFunction 17 = 2 := by
  have h := FearlessSquarefreeCoeff.En_family_coeff_sqfree 2605 (by decide)
    FearlessClose2605Final.squarefree_2605 (by decide) 17 (by decide)
  change (W 2605).LFunction 17 =
    (FearlessSquarefreeCoeff.χJ 2605) 17 * E32Q.LFunction 17 at h
  rw [E32_LFunction_eq_hc] at h
  have hh : hc 17 = 2 := by decide
  have hchi : (FearlessSquarefreeCoeff.χJ 2605) 17 = 1 := by
    change jacobiSym (17:ℤ) 2605 = 1
    norm_num
  simpa [hh,hchi] using h

theorem two_term_eq_real_E2605_LFunction (q : ℝ) :
    evaluateTerms (decodeGaps 1 [(1,16),(2,0)]) q =
      ((W 2605).LFunction 1:ℝ)*q^1 +
      ((W 2605).LFunction 17:ℝ)*q^17 := by
  simp [decodeGaps,evaluateTerms,E2605_coefficient_1,E2605_coefficient_17]

theorem actual_E2605_two_coeff_fourier_interval :
    ((sparseNodeLower 1000000 999000 1 [(1,16),(2,0)]:ℕ):ℝ)/1000000 ≤
      ((W 2605).LFunction 1:ℝ)*Real.exp (-FearlessExplicit2605.C)^1 +
      ((W 2605).LFunction 17:ℝ)*Real.exp (-FearlessExplicit2605.C)^17 ∧
    ((W 2605).LFunction 1:ℝ)*Real.exp (-FearlessExplicit2605.C)^1 +
      ((W 2605).LFunction 17:ℝ)*Real.exp (-FearlessExplicit2605.C)^17 ≤
      ((sparseNodeUpper 1000000 1000000 1 [(1,16),(2,0)]:ℕ):ℝ)/1000000 := by
  simpa only [two_term_eq_real_E2605_LFunction] using
    E2605_two_term_sparse_node_verified

#print axioms E2605_coefficient_1
#print axioms E2605_coefficient_17
#print axioms two_term_eq_real_E2605_LFunction
#print axioms actual_E2605_two_coeff_fourier_interval
end GPT6FixedPoint
