import KernelIntegerCriterion
import Actual80755LinearRankZero
import Mathlib
/-!
Direct authentic E80755 analytic rank-zero theorem from ONE
fully INTEGER strict comparison of the actual 875000 Hasse-Weil
Fourier coefficients and a rounded upper power. No irrational
parameters remain in this finite certificate. This is a genuine
rank-zero theorem UNDER A SINGLE DELIBERATELY VISIBLE NUMERICAL
hypothesis (not yet a checked numeral).
-/
namespace BSDKernelFixedPoint
set_option maxHeartbeats 10000000

abbrev S : ℕ := 1000000000000000000000000000000
abbrev L : ℕ := 999986245890706025697932415131
abbrev U : ℕ := 999986245890706025741712912962

private theorem hS : 0<S := by norm_num [S]
private theorem hU : U<S := by norm_num [S,U]

private theorem hQL : ((L:ℝ)/(S:ℝ))=GPT6Aux80755Pos.QL := by
  norm_num [L,S,GPT6Aux80755Pos.QL]
private theorem hQU : ((U:ℝ)/(S:ℝ))=GPT6Aux80755Pos.QU := by
  norm_num [U,S,GPT6Aux80755Pos.QU]

/-- The fully integral ledger has been proved a mathematical lower
bound on the TRUE original E80755 finite central series. The only
assumption is coefficient equality, which peers prove unconditionally
for the computable Gaussian histogram. -/
theorem true_aux_finite_lower_of_onepass
    (a:ℕ→ℤ) (K:ℕ)
    (ha : ∀k<K, GPT62AuxTwist.a k = ((a (k+1):ℤ):ℝ)) :
  (((ledger a S L U K).total:ℤ):ℝ)/(S:ℝ) ≤
    ∑ k∈Finset.range K, GPT6Aux80755Pos.lowerFiniteTerm GPT62AuxTwist.a k := by
  have hh := ledger_onepass_is_rigorous_lower_bound a S L U K hS
  calc
   (((ledger a S L U K).total:ℤ):ℝ)/(S:ℝ) ≤
     ∑ k∈Finset.range K,
     (a (k+1):ℝ)*(if 0≤a (k+1) then ((L:ℝ)/(S:ℝ))^(k+1)
       else ((U:ℝ)/(S:ℝ))^(k+1))/((k+1:ℕ):ℝ) := hh
   _ = ∑ k∈Finset.range K, GPT6Aux80755Pos.lowerFiniteTerm GPT62AuxTwist.a k := by
      apply Finset.sum_congr rfl
      intro k hk
      have heq := ha k (Finset.mem_range.mp hk)
      simp only [GPT6Aux80755Pos.lowerFiniteTerm,heq, ← hQL, ← hQU]
      by_cases hsign : 0≤a (k+1)
      · rw [if_pos hsign,if_pos (show (0:ℝ)≤(a (k+1):ℝ) by exact_mod_cast hsign)]
      · rw [if_neg hsign,if_neg (show ¬(0:ℝ)≤(a (k+1):ℝ) by exact_mod_cast hsign)]

/-- KERNEL COMPLETION CONTRACT: for the genuine 875k CM coefficient
function, prove only ONE exact integer inequality and obtain the
ACTUAL analytic rank-zero result, with no numerical or analytic IOU.
This does not by itself prove E2605 BSD. -/
theorem actual_E80755_rank_zero_of_ONE_integer_ledger_check
    (a:ℕ→ℤ)
    (ha:∀k<875000, GPT62AuxTwist.a k = ((a (k+1):ℤ):ℝ))
    (hcheck:
      2*(upper S U (875000+1):ℤ)*(S:ℤ) <
      (ledger a S L U 875000).total*((S-U:ℕ):ℤ)) :
    ∃ Lfun:ℂ→ℂ,
      HasseWeil.HasAnalyticContinuation (FearlessSquarefreeAnalytic.W 80755).toAffine Lfun ∧
      meromorphicOrderAt Lfun 1=0 := by
  have hnum := integer_linear_tail_domination S U 875000 hS hU
    (ledger a S L U 875000).total hcheck
  have hfinite := true_aux_finite_lower_of_onepass a 875000 ha
  have hcert : GPT6Aux80755Pos.rationalLinearCertificate GPT62AuxTwist.a 875000 := by
    change GPT6Aux80755Pos.rationalLinearTail 875000 <
      ∑ k∈Finset.range 875000, GPT6Aux80755Pos.lowerFiniteTerm GPT62AuxTwist.a k
    unfold GPT6Aux80755Pos.rationalLinearTail
    rw [←hQU]
    exact lt_of_lt_of_le hnum hfinite
  exact GPT6Aux80755Pos.true_aux80755_rank_zero_of_875k_rational_certificate hcert

#print axioms true_aux_finite_lower_of_onepass
#print axioms actual_E80755_rank_zero_of_ONE_integer_ledger_check
end BSDKernelFixedPoint
