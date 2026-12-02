import ActualRankZeroIntegerGate
import Actual80755OnePassCoefficients
import Mathlib
/-!
Full analytic E80755 rankzero becomes ONE pure integral inequality
on a single verified Gaussian histogram plus a 875000-step integer
ledger. Every original a_n is exactly identified with the executable
integer coefficient. A successful kernel check of `hcheck` is the
last, deliberately UNPROVED 875000 witness obligation. This does
not itself imply the E2605 first Mellin derivative vanishes.
-/
namespace BSDKernelFixedPoint
set_option maxHeartbeats 100000000
set_option maxRecDepth 20000
open FearlessSquarefreeAnalytic

def fast875Coeff (hist:Array ℤ) (n:ℕ) : ℤ :=
  FearlessSquarefreeCoeff.χJ 80755 n *
     (if n < 935 then hc n else hist.getD n 0)

/-- True full index range: the EXECUTABLE 875000 witness coefficient
agrees with actual Hasse-Weil LFunction for every positive n<=875000. -/
theorem fast875Coeff_matches_TRUE_HasseWeil (n:ℕ)
    (hn:n≠0) (hnK:n≤875000) :
  (W 80755).LFunction n =
       fast875Coeff (GPT6CMHistogram.cmHistogramOnePass 875000) n := by
  have htwist := GPT62AuxTwist.coeff_odd_squarefree 80755
    (by decide : Odd 80755)
    GPT62AuxTwist.squarefree_80755 (by decide : ¬3∣80755) n hn
  change (W 80755).LFunction n =
     FearlessSquarefreeCoeff.χJ 80755 n * E32Q.LFunction n at htwist
  by_cases hsmall:n<935
  · rw [htwist,E32_LFunction_eq_hc]
    simp [fast875Coeff,hsmall]
  · have hs : Nat.sqrt 875000=935 := by decide +kernel
    have hb:Nat.sqrt 875000≤n := by omega
    have he := GPT6Aux80755Pos.true_CM_coefficient_from_onepass_histogram
      875000 n hb hnK
    rw [htwist,he]
    simp [fast875Coeff,hsmall]

/-- ONE-pass executable actual 875000-term arithmetic. Its numerical
value is not asserted here. No imported Python data. -/
def true875Ledger : LedgerState :=
  let hist := GPT6CMHistogram.cmHistogramOnePass 875000
  ledger (fast875Coeff hist) S L U 875000

/-- The strongest actual numerical kernel goal: IF the single STRICT
comparison of two explicit integers is verified by Lean, TRUE
E80755 analytic rank zero follows without external numerical trust.
Nothing here assumes rank zero, vanishing of the first derivative,
or BSD for E2605. -/
theorem TRUE_aux_E80755_rankzero_iff_FINITE_CHECK_sufficient
    (hcheck:
      2*(upper S U (875000+1):ℤ)*(S:ℤ) <
      true875Ledger.total*((S-U:ℕ):ℤ)) :
    ∃ Lfun:ℂ→ℂ,
      HasseWeil.HasAnalyticContinuation (W 80755).toAffine Lfun ∧
      meromorphicOrderAt Lfun 1=0 := by
  have hcoeff : ∀k<875000,
      GPT62AuxTwist.a k = ((fast875Coeff
        (GPT6CMHistogram.cmHistogramOnePass 875000) (k+1):ℤ):ℝ) := by
    intro k hk
    have h := fast875Coeff_matches_TRUE_HasseWeil (k+1) (by omega) (by omega)
    unfold GPT62AuxTwist.a
    exact_mod_cast h
  exact actual_E80755_rank_zero_of_ONE_integer_ledger_check
      (fast875Coeff (GPT6CMHistogram.cmHistogramOnePass 875000))
      hcoeff hcheck

#print axioms fast875Coeff_matches_TRUE_HasseWeil
#print axioms TRUE_aux_E80755_rankzero_iff_FINITE_CHECK_sufficient
end BSDKernelFixedPoint
