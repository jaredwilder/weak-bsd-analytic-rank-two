import OnePassCertifiedLedger
import ExecutableTrue80755Array
import Mathlib
/-!
The actual E80755 coefficient witnesses for the 802000 term central
value rankzero certificate, interpreted as a SINGLE exact O(K) integer
ledger instead of O(K²) recomputation. Numerical execution does NOT by
itself prove the strict positive inequality: a theorem must be checked.
-/
namespace BSDKernelFixedPoint
set_option maxHeartbeats 100000000
set_option maxRecDepth 20000

abbrev witnessS : ℕ := 1000000000000000000000000000000
abbrev witnessL : ℕ := 999986245890706025697932415131
abbrev witnessU : ℕ := 999986245890706025741712912962

def fastCoeff (hist:Array ℤ) (n:ℕ) : ℤ :=
  FearlessSquarefreeCoeff.χJ 80755 n *
     (if n < 895 then hc n
         else hist.getD n 0)

/-- Actual, mathematically proved Hasse-Weil Fourier coefficients.
This equality is true for every n in 1..802000, regardless of
whether numeric evaluation finishes. -/
theorem fastCoeff_matches_actual (hist:Array ℤ)
    (hh: hist=GPT6CMHistogram.cmHistogramOnePass 802000)
    (n:ℕ) (hn:n≠0) (hnK:n≤802000) :
  (FearlessSquarefreeAnalytic.W 80755).LFunction n = fastCoeff hist n := by
  subst hist
  exact GPT6Aux80755Pos.actual80755Coeff802000_matches_TRUE_HasseWeil n hn hnK

def trueFullLedger : LedgerState :=
  let hist := GPT6CMHistogram.cmHistogramOnePass 802000
  ledger (fastCoeff hist) witnessS witnessL witnessU 802000

#eval trueFullLedger.total
end BSDKernelFixedPoint
