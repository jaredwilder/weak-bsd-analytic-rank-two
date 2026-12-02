import CoeffGroup25K_007
import PairListSemantics
/-! Group 007 independent kernel-filtered data receipts, 100
actual coefficients. Pure integer arithmetic for both sign tables.
The coefficient reality match is imported from groupMatches. -/
namespace GPT6CoeffCertified25K
set_option maxHeartbeats 100000000
set_option maxRecDepth 20000
def posPairData_007 : List (ℕ × ℕ) := [(3209,106), (3217,18), (3249,57), (3253,114), (3301,98), (3313,114), (3349,4), (3357,42), (3373,6), (3469,90), (3509,110), (3533,26), (3557,98), (3573,114), (3577,42), (3593,106), (3601,108), (3609,6), (3613,86), (3617,82), (3649,100), (3653,60), (3677,118)]
def negPairData_007 : List (ℕ × ℕ) := [(3221,110), (3229,54), (3233,140), (3257,22), (3277,140), (3281,28), (3293,20), (3321,90), (3329,50), (3341,12), (3361,30), (3389,10), (3393,180), (3413,14), (3433,54), (3449,86), (3457,78), (3461,62), (3481,59), (3497,156), (3501,102), (3517,118), (3529,70), (3541,50), (3581,118), (3589,36), (3637,78), (3673,74), (3681,18), (3697,98)]
theorem posPairData_valid_007 :
  GPT6CoeffTable.positivePairsOf groupPairs_007 = posPairData_007 := by decide
theorem negPairData_valid_007 :
  GPT6CoeffTable.negativePairsOf groupPairs_007 = negPairData_007 := by decide
def allowedRange_007 : List ℕ :=
  ((List.range 500).map (fun n => n+3198)).filter
    (fun n => n%4=1 ∧ ¬5 ∣ n ∧ ¬521 ∣ n)
theorem allowedRange_exact_007 : groupIndices_007 = allowedRange_007 := by decide
#print axioms posPairData_valid_007
#print axioms negPairData_valid_007
#print axioms allowedRange_exact_007
end GPT6CoeffCertified25K
