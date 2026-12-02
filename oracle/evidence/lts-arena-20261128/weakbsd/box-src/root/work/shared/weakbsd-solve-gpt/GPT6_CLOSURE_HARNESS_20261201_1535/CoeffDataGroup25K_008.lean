import CoeffGroup25K_008
import PairListSemantics
/-! Group 008 independent kernel-filtered data receipts, 100
actual coefficients. Pure integer arithmetic for both sign tables.
The coefficient reality match is imported from groupMatches. -/
namespace GPT6CoeffCertified25K
set_option maxHeartbeats 100000000
set_option maxRecDepth 20000
def posPairData_008 : List (ℕ × ℕ) := [(3721,39), (3757,78), (3761,50), (3793,66), (3821,122), (3833,106), (3853,6), (3869,84), (3877,62), (3889,34), (3897,102), (3929,70), (3973,220), (3977,180), (3989,50), (4013,26), (4041,42), (4069,156), (4073,74), (4093,54), (4097,60), (4113,126), (4121,132), (4129,46), (4141,20), (4149,114), (4181,28)]
def negPairData_008 : List (ℕ × ℕ) := [(3701,110), (3709,106), (3733,114), (3737,4), (3769,26), (3789,90), (3797,82), (3809,204), (3881,118), (3893,60), (3917,122), (3961,52), (3969,63), (4001,98), (4021,78), (4033,12), (4049,110), (4057,118), (4133,34), (4153,86), (4157,118), (4177,18)]
theorem posPairData_valid_008 :
  GPT6CoeffTable.positivePairsOf groupPairs_008 = posPairData_008 := by decide
theorem negPairData_valid_008 :
  GPT6CoeffTable.negativePairsOf groupPairs_008 = negPairData_008 := by decide
def allowedRange_008 : List ℕ :=
  ((List.range 500).map (fun n => n+3698)).filter
    (fun n => n%4=1 ∧ ¬5 ∣ n ∧ ¬521 ∣ n)
theorem allowedRange_exact_008 : groupIndices_008 = allowedRange_008 := by decide
#print axioms posPairData_valid_008
#print axioms negPairData_valid_008
#print axioms allowedRange_exact_008
end GPT6CoeffCertified25K
