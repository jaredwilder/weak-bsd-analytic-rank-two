import CoeffGroup25K_026
import PairListSemantics
/-! Group 026 independent kernel-filtered data receipts, 120
actual coefficients. Pure integer arithmetic for both sign tables.
The coefficient reality match is imported from groupMatches. -/
namespace GPT6CoeffCertified25K
set_option maxHeartbeats 100000000
set_option maxRecDepth 20000
def posPairData_026 : List (ℕ × ℕ) := [(14261,348), (14297,142), (14321,178), (14369,226), (14373,126), (14393,68), (14409,6), (14449,14), (14453,252), (14461,150), (14473,340), (14521,252), (14533,226), (14549,50), (14557,202), (14561,238), (14621,170), (14629,130), (14633,166), (14641,121), (14661,162), (14669,230), (14681,252), (14701,300), (14733,186), (14741,242), (14801,190), (14821,222), (14841,108)]
def negPairData_026 : List (ℕ × ℕ) := [(14257,364), (14281,170), (14293,174), (14309,100), (14341,158), (14357,238), (14381,12), (14389,210), (14401,2), (14417,300), (14437,222), (14481,18), (14489,134), (14501,92), (14517,78), (14537,122), (14569,116), (14589,234), (14593,194), (14653,54), (14657,242), (14677,324), (14689,76), (14713,234), (14717,118), (14737,238), (14753,94), (14761,100), (14797,218), (14813,214), (14837,4)]
theorem posPairData_valid_026 :
  GPT6CoeffTable.positivePairsOf groupPairs_026 = posPairData_026 := by decide
theorem negPairData_valid_026 :
  GPT6CoeffTable.negativePairsOf groupPairs_026 = negPairData_026 := by decide
def allowedRange_026 : List ℕ :=
  ((List.range 600).map (fun n => n+14254)).filter
    (fun n => n%4=1 ∧ ¬5 ∣ n ∧ ¬521 ∣ n)
theorem allowedRange_exact_026 : groupIndices_026 = allowedRange_026 := by decide
#print axioms posPairData_valid_026
#print axioms negPairData_valid_026
#print axioms allowedRange_exact_026
end GPT6CoeffCertified25K
