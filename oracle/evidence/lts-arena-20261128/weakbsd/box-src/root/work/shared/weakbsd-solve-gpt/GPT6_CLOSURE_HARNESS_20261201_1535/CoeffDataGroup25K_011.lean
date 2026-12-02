import CoeffGroup25K_011
import PairListSemantics
/-! Group 011 independent kernel-filtered data receipts, 120
actual coefficients. Pure integer arithmetic for both sign tables.
The coefficient reality match is imported from groupMatches. -/
namespace GPT6CoeffCertified25K
set_option maxHeartbeats 100000000
set_option maxRecDepth 20000
def posPairData_011 : List (ℕ × ℕ) := [(5261,38), (5281,82), (5333,146), (5341,42), (5353,28), (5381,130), (5413,126), (5449,86), (5477,2), (5501,10), (5517,102), (5521,130), (5553,114), (5573,94), (5597,140), (5617,220), (5629,204), (5693,86), (5717,142), (5729,36), (5769,150), (5777,84), (5809,44), (5821,150), (5837,84)]
def negPairData_011 : List (ℕ × ℕ) := [(5249,180), (5273,134), (5297,142), (5309,106), (5317,36), (5321,52), (5329,37), (5337,138), (5389,44), (5393,146), (5409,30), (5417,118), (5429,100), (5437,138), (5441,142), (5473,180), (5513,28), (5537,98), (5557,18), (5569,126), (5581,70), (5641,150), (5653,146), (5657,122), (5661,12), (5669,130), (5689,150), (5701,30), (5713,20), (5733,126), (5737,102), (5741,58), (5749,114), (5801,10), (5813,146)]
theorem posPairData_valid_011 :
  GPT6CoeffTable.positivePairsOf groupPairs_011 = posPairData_011 := by decide
theorem negPairData_valid_011 :
  GPT6CoeffTable.negativePairsOf groupPairs_011 = negPairData_011 := by decide
def allowedRange_011 : List ℕ :=
  ((List.range 600).map (fun n => n+5238)).filter
    (fun n => n%4=1 ∧ ¬5 ∣ n ∧ ¬521 ∣ n)
theorem allowedRange_exact_011 : groupIndices_011 = allowedRange_011 := by decide
#print axioms posPairData_valid_011
#print axioms negPairData_valid_011
#print axioms allowedRange_exact_011
end GPT6CoeffCertified25K
