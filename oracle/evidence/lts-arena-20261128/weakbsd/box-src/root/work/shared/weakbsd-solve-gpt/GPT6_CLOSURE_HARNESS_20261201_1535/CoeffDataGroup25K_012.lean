import CoeffGroup25K_012
import PairListSemantics
/-! Group 012 independent kernel-filtered data receipts, 120
actual coefficients. Pure integer arithmetic for both sign tables.
The coefficient reality match is imported from groupMatches. -/
namespace GPT6CoeffCertified25K
set_option maxHeartbeats 100000000
set_option maxRecDepth 20000
def posPairData_012 : List (ℕ × ℕ) := [(5857,18), (5861,62), (5877,78), (5881,150), (5897,22), (5929,77), (5933,20), (5941,252), (5953,114), (5981,118), (5993,228), (6029,154), (6057,138), (6073,154), (6089,134), (6093,6), (6109,140), (6113,146), (6217,42), (6229,146), (6253,46), (6257,158), (6269,74), (6273,60), (6301,150), (6309,30), (6317,58), (6373,34), (6409,120), (6413,154), (6421,78)]
def negPairData_012 : List (ℕ × ℕ) := [(5849,70), (5869,90), (5913,54), (5917,180), (5949,150), (5989,196), (6001,68), (6037,82), (6053,94), (6101,50), (6121,90), (6133,14), (6137,38), (6161,20), (6173,106), (6197,142), (6201,252), (6221,122), (6241,79), (6277,158), (6329,154), (6337,142), (6341,28), (6353,146), (6361,138), (6381,90), (6389,110), (6397,118), (6401,52), (6437,220)]
theorem posPairData_valid_012 :
  GPT6CoeffTable.positivePairsOf groupPairs_012 = posPairData_012 := by decide
theorem negPairData_valid_012 :
  GPT6CoeffTable.negativePairsOf groupPairs_012 = negPairData_012 := by decide
def allowedRange_012 : List ℕ :=
  ((List.range 600).map (fun n => n+5838)).filter
    (fun n => n%4=1 ∧ ¬5 ∣ n ∧ ¬521 ∣ n)
theorem allowedRange_exact_012 : groupIndices_012 = allowedRange_012 := by decide
#print axioms posPairData_valid_012
#print axioms negPairData_valid_012
#print axioms allowedRange_exact_012
end GPT6CoeffCertified25K
