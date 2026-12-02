import CoeffGroup25K_013
import PairListSemantics
/-! Group 013 independent kernel-filtered data receipts, 120
actual coefficients. Pure integer arithmetic for both sign tables.
The coefficient reality match is imported from groupMatches. -/
namespace GPT6CoeffCertified25K
set_option maxHeartbeats 100000000
set_option maxRecDepth 20000
def posPairData_013 : List (ℕ × ℕ) := [(6497,60), (6521,22), (6561,81), (6569,26), (6581,82), (6597,162), (6613,68), (6641,300), (6661,162), (6673,126), (6689,34), (6697,36), (6701,70), (6713,154), (6737,62), (6757,260), (6761,38), (6781,150), (6793,134), (6829,154), (6877,138), (6893,140), (6949,30), (6953,12), (6957,102), (6961,162), (6977,142), (6997,78), (7033,252)]
def negPairData_013 : List (ℕ × ℕ) := [(6449,14), (6469,126), (6473,86), (6481,18), (6529,130), (6553,74), (6577,162), (6617,60), (6637,122), (6649,60), (6653,106), (6709,50), (6733,6), (6749,76), (6813,54), (6817,4), (6833,94), (6841,42), (6849,114), (6857,122), (6869,110), (6889,83), (6917,158), (6921,150), (6929,230), (6989,300), (7001,70), (7013,34)]
theorem posPairData_valid_013 :
  GPT6CoeffTable.positivePairsOf groupPairs_013 = posPairData_013 := by decide
theorem negPairData_valid_013 :
  GPT6CoeffTable.negativePairsOf groupPairs_013 = negPairData_013 := by decide
def allowedRange_013 : List ℕ :=
  ((List.range 604).map (fun n => n+6438)).filter
    (fun n => n%4=1 ∧ ¬5 ∣ n ∧ ¬521 ∣ n)
theorem allowedRange_exact_013 : groupIndices_013 = allowedRange_013 := by decide
#print axioms posPairData_valid_013
#print axioms negPairData_valid_013
#print axioms allowedRange_exact_013
end GPT6CoeffCertified25K
