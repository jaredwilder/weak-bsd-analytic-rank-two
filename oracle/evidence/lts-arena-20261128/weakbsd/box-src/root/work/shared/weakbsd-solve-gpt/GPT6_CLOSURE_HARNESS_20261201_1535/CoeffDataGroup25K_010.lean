import CoeffGroup25K_010
import PairListSemantics
/-! Group 010 independent kernel-filtered data receipts, 107
actual coefficients. Pure integer arithmetic for both sign tables.
The coefficient reality match is imported from groupMatches. -/
namespace GPT6CoeffCertified25K
set_option maxHeartbeats 100000000
set_option maxRecDepth 20000
def posPairData_010 : List (ℕ × ℕ) := [(4717,140), (4721,50), (4729,90), (4733,74), (4753,126), (4761,69), (4789,110), (4849,84), (4861,138), (4869,126), (4877,122), (4909,6), (4941,90), (4949,14), (4961,110), (4981,68), (5009,130), (5013,114), (5017,260), (5021,22), (5121,78), (5141,252), (5153,46), (5161,228), (5197,58), (5209,10), (5213,12), (5237,142)]
def negPairData_010 : List (ℕ × ℕ) := [(4709,36), (4777,20), (4793,26), (4797,180), (4801,130), (4813,134), (4817,82), (4889,134), (4901,230), (4913,60), (4933,66), (4937,58), (4957,138), (4969,74), (4973,134), (4993,126), (5041,71), (5057,204), (5069,44), (5077,142), (5081,118), (5101,102), (5113,106), (5189,34), (5193,6), (5233,14)]
theorem posPairData_valid_010 :
  GPT6CoeffTable.positivePairsOf groupPairs_010 = posPairData_010 := by decide
theorem negPairData_valid_010 :
  GPT6CoeffTable.negativePairsOf groupPairs_010 = negPairData_010 := by decide
def allowedRange_010 : List ℕ :=
  ((List.range 536).map (fun n => n+4702)).filter
    (fun n => n%4=1 ∧ ¬5 ∣ n ∧ ¬521 ∣ n)
theorem allowedRange_exact_010 : groupIndices_010 = allowedRange_010 := by decide
#print axioms posPairData_valid_010
#print axioms negPairData_valid_010
#print axioms allowedRange_exact_010
end GPT6CoeffCertified25K
