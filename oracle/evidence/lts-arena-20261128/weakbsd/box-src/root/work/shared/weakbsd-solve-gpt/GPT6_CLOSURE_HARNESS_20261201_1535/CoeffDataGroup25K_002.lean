import CoeffGroup25K_002
import PairListSemantics
/-! Group 002 independent kernel-filtered data receipts, 79
actual coefficients. Pure integer arithmetic for both sign tables.
The coefficient reality match is imported from groupMatches. -/
namespace GPT6CoeffCertified25K
set_option maxHeartbeats 100000000
set_option maxRecDepth 20000
def posPairData_002 : List (ℕ × ℕ) := [(809,10), (821,50), (841,71), (873,54), (881,50), (909,6), (937,38), (949,36), (953,26), (977,62), (981,18), (1009,30), (1021,22), (1033,6), (1037,20), (1069,26), (1089,33), (1093,66), (1109,50), (1129,54), (1153,66), (1157,60), (1181,10), (1189,100)]
def negPairData_002 : List (ℕ × ℕ) := [(829,54), (833,14), (853,46), (857,58), (877,58), (901,28), (929,46), (941,58), (961,31), (997,62), (1013,46), (1017,42), (1049,10), (1053,54), (1061,62), (1073,20), (1097,58), (1117,42), (1193,26)]
theorem posPairData_valid_002 :
  GPT6CoeffTable.positivePairsOf groupPairs_002 = posPairData_002 := by decide
theorem negPairData_valid_002 :
  GPT6CoeffTable.negativePairsOf groupPairs_002 = negPairData_002 := by decide
def allowedRange_002 : List ℕ :=
  ((List.range 396).map (fun n => n+802)).filter
    (fun n => n%4=1 ∧ ¬5 ∣ n ∧ ¬521 ∣ n)
theorem allowedRange_exact_002 : groupIndices_002 = allowedRange_002 := by decide
#print axioms posPairData_valid_002
#print axioms negPairData_valid_002
#print axioms allowedRange_exact_002
end GPT6CoeffCertified25K
