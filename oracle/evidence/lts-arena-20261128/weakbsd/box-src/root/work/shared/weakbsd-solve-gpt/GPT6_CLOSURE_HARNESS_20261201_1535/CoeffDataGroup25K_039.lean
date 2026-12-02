import CoeffGroup25K_039
import PairListSemantics
/-! Group 039 independent kernel-filtered data receipts, 120
actual coefficients. Pure integer arithmetic for both sign tables.
The coefficient reality match is imported from groupMatches. -/
namespace GPT6CoeffCertified25K
set_option maxHeartbeats 100000000
set_option maxRecDepth 20000
def posPairData_039 : List (ℕ × ℕ) := [(22109,170), (22117,100), (22129,30), (22157,58), (22181,420), (22189,90), (22201,47), (22213,540), (22217,420), (22229,146), (22237,20), (22261,28), (22273,206), (22277,62), (22293,114), (22321,24), (22349,250), (22393,294), (22417,340), (22441,230), (22457,20), (22469,290), (22481,190), (22509,300), (22529,204), (22541,70), (22589,266), (22601,468), (22613,274)]
def negPairData_039 : List (ℕ × ℕ) := [(22093,294), (22133,274), (22153,234), (22193,34), (22257,78), (22301,500), (22313,420), (22369,274), (22373,132), (22381,282), (22397,298), (22409,106), (22433,46), (22437,162), (22453,174), (22501,2), (22549,14), (22573,186), (22581,252), (22621,22), (22633,348), (22637,262), (22669,26)]
theorem posPairData_valid_039 :
  GPT6CoeffTable.positivePairsOf groupPairs_039 = posPairData_039 := by decide
theorem negPairData_valid_039 :
  GPT6CoeffTable.negativePairsOf groupPairs_039 = negPairData_039 := by decide
def allowedRange_039 : List ℕ :=
  ((List.range 600).map (fun n => n+22074)).filter
    (fun n => n%4=1 ∧ ¬5 ∣ n ∧ ¬521 ∣ n)
theorem allowedRange_exact_039 : groupIndices_039 = allowedRange_039 := by decide
#print axioms posPairData_valid_039
#print axioms negPairData_valid_039
#print axioms allowedRange_exact_039
end GPT6CoeffCertified25K
