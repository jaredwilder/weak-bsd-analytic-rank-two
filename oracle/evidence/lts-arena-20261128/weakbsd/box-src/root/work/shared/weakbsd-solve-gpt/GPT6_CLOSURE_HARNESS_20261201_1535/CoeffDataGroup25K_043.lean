import CoeffGroup25K_043
import PairListSemantics
/-! Group 043 independent kernel-filtered data receipts, 105
actual coefficients. Pure integer arithmetic for both sign tables.
The coefficient reality match is imported from groupMatches. -/
namespace GPT6CoeffCertified25K
set_option maxHeartbeats 100000000
set_option maxRecDepth 20000
def posPairData_043 : List (ℕ × ℕ) := [(24509,310), (24533,206), (24557,204), (24593,254), (24649,327), (24653,180), (24677,62), (24697,38), (24737,460), (24749,314), (24781,282), (24793,314), (24821,178), (24853,580), (24869,516), (24917,302), (24949,60), (24953,86), (24961,180), (24977,238), (24989,10)]
def negPairData_043 : List (ℕ × ℕ) := [(24481,210), (24517,162), (24561,30), (24601,108), (24641,100), (24669,150), (24701,12), (24709,94), (24713,420), (24733,246), (24741,258), (24777,42), (24797,396), (24809,310), (24841,250), (24877,218), (24889,230), (24901,92), (24929,36), (24941,70), (24973,168), (24993,174)]
theorem posPairData_valid_043 :
  GPT6CoeffTable.positivePairsOf groupPairs_043 = posPairData_043 := by decide
theorem negPairData_valid_043 :
  GPT6CoeffTable.negativePairsOf groupPairs_043 = negPairData_043 := by decide
def allowedRange_043 : List ℕ :=
  ((List.range 527).map (fun n => n+24474)).filter
    (fun n => n%4=1 ∧ ¬5 ∣ n ∧ ¬521 ∣ n)
theorem allowedRange_exact_043 : groupIndices_043 = allowedRange_043 := by decide
#print axioms posPairData_valid_043
#print axioms negPairData_valid_043
#print axioms allowedRange_exact_043
end GPT6CoeffCertified25K
