import CoeffGroup25K_038
import PairListSemantics
/-! Group 038 independent kernel-filtered data receipts, 120
actual coefficients. Pure integer arithmetic for both sign tables.
The coefficient reality match is imported from groupMatches. -/
namespace GPT6CoeffCertified25K
set_option maxHeartbeats 100000000
set_option maxRecDepth 20000
def posPairData_038 : List (ℕ × ℕ) := [(21493,174), (21517,262), (21537,222), (21577,58), (21589,270), (21613,294), (21617,158), (21649,130), (21661,138), (21689,230), (21701,290), (21737,182), (21753,294), (21757,42), (21773,166), (21789,234), (21881,218), (21913,140), (21929,10), (21941,92), (21961,70), (21969,174), (22001,98), (22013,86), (22037,242), (22073,26)]
def negPairData_038 : List (ℕ × ℕ) := [(21481,282), (21501,150), (21509,484), (21521,110), (21529,246), (21533,340), (21541,228), (21557,238), (21569,190), (21601,290), (21609,147), (21673,294), (21677,84), (21697,180), (21709,44), (21713,146), (21809,196), (21817,282), (21821,278), (21841,210), (21853,354), (21893,286), (21901,198), (21933,294), (21937,162), (21953,180), (21977,118), (21997,282), (22009,444), (22021,190), (22049,4), (22061,492), (22069,380)]
theorem posPairData_valid_038 :
  GPT6CoeffTable.positivePairsOf groupPairs_038 = posPairData_038 := by decide
theorem negPairData_valid_038 :
  GPT6CoeffTable.negativePairsOf groupPairs_038 = negPairData_038 := by decide
def allowedRange_038 : List ℕ :=
  ((List.range 600).map (fun n => n+21474)).filter
    (fun n => n%4=1 ∧ ¬5 ∣ n ∧ ¬521 ∣ n)
theorem allowedRange_exact_038 : groupIndices_038 = allowedRange_038 := by decide
#print axioms posPairData_valid_038
#print axioms negPairData_valid_038
#print axioms allowedRange_exact_038
end GPT6CoeffCertified25K
