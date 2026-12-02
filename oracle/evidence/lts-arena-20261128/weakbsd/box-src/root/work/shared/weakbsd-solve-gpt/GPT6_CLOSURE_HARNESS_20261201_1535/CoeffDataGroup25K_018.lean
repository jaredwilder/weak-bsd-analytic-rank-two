import CoeffGroup25K_018
import PairListSemantics
/-! Group 018 independent kernel-filtered data receipts, 120
actual coefficients. Pure integer arithmetic for both sign tables.
The coefficient reality match is imported from groupMatches. -/
namespace GPT6CoeffCertified25K
set_option maxHeartbeats 100000000
set_option maxRecDepth 20000
def posPairData_018 : List (ℕ × ℕ) := [(9457,98), (9473,194), (9477,162), (9509,4), (9521,178), (9529,324), (9533,106), (9549,186), (9553,260), (9577,220), (9601,190), (9629,10), (9649,114), (9657,60), (9701,60), (9721,150), (9733,194), (9769,90), (9797,36), (9809,4), (9833,74), (9873,174), (9901,198), (9941,142), (9949,86), (9953,52), (9973,114), (10001,132), (10037,178), (10049,204)]
def negPairData_018 : List (ℕ × ℕ) := [(9461,50), (9469,76), (9497,122), (9593,252), (9613,6), (9621,78), (9653,14), (9661,138), (9673,52), (9677,58), (9689,70), (9697,162), (9749,110), (9773,180), (9781,82), (9801,99), (9817,198), (9829,30), (9837,198), (9841,108), (9857,178), (9881,300), (9893,228), (9929,170), (9981,150), (9997,300), (10009,6)]
theorem posPairData_valid_018 :
  GPT6CoeffTable.positivePairsOf groupPairs_018 = posPairData_018 := by decide
theorem negPairData_valid_018 :
  GPT6CoeffTable.negativePairsOf groupPairs_018 = negPairData_018 := by decide
def allowedRange_018 : List ℕ :=
  ((List.range 600).map (fun n => n+9450)).filter
    (fun n => n%4=1 ∧ ¬5 ∣ n ∧ ¬521 ∣ n)
theorem allowedRange_exact_018 : groupIndices_018 = allowedRange_018 := by decide
#print axioms posPairData_valid_018
#print axioms negPairData_valid_018
#print axioms allowedRange_exact_018
end GPT6CoeffCertified25K
