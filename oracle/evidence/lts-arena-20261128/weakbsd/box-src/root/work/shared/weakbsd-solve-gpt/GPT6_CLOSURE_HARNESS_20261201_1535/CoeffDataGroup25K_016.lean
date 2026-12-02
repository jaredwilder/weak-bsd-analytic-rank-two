import CoeffGroup25K_016
import PairListSemantics
/-! Group 016 independent kernel-filtered data receipts, 120
actual coefficients. Pure integer arithmetic for both sign tables.
The coefficient reality match is imported from groupMatches. -/
namespace GPT6CoeffCertified25K
set_option maxHeartbeats 100000000
set_option maxRecDepth 20000
def posPairData_016 : List (ℕ × ℕ) := [(8269,26), (8293,94), (8317,182), (8329,150), (8333,300), (8361,138), (8381,130), (8429,154), (8461,38), (8469,174), (8477,182), (8489,156), (8521,170), (8537,182), (8597,178), (8629,46), (8633,180), (8641,142), (8649,93), (8653,20), (8677,162), (8737,82), (8741,158), (8749,276), (8761,150), (8801,12), (8833,66), (8837,2)]
def negPairData_016 : List (ℕ × ℕ) := [(8249,84), (8273,46), (8281,161), (8297,182), (8321,308), (8353,174), (8357,220), (8369,50), (8377,102), (8389,34), (8433,114), (8473,60), (8497,340), (8501,110), (8513,14), (8541,108), (8573,86), (8577,78), (8581,130), (8593,300), (8609,94), (8621,52), (8669,170), (8681,182), (8689,30), (8693,146), (8713,186), (8753,34), (8793,186), (8821,178), (8829,54)]
theorem posPairData_valid_016 :
  GPT6CoeffTable.positivePairsOf groupPairs_016 = posPairData_016 := by decide
theorem negPairData_valid_016 :
  GPT6CoeffTable.negativePairsOf groupPairs_016 = negPairData_016 := by decide
def allowedRange_016 : List ℕ :=
  ((List.range 600).map (fun n => n+8242)).filter
    (fun n => n%4=1 ∧ ¬5 ∣ n ∧ ¬521 ∣ n)
theorem allowedRange_exact_016 : groupIndices_016 = allowedRange_016 := by decide
#print axioms posPairData_valid_016
#print axioms negPairData_valid_016
#print axioms allowedRange_exact_016
end GPT6CoeffCertified25K
