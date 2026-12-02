import CoeffGroup25K_001
import PairListSemantics
/-! Group 001 independent kernel-filtered data receipts, 80
actual coefficients. Pure integer arithmetic for both sign tables.
The coefficient reality match is imported from groupMatches. -/
namespace GPT6CoeffCertified25K
set_option maxHeartbeats 100000000
set_option maxRecDepth 20000
def posPairData_001 : List (ℕ × ℕ) := [(409,6), (421,30), (441,21), (477,42), (509,10), (533,60), (577,2), (593,46), (601,10), (629,4), (637,42), (657,18), (661,50), (689,84), (709,30), (757,18), (761,38), (769,50), (801,30)]
def negPairData_001 : List (ℕ × ℕ) := [(401,2), (433,34), (449,14), (457,42), (461,38), (481,12), (493,20), (529,23), (541,42), (549,30), (557,38), (569,26), (613,34), (617,38), (641,50), (653,26), (673,46), (677,2), (697,20), (701,10), (729,27), (733,54), (773,34), (793,60), (797,22)]
theorem posPairData_valid_001 :
  GPT6CoeffTable.positivePairsOf groupPairs_001 = posPairData_001 := by decide
theorem negPairData_valid_001 :
  GPT6CoeffTable.negativePairsOf groupPairs_001 = negPairData_001 := by decide
def allowedRange_001 : List ℕ :=
  ((List.range 404).map (fun n => n+398)).filter
    (fun n => n%4=1 ∧ ¬5 ∣ n ∧ ¬521 ∣ n)
theorem allowedRange_exact_001 : groupIndices_001 = allowedRange_001 := by decide
#print axioms posPairData_valid_001
#print axioms negPairData_valid_001
#print axioms allowedRange_exact_001
end GPT6CoeffCertified25K
