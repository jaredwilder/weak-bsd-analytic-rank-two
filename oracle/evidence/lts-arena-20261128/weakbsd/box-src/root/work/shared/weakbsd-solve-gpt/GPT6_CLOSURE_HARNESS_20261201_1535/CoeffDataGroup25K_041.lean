import CoeffGroup25K_041
import PairListSemantics
/-! Group 041 independent kernel-filtered data receipts, 120
actual coefficients. Pure integer arithmetic for both sign tables.
The coefficient reality match is imported from groupMatches. -/
namespace GPT6CoeffCertified25K
set_option maxHeartbeats 100000000
set_option maxRecDepth 20000
def posPairData_041 : List (ℕ × ℕ) := [(23321,122), (23329,260), (23353,154), (23357,298), (23413,420), (23473,306), (23481,282), (23533,52), (23549,214), (23553,306), (23557,222), (23569,84), (23593,246), (23633,46), (23669,274), (23697,258), (23701,572), (23729,340), (23733,306), (23761,110), (23797,196), (23813,286), (23833,54), (23857,242)]
def negPairData_041 : List (ℕ × ℕ) := [(23293,234), (23297,178), (23333,194), (23337,102), (23341,148), (23369,250), (23373,294), (23377,540), (23393,308), (23409,117), (23417,278), (23461,100), (23477,60), (23497,298), (23509,306), (23537,142), (23561,262), (23581,150), (23589,66), (23609,170), (23629,230), (23657,20), (23677,278), (23689,234), (23717,100), (23741,10), (23753,86), (23773,266), (23789,166), (23801,298), (23809,500), (23837,22), (23869,74), (23873,254)]
theorem posPairData_valid_041 :
  GPT6CoeffTable.positivePairsOf groupPairs_041 = posPairData_041 := by decide
theorem negPairData_valid_041 :
  GPT6CoeffTable.negativePairsOf groupPairs_041 = negPairData_041 := by decide
def allowedRange_041 : List ℕ :=
  ((List.range 600).map (fun n => n+23274)).filter
    (fun n => n%4=1 ∧ ¬5 ∣ n ∧ ¬521 ∣ n)
theorem allowedRange_exact_041 : groupIndices_041 = allowedRange_041 := by decide
#print axioms posPairData_valid_041
#print axioms negPairData_valid_041
#print axioms allowedRange_exact_041
end GPT6CoeffCertified25K
