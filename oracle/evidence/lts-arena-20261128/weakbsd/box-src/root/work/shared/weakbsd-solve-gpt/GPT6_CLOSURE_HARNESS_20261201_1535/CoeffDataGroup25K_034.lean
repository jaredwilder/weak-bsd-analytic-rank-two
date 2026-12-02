import CoeffGroup25K_034
import PairListSemantics
/-! Group 034 independent kernel-filtered data receipts, 120
actual coefficients. Pure integer arithmetic for both sign tables.
The coefficient reality match is imported from groupMatches. -/
namespace GPT6CoeffCertified25K
set_option maxHeartbeats 100000000
set_option maxRecDepth 20000
def posPairData_034 : List (ℕ × ℕ) := [(19073,206), (19097,322), (19133,266), (19141,258), (19161,138), (19193,108), (19213,26), (19233,174), (19249,270), (19269,30), (19273,86), (19301,98), (19309,230), (19373,134), (19377,222), (19381,270), (19417,202), (19421,278), (19441,142), (19453,266), (19457,62), (19469,250), (19489,210), (19493,28), (19517,460), (19521,270), (19541,242), (19597,122), (19601,132), (19633,20), (19649,14), (19669,120)]
def negPairData_034 : List (ℕ × ℕ) := [(19069,10), (19081,150), (19093,260), (19109,36), (19121,50), (19157,178), (19169,500), (19181,70), (19237,158), (19253,420), (19289,266), (19321,139), (19333,34), (19337,220), (19357,396), (19409,84), (19429,190), (19433,166), (19449,90), (19477,78), (19501,102), (19549,364), (19553,274), (19557,420), (19573,46), (19577,278), (19609,6), (19637,156), (19661,262)]
theorem posPairData_valid_034 :
  GPT6CoeffTable.positivePairsOf groupPairs_034 = posPairData_034 := by decide
theorem negPairData_valid_034 :
  GPT6CoeffTable.negativePairsOf groupPairs_034 = negPairData_034 := by decide
def allowedRange_034 : List ℕ :=
  ((List.range 608).map (fun n => n+19062)).filter
    (fun n => n%4=1 ∧ ¬5 ∣ n ∧ ¬521 ∣ n)
theorem allowedRange_exact_034 : groupIndices_034 = allowedRange_034 := by decide
#print axioms posPairData_valid_034
#print axioms negPairData_valid_034
#print axioms allowedRange_exact_034
end GPT6CoeffCertified25K
