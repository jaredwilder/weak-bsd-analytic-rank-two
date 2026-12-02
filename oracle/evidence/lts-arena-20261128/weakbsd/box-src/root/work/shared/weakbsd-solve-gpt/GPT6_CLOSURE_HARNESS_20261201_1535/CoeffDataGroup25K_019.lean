import CoeffGroup25K_019
import PairListSemantics
/-! Group 019 independent kernel-filtered data receipts, 120
actual coefficients. Pure integer arithmetic for both sign tables.
The coefficient reality match is imported from groupMatches. -/
namespace GPT6CoeffCertified25K
set_option maxHeartbeats 100000000
set_option maxRecDepth 20000
def posPairData_019 : List (ℕ × ℕ) := [(10053,126), (10061,70), (10081,92), (10093,186), (10193,194), (10217,20), (10229,196), (10237,340), (10253,166), (10309,230), (10333,54), (10337,158), (10357,78), (10361,132), (10453,14), (10469,190), (10513,146), (10529,46), (10573,108), (10597,158), (10613,206)]
def negPairData_019 : List (ℕ × ℕ) := [(10057,140), (10069,174), (10121,100), (10133,46), (10141,170), (10161,162), (10169,26), (10177,62), (10181,190), (10201,97), (10249,36), (10273,174), (10289,34), (10301,202), (10313,86), (10321,190), (10369,126), (10377,198), (10397,20), (10413,180), (10421,68), (10429,10), (10433,194), (10441,28), (10457,202), (10477,198), (10489,76), (10501,98), (10517,60), (10537,20), (10553,260), (10589,170), (10601,202), (10609,103), (10629,30)]
theorem posPairData_valid_019 :
  GPT6CoeffTable.positivePairsOf groupPairs_019 = posPairData_019 := by decide
theorem negPairData_valid_019 :
  GPT6CoeffTable.negativePairsOf groupPairs_019 = negPairData_019 := by decide
def allowedRange_019 : List ℕ :=
  ((List.range 600).map (fun n => n+10050)).filter
    (fun n => n%4=1 ∧ ¬5 ∣ n ∧ ¬521 ∣ n)
theorem allowedRange_exact_019 : groupIndices_019 = allowedRange_019 := by decide
#print axioms posPairData_valid_019
#print axioms negPairData_valid_019
#print axioms allowedRange_exact_019
end GPT6CoeffCertified25K
