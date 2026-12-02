import CoeffGroup25K_023
import PairListSemantics
/-! Group 023 independent kernel-filtered data receipts, 120
actual coefficients. Pure integer arithmetic for both sign tables.
The coefficient reality match is imported from groupMatches. -/
namespace GPT6CoeffCertified25K
set_option maxHeartbeats 100000000
set_option maxRecDepth 20000
def posPairData_023 : List (ℕ × ℕ) := [(12469,36), (12473,214), (12493,186), (12497,82), (12553,6), (12557,340), (12569,10), (12613,94), (12629,156), (12641,158), (12681,150), (12689,130), (12713,26), (12717,198), (12721,222), (12757,78), (12769,83), (12781,218), (12829,54), (12833,260), (12861,138), (12869,36), (12889,70), (12893,214), (12897,222), (12913,20), (12937,76), (12953,134), (12961,372), (12997,220), (13009,194), (13021,140), (13049,214)]
def negPairData_023 : List (ℕ × ℕ) := [(12457,218), (12461,108), (12517,222), (12541,42), (12577,222), (12589,134), (12593,14), (12601,102), (12637,182), (12653,154), (12697,118), (12701,372), (12753,108), (12773,420), (12789,210), (12809,106), (12821,178), (12841,90), (12853,114), (12917,82), (12941,58), (12973,166), (13001,170), (13033,74), (13037,218)]
theorem posPairData_valid_023 :
  GPT6CoeffTable.positivePairsOf groupPairs_023 = posPairData_023 := by decide
theorem negPairData_valid_023 :
  GPT6CoeffTable.negativePairsOf groupPairs_023 = negPairData_023 := by decide
def allowedRange_023 : List ℕ :=
  ((List.range 600).map (fun n => n+12454)).filter
    (fun n => n%4=1 ∧ ¬5 ∣ n ∧ ¬521 ∣ n)
theorem allowedRange_exact_023 : groupIndices_023 = allowedRange_023 := by decide
#print axioms posPairData_valid_023
#print axioms negPairData_valid_023
#print axioms allowedRange_exact_023
end GPT6CoeffCertified25K
