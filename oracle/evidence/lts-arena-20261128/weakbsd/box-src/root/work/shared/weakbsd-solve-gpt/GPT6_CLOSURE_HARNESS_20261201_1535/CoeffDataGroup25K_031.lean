import CoeffGroup25K_031
import PairListSemantics
/-! Group 031 independent kernel-filtered data receipts, 120
actual coefficients. Pure integer arithmetic for both sign tables.
The coefficient reality match is imported from groupMatches. -/
namespace GPT6CoeffCertified25K
set_option maxHeartbeats 100000000
set_option maxRecDepth 20000
def posPairData_031 : List (ℕ × ℕ) := [(17297,238), (17317,258), (17333,206), (17357,44), (17377,162), (17401,90), (17449,10), (17473,52), (17509,194), (17541,258), (17561,12), (17573,254), (17581,230), (17597,202), (17649,84), (17689,133), (17693,372), (17729,254), (17741,308), (17749,210), (17753,340), (17777,340), (17789,266), (17797,198), (17849,444)]
def negPairData_031 : List (ℕ × ℕ) := [(17289,84), (17293,166), (17321,230), (17341,42), (17389,250), (17393,226), (17397,78), (17417,262), (17429,100), (17433,252), (17477,158), (17489,190), (17497,182), (17533,20), (17557,324), (17569,174), (17593,180), (17609,70), (17629,130), (17657,218), (17669,226), (17681,130), (17713,34), (17737,262), (17757,138), (17761,238), (17833,20), (17837,262), (17861,252)]
theorem posPairData_valid_031 :
  GPT6CoeffTable.positivePairsOf groupPairs_031 = posPairData_031 := by decide
theorem negPairData_valid_031 :
  GPT6CoeffTable.negativePairsOf groupPairs_031 = negPairData_031 := by decide
def allowedRange_031 : List ℕ :=
  ((List.range 600).map (fun n => n+17262)).filter
    (fun n => n%4=1 ∧ ¬5 ∣ n ∧ ¬521 ∣ n)
theorem allowedRange_exact_031 : groupIndices_031 = allowedRange_031 := by decide
#print axioms posPairData_valid_031
#print axioms negPairData_valid_031
#print axioms allowedRange_exact_031
end GPT6CoeffCertified25K
