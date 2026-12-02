import CoeffGroup25K_036
import PairListSemantics
/-! Group 036 independent kernel-filtered data receipts, 120
actual coefficients. Pure integer arithmetic for both sign tables.
The coefficient reality match is imported from groupMatches. -/
namespace GPT6CoeffCertified25K
set_option maxHeartbeats 100000000
set_option maxRecDepth 20000
def posPairData_036 : List (ℕ × ℕ) := [(20297,262), (20329,100), (20341,270), (20369,274), (20381,300), (20413,308), (20421,222), (20453,252), (20477,278), (20513,60), (20521,90), (20557,180), (20621,108), (20673,114), (20693,46), (20717,218), (20737,260), (20749,186), (20761,252), (20773,286), (20809,250), (20813,12), (20817,18)]
def negPairData_036 : List (ℕ × ℕ) := [(20281,52), (20313,60), (20333,26), (20353,126), (20357,98), (20389,30), (20393,266), (20417,100), (20441,58), (20449,253), (20457,282), (20509,150), (20529,270), (20533,274), (20549,286), (20561,300), (20593,286), (20609,76), (20617,476), (20629,210), (20637,138), (20641,158), (20681,170), (20689,124), (20753,254), (20781,282), (20789,50), (20849,286), (20857,22), (20869,100)]
theorem posPairData_valid_036 :
  GPT6CoeffTable.positivePairsOf groupPairs_036 = posPairData_036 := by decide
theorem negPairData_valid_036 :
  GPT6CoeffTable.negativePairsOf groupPairs_036 = negPairData_036 := by decide
def allowedRange_036 : List ℕ :=
  ((List.range 600).map (fun n => n+20270)).filter
    (fun n => n%4=1 ∧ ¬5 ∣ n ∧ ¬521 ∣ n)
theorem allowedRange_exact_036 : groupIndices_036 = allowedRange_036 := by decide
#print axioms posPairData_valid_036
#print axioms negPairData_valid_036
#print axioms allowedRange_exact_036
end GPT6CoeffCertified25K
