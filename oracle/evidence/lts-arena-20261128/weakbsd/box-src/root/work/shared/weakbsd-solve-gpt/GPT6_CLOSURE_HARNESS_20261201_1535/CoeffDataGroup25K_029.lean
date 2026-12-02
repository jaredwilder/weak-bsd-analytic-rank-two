import CoeffGroup25K_029
import PairListSemantics
/-! Group 029 independent kernel-filtered data receipts, 120
actual coefficients. Pure integer arithmetic for both sign tables.
The coefficient reality match is imported from groupMatches. -/
namespace GPT6CoeffCertified25K
set_option maxHeartbeats 100000000
set_option maxRecDepth 20000
def posPairData_029 : List (ℕ × ℕ) := [(16081,108), (16101,30), (16133,72), (16141,230), (16153,380), (16189,234), (16193,254), (16201,52), (16209,210), (16217,58), (16241,84), (16253,74), (16277,380), (16301,250), (16317,42), (16349,214), (16409,260), (16417,222), (16441,20), (16477,118), (16481,110), (16493,166), (16501,260), (16577,242), (16589,364), (16601,132), (16609,124), (16641,129), (16657,258)]
def negPairData_029 : List (ℕ × ℕ) := [(16061,170), (16069,126), (16073,214), (16097,238), (16109,180), (16129,127), (16229,254), (16237,180), (16249,86), (16273,254), (16333,154), (16337,62), (16361,230), (16369,226), (16381,182), (16393,414), (16421,190), (16433,14), (16453,254), (16513,126), (16529,254), (16553,26), (16561,162), (16573,246), (16613,28), (16633,214), (16649,250)]
theorem posPairData_valid_029 :
  GPT6CoeffTable.positivePairsOf groupPairs_029 = posPairData_029 := by decide
theorem negPairData_valid_029 :
  GPT6CoeffTable.negativePairsOf groupPairs_029 = negPairData_029 := by decide
def allowedRange_029 : List ℕ :=
  ((List.range 600).map (fun n => n+16058)).filter
    (fun n => n%4=1 ∧ ¬5 ∣ n ∧ ¬521 ∣ n)
theorem allowedRange_exact_029 : groupIndices_029 = allowedRange_029 := by decide
#print axioms posPairData_valid_029
#print axioms negPairData_valid_029
#print axioms allowedRange_exact_029
end GPT6CoeffCertified25K
