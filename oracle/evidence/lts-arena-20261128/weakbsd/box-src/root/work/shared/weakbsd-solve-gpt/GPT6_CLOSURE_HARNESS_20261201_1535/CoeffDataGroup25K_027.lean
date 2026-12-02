import CoeffGroup25K_027
import PairListSemantics
/-! Group 027 independent kernel-filtered data receipts, 120
actual coefficients. Pure integer arithmetic for both sign tables.
The coefficient reality match is imported from groupMatches. -/
namespace GPT6CoeffCertified25K
set_option maxHeartbeats 100000000
set_option maxRecDepth 20000
def posPairData_027 : List (ℕ × ℕ) := [(14869,210), (14893,140), (14933,132), (14977,100), (15017,218), (15049,28), (15133,12), (15137,82), (15149,70), (15173,34), (15193,246), (15217,242), (15233,206), (15289,234), (15293,140), (15313,174), (15317,182), (15329,146), (15337,182), (15341,230), (15349,114), (15361,62), (15377,2), (15381,210), (15397,260), (15413,46), (15453,12)]
def negPairData_027 : List (ℕ × ℕ) := [(14897,242), (14909,116), (14913,114), (14929,46), (14957,122), (14969,170), (14989,396), (15013,66), (15021,90), (15041,230), (15053,26), (15061,238), (15073,226), (15077,158), (15101,202), (15121,210), (15129,177), (15161,230), (15229,396), (15237,222), (15241,58), (15269,226), (15273,246), (15277,198), (15353,60), (15373,186), (15401,10), (15457,600)]
theorem posPairData_valid_027 :
  GPT6CoeffTable.positivePairsOf groupPairs_027 = posPairData_027 := by decide
theorem negPairData_valid_027 :
  GPT6CoeffTable.negativePairsOf groupPairs_027 = negPairData_027 := by decide
def allowedRange_027 : List ℕ :=
  ((List.range 604).map (fun n => n+14854)).filter
    (fun n => n%4=1 ∧ ¬5 ∣ n ∧ ¬521 ∣ n)
theorem allowedRange_exact_027 : groupIndices_027 = allowedRange_027 := by decide
#print axioms posPairData_valid_027
#print axioms negPairData_valid_027
#print axioms allowedRange_exact_027
end GPT6CoeffCertified25K
