import CoeffGroup25K_042
import PairListSemantics
/-! Group 042 independent kernel-filtered data receipts, 120
actual coefficients. Pure integer arithmetic for both sign tables.
The coefficient reality match is imported from groupMatches. -/
namespace GPT6CoeffCertified25K
set_option maxHeartbeats 100000000
set_option maxRecDepth 20000
def posPairData_042 : List (ℕ × ℕ) := [(23909,190), (23913,294), (23929,90), (23981,218), (24001,270), (24037,258), (24041,540), (24077,38), (24089,72), (24093,234), (24109,294), (24133,126), (24137,298), (24157,140), (24169,310), (24181,82), (24193,372), (24221,588), (24229,254), (24237,282), (24281,310), (24309,36), (24329,70), (24337,2), (24349,396), (24373,146), (24401,492), (24413,266), (24417,18), (24433,532), (24457,100), (24469,174), (24473,74)]
def negPairData_042 : List (ℕ × ℕ) := [(23893,306), (23917,102), (23941,260), (23953,100), (23957,302), (23977,282), (23993,214), (24021,132), (24029,310), (24049,286), (24061,310), (24097,302), (24113,94), (24121,150), (24161,52), (24197,158), (24201,198), (24217,380), (24293,92), (24313,460), (24317,298), (24341,60), (24361,148), (24389,420), (24421,222), (24461,20)]
theorem posPairData_valid_042 :
  GPT6CoeffTable.positivePairsOf groupPairs_042 = posPairData_042 := by decide
theorem negPairData_valid_042 :
  GPT6CoeffTable.negativePairsOf groupPairs_042 = negPairData_042 := by decide
def allowedRange_042 : List ℕ :=
  ((List.range 600).map (fun n => n+23874)).filter
    (fun n => n%4=1 ∧ ¬5 ∣ n ∧ ¬521 ∣ n)
theorem allowedRange_exact_042 : groupIndices_042 = allowedRange_042 := by decide
#print axioms posPairData_valid_042
#print axioms negPairData_valid_042
#print axioms allowedRange_exact_042
end GPT6CoeffCertified25K
