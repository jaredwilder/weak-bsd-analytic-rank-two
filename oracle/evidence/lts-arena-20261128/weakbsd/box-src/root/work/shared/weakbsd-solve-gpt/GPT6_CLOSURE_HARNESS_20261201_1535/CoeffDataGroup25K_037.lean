import CoeffGroup25K_037
import PairListSemantics
/-! Group 037 independent kernel-filtered data receipts, 120
actual coefficients. Pure integer arithmetic for both sign tables.
The coefficient reality match is imported from groupMatches. -/
namespace GPT6CoeffCertified25K
set_option maxHeartbeats 100000000
set_option maxRecDepth 20000
def posPairData_037 : List (ℕ × ℕ) := [(20929,270), (20933,286), (20961,132), (21013,206), (21017,202), (21037,84), (21041,532), (21061,290), (21069,90), (21097,78), (21121,78), (21141,270), (21177,324), (21217,238), (21221,290), (21233,60), (21253,28), (21257,540), (21269,274), (21281,372), (21289,100), (21317,2), (21349,4), (21393,126), (21397,18), (21401,250), (21429,210), (21437,216)]
def negPairData_037 : List (ℕ × ℕ) := [(20873,134), (20893,140), (20897,98), (20917,36), (20921,278), (20969,156), (20981,110), (20997,258), (21001,150), (21029,36), (21053,52), (21073,468), (21089,290), (21101,250), (21149,170), (21157,222), (21169,290), (21193,186), (21213,246), (21277,182), (21313,254), (21341,10), (21377,178), (21389,204), (21433,234), (21449,300), (21473,12)]
theorem posPairData_valid_037 :
  GPT6CoeffTable.positivePairsOf groupPairs_037 = posPairData_037 := by decide
theorem negPairData_valid_037 :
  GPT6CoeffTable.negativePairsOf groupPairs_037 = negPairData_037 := by decide
def allowedRange_037 : List ℕ :=
  ((List.range 604).map (fun n => n+20870)).filter
    (fun n => n%4=1 ∧ ¬5 ∣ n ∧ ¬521 ∣ n)
theorem allowedRange_exact_037 : groupIndices_037 = allowedRange_037 := by decide
#print axioms posPairData_valid_037
#print axioms negPairData_valid_037
#print axioms allowedRange_exact_037
end GPT6CoeffCertified25K
