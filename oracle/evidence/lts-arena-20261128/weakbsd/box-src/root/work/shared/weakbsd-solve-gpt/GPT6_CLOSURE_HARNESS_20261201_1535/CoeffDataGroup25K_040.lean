import CoeffGroup25K_040
import PairListSemantics
/-! Group 040 independent kernel-filtered data receipts, 120
actual coefficients. Pure integer arithmetic for both sign tables.
The coefficient reality match is imported from groupMatches. -/
namespace GPT6CoeffCertified25K
set_option maxHeartbeats 100000000
set_option maxRecDepth 20000
def posPairData_040 : List (ℕ × ℕ) := [(22689,210), (22697,218), (22769,226), (22777,298), (22789,324), (22797,84), (22837,380), (22849,156), (22877,298), (22921,278), (22937,262), (22941,42), (22949,476), (22961,290), (22973,106), (22997,600), (23013,126), (23017,282), (23029,46), (23041,258), (23049,36), (23057,302), (23081,118), (23101,468), (23113,220), (23129,60), (23141,132), (23189,110), (23197,202), (23201,302), (23257,60)]
def negPairData_040 : List (ℕ × ℕ) := [(22681,68), (22709,206), (22717,138), (22721,130), (22741,242), (22753,140), (22761,90), (22801,151), (22817,302), (22829,76), (22853,254), (22861,38), (22873,20), (22901,302), (22993,66), (23021,250), (23053,294), (23117,218), (23137,124), (23153,506), (23173,226), (23209,294), (23229,300), (23269,130), (23273,66)]
theorem posPairData_valid_040 :
  GPT6CoeffTable.positivePairsOf groupPairs_040 = posPairData_040 := by decide
theorem negPairData_valid_040 :
  GPT6CoeffTable.negativePairsOf groupPairs_040 = negPairData_040 := by decide
def allowedRange_040 : List ℕ :=
  ((List.range 600).map (fun n => n+22674)).filter
    (fun n => n%4=1 ∧ ¬5 ∣ n ∧ ¬521 ∣ n)
theorem allowedRange_exact_040 : groupIndices_040 = allowedRange_040 := by decide
#print axioms posPairData_valid_040
#print axioms negPairData_valid_040
#print axioms allowedRange_exact_040
end GPT6CoeffCertified25K
