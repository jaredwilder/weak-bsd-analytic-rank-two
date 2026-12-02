import CoeffGroup25K_035
import PairListSemantics
/-! Group 035 independent kernel-filtered data receipts, 120
actual coefficients. Pure integer arithmetic for both sign tables.
The coefficient reality match is imported from groupMatches. -/
namespace GPT6CoeffCertified25K
set_option maxHeartbeats 100000000
set_option maxRecDepth 20000
def posPairData_035 : List (ℕ × ℕ) := [(19681,18), (19697,158), (19709,106), (19721,120), (19753,246), (19769,196), (19773,180), (19801,198), (19841,190), (19853,154), (19861,210), (19881,141), (19917,282), (19949,230), (19961,38), (19973,254), (19993,266), (20021,178), (20029,246), (20077,20), (20101,130), (20117,242), (20129,46), (20137,420), (20149,114), (20161,270), (20173,6), (20201,202), (20213,200), (20221,108), (20233,106), (20261,190), (20269,70)]
def negPairData_035 : List (ℕ × ℕ) := [(19717,222), (19729,108), (19777,258), (19793,274), (19813,194), (19889,34), (19897,4), (19913,214), (19937,238), (19981,840), (19989,270), (19997,278), (20017,84), (20041,42), (20089,234), (20113,174), (20133,66), (20177,82), (20189,276), (20241,468), (20249,250)]
theorem posPairData_valid_035 :
  GPT6CoeffTable.positivePairsOf groupPairs_035 = posPairData_035 := by decide
theorem negPairData_valid_035 :
  GPT6CoeffTable.negativePairsOf groupPairs_035 = negPairData_035 := by decide
def allowedRange_035 : List ℕ :=
  ((List.range 600).map (fun n => n+19670)).filter
    (fun n => n%4=1 ∧ ¬5 ∣ n ∧ ¬521 ∣ n)
theorem allowedRange_exact_035 : groupIndices_035 = allowedRange_035 := by decide
#print axioms posPairData_valid_035
#print axioms negPairData_valid_035
#print axioms allowedRange_exact_035
end GPT6CoeffCertified25K
