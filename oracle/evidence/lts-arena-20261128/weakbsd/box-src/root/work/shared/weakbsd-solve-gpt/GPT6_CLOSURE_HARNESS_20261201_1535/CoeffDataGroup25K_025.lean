import CoeffGroup25K_025
import PairListSemantics
/-! Group 025 independent kernel-filtered data receipts, 120
actual coefficients. Pure integer arithmetic for both sign tables.
The coefficient reality match is imported from groupMatches. -/
namespace GPT6CoeffCertified25K
set_option maxHeartbeats 100000000
set_option maxRecDepth 20000
def posPairData_025 : List (ℕ × ℕ) := [(13681,30), (13689,207), (13729,210), (13753,20), (13769,70), (13789,234), (13793,372), (13837,44), (13873,94), (13877,142), (13901,230), (13913,74), (13921,222), (13933,6), (13941,210), (13949,120), (13957,100), (14029,154), (14033,194), (14057,182), (14089,84), (14161,91), (14173,234), (14177,238), (14249,230)]
def negPairData_025 : List (ℕ × ℕ) := [(13669,226), (13673,154), (13693,234), (13697,178), (13709,230), (13721,122), (13757,182), (13781,82), (13801,28), (13817,180), (13829,130), (13833,420), (13841,110), (13897,156), (13969,300), (13973,220), (13977,138), (13997,218), (14009,230), (14013,234), (14081,50), (14093,108), (14149,30), (14153,214), (14157,198), (14197,238), (14209,396), (14213,260), (14221,70)]
theorem posPairData_valid_025 :
  GPT6CoeffTable.positivePairsOf groupPairs_025 = posPairData_025 := by decide
theorem negPairData_valid_025 :
  GPT6CoeffTable.negativePairsOf groupPairs_025 = negPairData_025 := by decide
def allowedRange_025 : List ℕ :=
  ((List.range 600).map (fun n => n+13654)).filter
    (fun n => n%4=1 ∧ ¬5 ∣ n ∧ ¬521 ∣ n)
theorem allowedRange_exact_025 : groupIndices_025 = allowedRange_025 := by decide
#print axioms posPairData_valid_025
#print axioms negPairData_valid_025
#print axioms allowedRange_exact_025
end GPT6CoeffCertified25K
