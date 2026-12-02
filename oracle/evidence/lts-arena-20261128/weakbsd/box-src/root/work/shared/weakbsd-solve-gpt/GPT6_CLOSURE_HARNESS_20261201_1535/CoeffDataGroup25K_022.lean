import CoeffGroup25K_022
import PairListSemantics
/-! Group 022 independent kernel-filtered data receipts, 120
actual coefficients. Pure integer arithmetic for both sign tables.
The coefficient reality match is imported from groupMatches. -/
namespace GPT6CoeffCertified25K
set_option maxHeartbeats 100000000
set_option maxRecDepth 20000
def posPairData_022 : List (ℕ × ℕ) := [(11897,218), (11941,190), (11953,34), (12017,20), (12053,60), (12073,166), (12077,276), (12097,142), (12137,420), (12149,14), (12161,190), (12193,220), (12197,62), (12221,22), (12233,348), (12249,186), (12253,86), (12321,99), (12349,364), (12357,222), (12373,206), (12377,182), (12421,222), (12429,90), (12433,126), (12437,142)]
def negPairData_022 : List (ℕ × ℕ) := [(11861,60), (11881,73), (11889,30), (11909,194), (11917,20), (11933,214), (11969,130), (11981,218), (12013,340), (12037,162), (12041,70), (12049,210), (12069,126), (12101,2), (12109,6), (12113,194), (12157,138), (12181,228), (12209,300), (12241,110), (12269,26), (12277,178), (12281,218), (12289,50), (12301,198), (12317,84), (12329,154), (12337,138), (12389,156), (12393,54), (12401,98), (12409,170), (12413,106)]
theorem posPairData_valid_022 :
  GPT6CoeffTable.positivePairsOf groupPairs_022 = posPairData_022 := by decide
theorem negPairData_valid_022 :
  GPT6CoeffTable.negativePairsOf groupPairs_022 = negPairData_022 := by decide
def allowedRange_022 : List ℕ :=
  ((List.range 600).map (fun n => n+11854)).filter
    (fun n => n%4=1 ∧ ¬5 ∣ n ∧ ¬521 ∣ n)
theorem allowedRange_exact_022 : groupIndices_022 = allowedRange_022 := by decide
#print axioms posPairData_valid_022
#print axioms negPairData_valid_022
#print axioms allowedRange_exact_022
end GPT6CoeffCertified25K
