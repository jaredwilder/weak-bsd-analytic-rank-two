import CoeffGroup25K_021
import PairListSemantics
/-! Group 021 independent kernel-filtered data receipts, 120
actual coefficients. Pure integer arithmetic for both sign tables.
The coefficient reality match is imported from groupMatches. -/
namespace GPT6CoeffCertified25K
set_option maxHeartbeats 100000000
set_option maxRecDepth 20000
def posPairData_021 : List (ℕ × ℕ) := [(11257,42), (11317,18), (11353,186), (11357,180), (11393,206), (11401,348), (11417,182), (11489,110), (11493,66), (11497,202), (11513,380), (11521,100), (11597,38), (11621,130), (11629,20), (11657,58), (11673,6), (11681,82), (11701,210), (11713,168), (11737,198), (11789,166), (11813,94), (11833,26), (11849,130)]
def negPairData_021 : List (ℕ × ℕ) := [(11261,10), (11273,106), (11281,340), (11321,170), (11329,190), (11349,324), (11369,74), (11413,28), (11437,102), (11441,92), (11449,107), (11453,300), (11461,132), (11509,4), (11549,214), (11581,52), (11593,214), (11601,210), (11617,98), (11633,206), (11677,42), (11689,10), (11709,150), (11717,158), (11729,44), (11773,140), (11777,62), (11801,202), (11809,210), (11817,36), (11821,122)]
theorem posPairData_valid_021 :
  GPT6CoeffTable.positivePairsOf groupPairs_021 = posPairData_021 := by decide
theorem negPairData_valid_021 :
  GPT6CoeffTable.negativePairsOf groupPairs_021 = negPairData_021 := by decide
def allowedRange_021 : List ℕ :=
  ((List.range 600).map (fun n => n+11254)).filter
    (fun n => n%4=1 ∧ ¬5 ∣ n ∧ ¬521 ∣ n)
theorem allowedRange_exact_021 : groupIndices_021 = allowedRange_021 := by decide
#print axioms posPairData_valid_021
#print axioms negPairData_valid_021
#print axioms allowedRange_exact_021
end GPT6CoeffCertified25K
