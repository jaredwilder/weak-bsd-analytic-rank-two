import CoeffGroup25K_030
import PairListSemantics
/-! Group 030 independent kernel-filtered data receipts, 120
actual coefficients. Pure integer arithmetic for both sign tables.
The coefficient reality match is imported from groupMatches. -/
namespace GPT6CoeffCertified25K
set_option maxHeartbeats 100000000
set_option maxRecDepth 20000
def posPairData_030 : List (ℕ × ℕ) := [(16661,238), (16677,36), (16717,180), (16749,186), (16781,468), (16801,308), (16829,170), (16857,198), (16861,12), (16889,166), (16893,246), (16901,2), (16937,118), (17001,102), (17009,156), (17033,134), (17117,182), (17137,178), (17153,60), (17177,140), (17209,106), (17217,258)]
def negPairData_030 : List (ℕ × ℕ) := [(16673,34), (16693,206), (16729,246), (16733,20), (16741,258), (16757,420), (16769,60), (16837,196), (16897,180), (16909,84), (16913,300), (16921,250), (16949,124), (16981,18), (16993,146), (17021,22), (17029,254), (17041,258), (17053,234), (17057,76), (17069,46), (17077,238), (17093,94), (17101,70), (17109,210), (17113,132), (17141,100), (17161,131), (17173,60), (17189,34), (17197,460), (17221,92), (17257,202), (17261,300)]
theorem posPairData_valid_030 :
  GPT6CoeffTable.positivePairsOf groupPairs_030 = posPairData_030 := by decide
theorem negPairData_valid_030 :
  GPT6CoeffTable.negativePairsOf groupPairs_030 = negPairData_030 := by decide
def allowedRange_030 : List ℕ :=
  ((List.range 604).map (fun n => n+16658)).filter
    (fun n => n%4=1 ∧ ¬5 ∣ n ∧ ¬521 ∣ n)
theorem allowedRange_exact_030 : groupIndices_030 = allowedRange_030 := by decide
#print axioms posPairData_valid_030
#print axioms negPairData_valid_030
#print axioms allowedRange_exact_030
end GPT6CoeffCertified25K
