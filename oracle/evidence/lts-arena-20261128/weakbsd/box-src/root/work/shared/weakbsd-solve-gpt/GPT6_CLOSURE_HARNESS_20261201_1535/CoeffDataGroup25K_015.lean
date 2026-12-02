import CoeffGroup25K_015
import PairListSemantics
/-! Group 015 independent kernel-filtered data receipts, 120
actual coefficients. Pure integer arithmetic for both sign tables.
The coefficient reality match is imported from groupMatches. -/
namespace GPT6CoeffCertified25K
set_option maxHeartbeats 100000000
set_option maxRecDepth 20000
def posPairData_015 : List (ℕ × ℕ) := [(7673,166), (7677,138), (7713,174), (7717,162), (7741,150), (7753,6), (7789,166), (7793,14), (7829,146), (7853,134), (7877,98), (7893,174), (7897,196), (7901,170), (7913,140), (7921,11), (7937,178), (7957,36), (7969,204), (7993,106), (8009,170), (8017,62), (8021,228), (8033,180), (8081,82), (8089,134), (8109,84), (8117,178), (8149,100), (8233,154), (8237,58)]
def negPairData_015 : List (ℕ × ℕ) := [(7649,110), (7669,174), (7681,50), (7693,154), (7709,276), (7757,38), (7769,84), (7801,260), (7813,60), (7817,122), (7837,76), (7841,158), (7857,162), (7873,114), (7929,150), (7933,86), (7949,70), (8053,174), (8069,130), (8077,20), (8093,74), (8101,2), (8161,162), (8177,24), (8181,18), (8209,110), (8221,22)]
theorem posPairData_valid_015 :
  GPT6CoeffTable.positivePairsOf groupPairs_015 = posPairData_015 := by decide
theorem negPairData_valid_015 :
  GPT6CoeffTable.negativePairsOf groupPairs_015 = negPairData_015 := by decide
def allowedRange_015 : List ℕ :=
  ((List.range 600).map (fun n => n+7642)).filter
    (fun n => n%4=1 ∧ ¬5 ∣ n ∧ ¬521 ∣ n)
theorem allowedRange_exact_015 : groupIndices_015 = allowedRange_015 := by decide
#print axioms posPairData_valid_015
#print axioms negPairData_valid_015
#print axioms allowedRange_exact_015
end GPT6CoeffCertified25K
