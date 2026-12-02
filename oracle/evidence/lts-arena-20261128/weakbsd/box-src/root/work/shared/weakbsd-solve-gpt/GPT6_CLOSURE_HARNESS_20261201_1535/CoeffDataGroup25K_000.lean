import CoeffGroup25K_000
import PairListSemantics
/-! Group 000 independent kernel-filtered data receipts, 80
actual coefficients. Pure integer arithmetic for both sign tables.
The coefficient reality match is imported from groupMatches. -/
namespace GPT6CoeffCertified25K
set_option maxHeartbeats 100000000
set_option maxRecDepth 20000
def posPairData_000 : List (ℕ × ℕ) := [(1,1), (17,2), (37,2), (61,10), (81,9), (113,14), (117,18), (157,22), (169,23), (181,18), (197,2), (241,30), (257,2), (261,30), (269,26), (293,34), (337,18), (349,10), (369,30), (377,60), (389,34)]
def negPairData_000 : List (ℕ × ℕ) := [(9,3), (13,6), (29,10), (41,10), (49,7), (53,14), (73,6), (89,10), (97,18), (101,2), (109,6), (121,11), (137,22), (149,14), (153,6), (173,26), (193,14), (221,12), (229,30), (233,26), (277,18), (281,10), (289,13), (313,26), (317,22), (333,6), (353,34), (361,19), (373,14), (397,38)]
theorem posPairData_valid_000 :
  GPT6CoeffTable.positivePairsOf groupPairs_000 = posPairData_000 := by decide
theorem negPairData_valid_000 :
  GPT6CoeffTable.negativePairsOf groupPairs_000 = negPairData_000 := by decide
def allowedRange_000 : List ℕ :=
  ((List.range 397).map (fun n => n+1)).filter
    (fun n => n%4=1 ∧ ¬5 ∣ n ∧ ¬521 ∣ n)
theorem allowedRange_exact_000 : groupIndices_000 = allowedRange_000 := by decide
#print axioms posPairData_valid_000
#print axioms negPairData_valid_000
#print axioms allowedRange_exact_000
end GPT6CoeffCertified25K
