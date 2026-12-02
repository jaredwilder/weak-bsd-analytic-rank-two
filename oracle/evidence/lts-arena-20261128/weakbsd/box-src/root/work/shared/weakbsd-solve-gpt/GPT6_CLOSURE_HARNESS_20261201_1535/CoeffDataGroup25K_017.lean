import CoeffGroup25K_017
import PairListSemantics
/-! Group 017 independent kernel-filtered data receipts, 120
actual coefficients. Pure integer arithmetic for both sign tables.
The coefficient reality match is imported from groupMatches. -/
namespace GPT6CoeffCertified25K
set_option maxHeartbeats 100000000
set_option maxRecDepth 20000
def posPairData_017 : List (ℕ × ℕ) := [(8849,130), (8893,106), (8917,60), (8929,146), (8933,94), (8969,70), (8973,186), (8989,20), (9013,174), (9041,190), (9061,120), (9077,260), (9113,60), (9117,138), (9133,186), (9153,126), (9157,158), (9169,364), (9181,182), (9193,220), (9209,106), (9257,118), (9277,42), (9349,190), (9377,158), (9389,300), (9397,142), (9409,227), (9421,90), (9441,30)]
def negPairData_017 : List (ℕ × ℕ) := [(8861,10), (8869,126), (8941,58), (8957,322), (8993,46), (9001,102), (9029,190), (9049,186), (9081,90), (9089,140), (9109,110), (9137,142), (9161,170), (9173,146), (9189,66), (9197,84), (9217,180), (9221,190), (9241,10), (9281,190), (9293,154), (9297,18), (9333,60), (9337,22), (9341,170), (9413,194), (9433,186), (9437,182)]
theorem posPairData_valid_017 :
  GPT6CoeffTable.positivePairsOf groupPairs_017 = posPairData_017 := by decide
theorem negPairData_valid_017 :
  GPT6CoeffTable.negativePairsOf groupPairs_017 = negPairData_017 := by decide
def allowedRange_017 : List ℕ :=
  ((List.range 608).map (fun n => n+8842)).filter
    (fun n => n%4=1 ∧ ¬5 ∣ n ∧ ¬521 ∣ n)
theorem allowedRange_exact_017 : groupIndices_017 = allowedRange_017 := by decide
#print axioms posPairData_valid_017
#print axioms negPairData_valid_017
#print axioms allowedRange_exact_017
end GPT6CoeffCertified25K
