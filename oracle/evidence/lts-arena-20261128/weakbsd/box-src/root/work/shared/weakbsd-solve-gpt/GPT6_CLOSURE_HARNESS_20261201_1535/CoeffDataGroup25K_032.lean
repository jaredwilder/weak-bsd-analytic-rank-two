import CoeffGroup25K_032
import PairListSemantics
/-! Group 032 independent kernel-filtered data receipts, 120
actual coefficients. Pure integer arithmetic for both sign tables.
The coefficient reality match is imported from groupMatches. -/
namespace GPT6CoeffCertified25K
set_option maxHeartbeats 100000000
set_option maxRecDepth 20000
def posPairData_032 : List (ℕ × ℕ) := [(17873,340), (17881,118), (17893,380), (17937,258), (17953,180), (17973,174), (17977,102), (18029,154), (18041,170), (18077,22), (18097,222), (18121,122), (18133,114), (18149,130), (18169,150), (18173,52), (18233,86), (18253,186), (18257,238), (18261,270), (18269,74), (18277,98), (18289,270), (18301,202), (18313,234), (18317,300), (18329,250), (18341,158), (18353,206), (18369,396), (18397,42), (18409,140), (18413,134), (18433,254)]
def negPairData_032 : List (ℕ × ℕ) := [(17901,108), (17909,110), (17921,178), (17929,250), (17957,2), (17981,10), (17989,66), (18013,266), (18037,124), (18049,50), (18061,262), (18081,210), (18089,266), (18153,54), (18181,30), (18217,138), (18229,270), (18241,40), (18281,36), (18401,110), (18421,138), (18457,262), (18461,170)]
theorem posPairData_valid_032 :
  GPT6CoeffTable.positivePairsOf groupPairs_032 = posPairData_032 := by decide
theorem negPairData_valid_032 :
  GPT6CoeffTable.negativePairsOf groupPairs_032 = negPairData_032 := by decide
def allowedRange_032 : List ℕ :=
  ((List.range 600).map (fun n => n+17862)).filter
    (fun n => n%4=1 ∧ ¬5 ∣ n ∧ ¬521 ∣ n)
theorem allowedRange_exact_032 : groupIndices_032 = allowedRange_032 := by decide
#print axioms posPairData_valid_032
#print axioms negPairData_valid_032
#print axioms allowedRange_exact_032
end GPT6CoeffCertified25K
