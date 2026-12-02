import CoeffGroup25K_028
import PairListSemantics
/-! Group 028 independent kernel-filtered data receipts, 120
actual coefficients. Pure integer arithmetic for both sign tables.
The coefficient reality match is imported from groupMatches. -/
namespace GPT6CoeffCertified25K
set_option maxHeartbeats 100000000
set_option maxRecDepth 20000
def posPairData_028 : List (ℕ × ℕ) := [(15473,226), (15497,22), (15509,156), (15533,154), (15541,242), (15569,110), (15577,60), (15581,118), (15597,102), (15613,300), (15641,250), (15677,20), (15689,420), (15749,190), (15761,238), (15777,162), (15817,42), (15821,372), (15913,246), (15921,300), (15929,76), (15937,242), (15957,18), (15977,420), (15993,234), (16033,174), (16057,102)]
def negPairData_028 : List (ℕ × ℕ) := [(15461,130), (15481,308), (15489,66), (15493,194), (15529,476), (15601,30), (15629,250), (15633,126), (15649,210), (15661,250), (15669,174), (15733,146), (15737,38), (15769,324), (15773,86), (15793,92), (15797,242), (15809,194), (15857,44), (15877,2), (15881,250), (15889,130), (15901,10), (15949,340), (15973,66), (15997,116), (16001,50), (16021,68), (16029,396)]
theorem posPairData_valid_028 :
  GPT6CoeffTable.positivePairsOf groupPairs_028 = posPairData_028 := by decide
theorem negPairData_valid_028 :
  GPT6CoeffTable.negativePairsOf groupPairs_028 = negPairData_028 := by decide
def allowedRange_028 : List ℕ :=
  ((List.range 600).map (fun n => n+15458)).filter
    (fun n => n%4=1 ∧ ¬5 ∣ n ∧ ¬521 ∣ n)
theorem allowedRange_exact_028 : groupIndices_028 = allowedRange_028 := by decide
#print axioms posPairData_valid_028
#print axioms negPairData_valid_028
#print axioms allowedRange_exact_028
end GPT6CoeffCertified25K
