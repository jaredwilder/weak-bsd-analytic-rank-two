import CoeffGroup25K_033
import PairListSemantics
/-! Group 033 independent kernel-filtered data receipts, 120
actual coefficients. Pure integer arithmetic for both sign tables.
The coefficient reality match is imported from groupMatches. -/
namespace GPT6CoeffCertified25K
set_option maxHeartbeats 100000000
set_option maxRecDepth 20000
def posPairData_033 : List (ℕ × ℕ) := [(18513,66), (18517,238), (18521,10), (18541,250), (18577,276), (18581,132), (18589,500), (18629,444), (18661,162), (18701,230), (18709,476), (18713,266), (18721,252), (18729,246), (18737,420), (18757,258), (18769,347), (18833,20), (18853,100), (18857,156), (18889,36), (18901,380), (18913,274), (18937,260), (18973,246), (19009,270), (19017,198)]
def negPairData_033 : List (ℕ × ℕ) := [(18473,420), (18477,102), (18481,270), (18493,246), (18497,140), (18549,270), (18553,166), (18593,94), (18617,22), (18621,150), (18637,198), (18649,116), (18749,86), (18761,12), (18773,274), (18793,74), (18797,58), (18801,270), (18869,274), (18873,234), (18917,62), (18989,84), (18997,242), (19001,230), (19013,194), (19037,202), (19053,180), (19061,238)]
theorem posPairData_valid_033 :
  GPT6CoeffTable.positivePairsOf groupPairs_033 = posPairData_033 := by decide
theorem negPairData_valid_033 :
  GPT6CoeffTable.negativePairsOf groupPairs_033 = negPairData_033 := by decide
def allowedRange_033 : List ℕ :=
  ((List.range 600).map (fun n => n+18462)).filter
    (fun n => n%4=1 ∧ ¬5 ∣ n ∧ ¬521 ∣ n)
theorem allowedRange_exact_033 : groupIndices_033 = allowedRange_033 := by decide
#print axioms posPairData_valid_033
#print axioms negPairData_valid_033
#print axioms allowedRange_exact_033
end GPT6CoeffCertified25K
