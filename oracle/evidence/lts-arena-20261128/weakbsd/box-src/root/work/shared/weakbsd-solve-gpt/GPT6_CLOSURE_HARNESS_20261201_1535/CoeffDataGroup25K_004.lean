import CoeffGroup25K_004
import PairListSemantics
/-! Group 004 independent kernel-filtered data receipts, 100
actual coefficients. Pure integer arithmetic for both sign tables.
The coefficient reality match is imported from groupMatches. -/
namespace GPT6CoeffCertified25K
set_option maxHeartbeats 100000000
set_option maxRecDepth 20000
def posPairData_004 : List (ℕ × ℕ) := [(1721,22), (1737,42), (1741,58), (1781,132), (1901,70), (1921,28), (1933,26), (1937,84), (1973,46), (1989,36), (2009,70), (2017,18), (2053,34), (2061,90), (2069,50), (2089,90), (2097,78), (2117,60), (2161,30), (2173,140)]
def negPairData_004 : List (ℕ × ℕ) := [(1709,70), (1717,4), (1733,34), (1753,54), (1769,100), (1773,6), (1777,78), (1789,10), (1801,70), (1813,14), (1849,43), (1853,12), (1861,62), (1873,66), (1877,82), (1889,34), (1913,86), (1949,86), (1961,28), (1993,86), (1997,58), (2029,90), (2041,132), (2057,22), (2081,82), (2113,66), (2129,46), (2137,58), (2141,10), (2153,74), (2169,90), (2197,60)]
theorem posPairData_valid_004 :
  GPT6CoeffTable.positivePairsOf groupPairs_004 = posPairData_004 := by decide
theorem negPairData_valid_004 :
  GPT6CoeffTable.negativePairsOf groupPairs_004 = negPairData_004 := by decide
def allowedRange_004 : List ℕ :=
  ((List.range 500).map (fun n => n+1698)).filter
    (fun n => n%4=1 ∧ ¬5 ∣ n ∧ ¬521 ∣ n)
theorem allowedRange_exact_004 : groupIndices_004 = allowedRange_004 := by decide
#print axioms posPairData_valid_004
#print axioms negPairData_valid_004
#print axioms allowedRange_exact_004
end GPT6CoeffCertified25K
