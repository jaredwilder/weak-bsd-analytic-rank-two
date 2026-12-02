import CoeffGroup25K_005
import PairListSemantics
/-! Group 005 independent kernel-filtered data receipts, 100
actual coefficients. Pure integer arithmetic for both sign tables.
The coefficient reality match is imported from groupMatches. -/
namespace GPT6CoeffCertified25K
set_option maxHeartbeats 100000000
set_option maxRecDepth 20000
def posPairData_005 : List (ℕ × ℕ) := [(2221,90), (2237,22), (2249,156), (2257,20), (2273,94), (2281,90), (2293,46), (2309,94), (2333,86), (2357,82), (2389,50), (2401,49), (2437,98), (2473,26), (2493,54), (2509,84), (2529,30), (2581,100), (2593,34), (2597,98), (2601,39), (2621,22), (2669,44), (2689,66)]
def negPairData_005 : List (ℕ × ℕ) := [(2209,47), (2213,94), (2269,74), (2297,38), (2313,6), (2329,44), (2341,30), (2349,90), (2353,108), (2377,42), (2381,70), (2393,74), (2417,98), (2421,78), (2441,58), (2477,38), (2501,100), (2521,70), (2533,28), (2549,14), (2557,42), (2561,12), (2609,94), (2617,102), (2633,86), (2637,102), (2657,98), (2677,78), (2693,94)]
theorem posPairData_valid_005 :
  GPT6CoeffTable.positivePairsOf groupPairs_005 = posPairData_005 := by decide
theorem negPairData_valid_005 :
  GPT6CoeffTable.negativePairsOf groupPairs_005 = negPairData_005 := by decide
def allowedRange_005 : List ℕ :=
  ((List.range 500).map (fun n => n+2198)).filter
    (fun n => n%4=1 ∧ ¬5 ∣ n ∧ ¬521 ∣ n)
theorem allowedRange_exact_005 : groupIndices_005 = allowedRange_005 := by decide
#print axioms posPairData_valid_005
#print axioms negPairData_valid_005
#print axioms allowedRange_exact_005
end GPT6CoeffCertified25K
