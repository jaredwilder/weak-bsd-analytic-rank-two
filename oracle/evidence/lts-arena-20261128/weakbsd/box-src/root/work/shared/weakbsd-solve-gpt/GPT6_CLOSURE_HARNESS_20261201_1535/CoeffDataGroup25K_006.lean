import CoeffGroup25K_006
import PairListSemantics
/-! Group 006 independent kernel-filtered data receipts, 100
actual coefficients. Pure integer arithmetic for both sign tables.
The coefficient reality match is imported from groupMatches. -/
namespace GPT6CoeffCertified25K
set_option maxHeartbeats 100000000
set_option maxRecDepth 20000
def posPairData_006 : List (ℕ × ℕ) := [(2729,10), (2741,50), (2749,86), (2753,14), (2777,58), (2789,34), (2797,102), (2801,98), (2809,143), (2813,180), (2817,78), (2833,46), (2837,82), (2853,66), (2861,38), (2873,46), (2909,106), (2929,20), (2953,106), (2957,58), (2977,180), (2993,60), (2997,18), (3029,156), (3037,22), (3041,110), (3061,110), (3077,36), (3161,60), (3169,110), (3177,102)]
def negPairData_006 : List (ℕ × ℕ) := [(2701,12), (2713,6), (2857,102), (2897,62), (2917,2), (2941,52), (2969,74), (2989,70), (3001,102), (3033,54), (3049,90), (3089,110), (3109,94), (3121,78), (3133,180), (3137,2), (3141,30), (3181,90)]
theorem posPairData_valid_006 :
  GPT6CoeffTable.positivePairsOf groupPairs_006 = posPairData_006 := by decide
theorem negPairData_valid_006 :
  GPT6CoeffTable.negativePairsOf groupPairs_006 = negPairData_006 := by decide
def allowedRange_006 : List ℕ :=
  ((List.range 500).map (fun n => n+2698)).filter
    (fun n => n%4=1 ∧ ¬5 ∣ n ∧ ¬521 ∣ n)
theorem allowedRange_exact_006 : groupIndices_006 = allowedRange_006 := by decide
#print axioms posPairData_valid_006
#print axioms negPairData_valid_006
#print axioms allowedRange_exact_006
end GPT6CoeffCertified25K
