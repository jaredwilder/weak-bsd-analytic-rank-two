import K5000Coeffs_20
import K5000Coeffs_21
import K5000Coeffs_22
import K5000Coeffs_23
import K5000Coeffs_24
import K5000Coeffs_25
import K5000Coeffs_26
import K5000Coeffs_27
import K5000Coeffs_28
import K5000Coeffs_29
import PairListSemantics
/-! Genuine gaussian CM exact 250-value list aggregation using only
ten separately compiled kernel-shard theorems; no numeric oracle. -/
namespace GPT6HardClose
open GPT6CoeffTable
set_option maxHeartbeats 1000000000
set_option maxRecDepth 100000
def k5AggIndex_02 : List ℕ := k5GroupIndex_20 ++
  k5GroupIndex_21 ++
  k5GroupIndex_22 ++
  k5GroupIndex_23 ++
  k5GroupIndex_24 ++
  k5GroupIndex_25 ++
  k5GroupIndex_26 ++
  k5GroupIndex_27 ++
  k5GroupIndex_28 ++
  k5GroupIndex_29
def k5AggPairs_02 : List (ℕ × ℤ) := k5GroupPairs_20 ++
  k5GroupPairs_21 ++
  k5GroupPairs_22 ++
  k5GroupPairs_23 ++
  k5GroupPairs_24 ++
  k5GroupPairs_25 ++
  k5GroupPairs_26 ++
  k5GroupPairs_27 ++
  k5GroupPairs_28 ++
  k5GroupPairs_29
def k5AggPos_02 : List (ℕ × ℕ) := [(2509,84),(2529,30),(2581,100),(2593,34),(2597,98),(2601,39),(2621,22),(2669,44),(2689,66),(2729,10),(2741,50),(2749,86),(2753,14),(2777,58),(2789,34),(2797,102),(2801,98),(2809,143),(2813,180),(2817,78),(2833,46),(2837,82),(2853,66),(2861,38),(2873,46),(2909,106),(2929,20),(2953,106),(2957,58),(2977,180),(2993,60),(2997,18),(3029,156),(3037,22),(3041,110),(3061,110),(3077,36),(3161,60),(3169,110),(3177,102),(3209,106),(3217,18),(3249,57),(3253,114),(3301,98),(3313,114),(3349,4),(3357,42),(3373,6),(3469,90),(3509,110),(3533,26),(3557,98),(3573,114),(3577,42),(3593,106),(3601,108),(3609,6),(3613,86),(3617,82),(3649,100),(3653,60),(3677,118),(3721,39)]
def k5AggNeg_02 : List (ℕ × ℕ) := [(2521,70),(2533,28),(2549,14),(2557,42),(2561,12),(2609,94),(2617,102),(2633,86),(2637,102),(2657,98),(2677,78),(2693,94),(2701,12),(2713,6),(2857,102),(2897,62),(2917,2),(2941,52),(2969,74),(2989,70),(3001,102),(3033,54),(3049,90),(3089,110),(3109,94),(3121,78),(3133,180),(3137,2),(3141,30),(3181,90),(3221,110),(3229,54),(3233,140),(3257,22),(3277,140),(3281,28),(3293,20),(3321,90),(3329,50),(3341,12),(3361,30),(3389,10),(3393,180),(3413,14),(3433,54),(3449,86),(3457,78),(3461,62),(3481,59),(3497,156),(3501,102),(3517,118),(3529,70),(3541,50),(3581,118),(3589,36),(3637,78),(3673,74),(3681,18),(3697,98),(3701,110),(3709,106),(3733,114),(3737,4)]

theorem k5AggActual_02 :
    k5AggIndex_02.map (fun n:ℕ =>
      (n,GPT6FastE2605.fastE2605Coeff1D n)) = k5AggPairs_02 := by
  simp only [k5AggIndex_02,k5AggPairs_02,List.map_append,
    k5GroupActual_20,
    k5GroupActual_21,
    k5GroupActual_22,
    k5GroupActual_23,
    k5GroupActual_24,
    k5GroupActual_25,
    k5GroupActual_26,
    k5GroupActual_27,
    k5GroupActual_28,
    k5GroupActual_29]

theorem k5AggPosExact_02 :
    positivePairsOf k5AggPairs_02 = k5AggPos_02 := by decide
theorem k5AggNegExact_02 :
    negativePairsOf k5AggPairs_02 = k5AggNeg_02 := by decide
#print axioms k5AggActual_02
#print axioms k5AggPosExact_02
#print axioms k5AggNegExact_02
end GPT6HardClose
