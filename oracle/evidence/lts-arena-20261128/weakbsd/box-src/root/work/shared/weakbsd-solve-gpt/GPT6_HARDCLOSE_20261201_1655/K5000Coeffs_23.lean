import Coeff5000Shard_018
import Coeff5000Shard_019
import Coeff5000Shard_020
/-! K5000 kernel assembly group 23: exactly 25
previously kernel-verified actual CM coefficient theorems, not
untrusted data, no recomputation of integer sqrt lattice. -/
namespace GPT6HardClose
set_option maxHeartbeats 100000000
set_option maxRecDepth 100000

def k5GroupIndex_23 : List ℕ := [2881,2889,2893,2897,2901,2909,2913,2917,2921,2929,2933,2937,2941,2949,2953,2957,2961,2969,2973,2977,2981,2989,2993,2997,3001]
def k5GroupPairs_23 : List (ℕ × ℤ) := [(2881,0),(2889,0),(2893,0),(2897,-62),(2901,0),(2909,106),(2913,0),(2917,-2),(2921,0),(2929,20),(2933,0),(2937,0),(2941,-52),(2949,0),(2953,106),(2957,58),(2961,0),(2969,-74),(2973,0),(2977,180),(2981,0),(2989,-70),(2993,60),(2997,18),(3001,-102)]

theorem k5GroupActual_23 :
  k5GroupIndex_23.map (fun n:ℕ =>
    (n,GPT6FastE2605.fastE2605Coeff1D n)) =
      k5GroupPairs_23 := by
  simp only [k5GroupIndex_23, k5GroupPairs_23,
    List.map_cons, List.map_nil,
    GPT6Coeff5000.coeff_2881,
    GPT6Coeff5000.coeff_2889,
    GPT6Coeff5000.coeff_2893,
    GPT6Coeff5000.coeff_2897,
    GPT6Coeff5000.coeff_2901,
    GPT6Coeff5000.coeff_2909,
    GPT6Coeff5000.coeff_2913,
    GPT6Coeff5000.coeff_2917,
    GPT6Coeff5000.coeff_2921,
    GPT6Coeff5000.coeff_2929,
    GPT6Coeff5000.coeff_2933,
    GPT6Coeff5000.coeff_2937,
    GPT6Coeff5000.coeff_2941,
    GPT6Coeff5000.coeff_2949,
    GPT6Coeff5000.coeff_2953,
    GPT6Coeff5000.coeff_2957,
    GPT6Coeff5000.coeff_2961,
    GPT6Coeff5000.coeff_2969,
    GPT6Coeff5000.coeff_2973,
    GPT6Coeff5000.coeff_2977,
    GPT6Coeff5000.coeff_2981,
    GPT6Coeff5000.coeff_2989,
    GPT6Coeff5000.coeff_2993,
    GPT6Coeff5000.coeff_2997,
    GPT6Coeff5000.coeff_3001]

#print axioms k5GroupActual_23
end GPT6HardClose
