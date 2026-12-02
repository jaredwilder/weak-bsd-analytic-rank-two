import Coeff5000Shard_016
import Coeff5000Shard_017
/-! K5000 kernel assembly group 21: exactly 25
previously kernel-verified actual CM coefficient theorems, not
untrusted data, no recomputation of integer sqrt lattice. -/
namespace GPT6HardClose
set_option maxHeartbeats 100000000
set_option maxRecDepth 100000

def k5GroupIndex_21 : List ℕ := [2633,2637,2641,2649,2653,2657,2661,2669,2673,2677,2681,2689,2693,2697,2701,2709,2713,2717,2721,2729,2733,2737,2741,2749,2753]
def k5GroupPairs_21 : List (ℕ × ℤ) := [(2633,-86),(2637,-102),(2641,0),(2649,0),(2653,0),(2657,-98),(2661,0),(2669,44),(2673,0),(2677,-78),(2681,0),(2689,66),(2693,-94),(2697,0),(2701,-12),(2709,0),(2713,-6),(2717,0),(2721,0),(2729,10),(2733,0),(2737,0),(2741,50),(2749,86),(2753,14)]

theorem k5GroupActual_21 :
  k5GroupIndex_21.map (fun n:ℕ =>
    (n,GPT6FastE2605.fastE2605Coeff1D n)) =
      k5GroupPairs_21 := by
  simp only [k5GroupIndex_21, k5GroupPairs_21,
    List.map_cons, List.map_nil,
    GPT6Coeff5000.coeff_2633,
    GPT6Coeff5000.coeff_2637,
    GPT6Coeff5000.coeff_2641,
    GPT6Coeff5000.coeff_2649,
    GPT6Coeff5000.coeff_2653,
    GPT6Coeff5000.coeff_2657,
    GPT6Coeff5000.coeff_2661,
    GPT6Coeff5000.coeff_2669,
    GPT6Coeff5000.coeff_2673,
    GPT6Coeff5000.coeff_2677,
    GPT6Coeff5000.coeff_2681,
    GPT6Coeff5000.coeff_2689,
    GPT6Coeff5000.coeff_2693,
    GPT6Coeff5000.coeff_2697,
    GPT6Coeff5000.coeff_2701,
    GPT6Coeff5000.coeff_2709,
    GPT6Coeff5000.coeff_2713,
    GPT6Coeff5000.coeff_2717,
    GPT6Coeff5000.coeff_2721,
    GPT6Coeff5000.coeff_2729,
    GPT6Coeff5000.coeff_2733,
    GPT6Coeff5000.coeff_2737,
    GPT6Coeff5000.coeff_2741,
    GPT6Coeff5000.coeff_2749,
    GPT6Coeff5000.coeff_2753]

#print axioms k5GroupActual_21
end GPT6HardClose
