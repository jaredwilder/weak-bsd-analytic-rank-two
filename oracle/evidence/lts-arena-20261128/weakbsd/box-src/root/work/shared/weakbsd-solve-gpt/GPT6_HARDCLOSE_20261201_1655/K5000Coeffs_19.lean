import Coeff5000Shard_013
import Coeff5000Shard_014
import Coeff5000Shard_015
/-! K5000 kernel assembly group 19: exactly 25
previously kernel-verified actual CM coefficient theorems, not
untrusted data, no recomputation of integer sqrt lattice. -/
namespace GPT6HardClose
set_option maxHeartbeats 100000000
set_option maxRecDepth 100000

def k5GroupIndex_19 : List ℕ := [2381,2389,2393,2397,2401,2409,2413,2417,2421,2429,2433,2437,2441,2449,2453,2457,2461,2469,2473,2477,2481,2489,2493,2497,2501]
def k5GroupPairs_19 : List (ℕ × ℤ) := [(2381,-70),(2389,50),(2393,-74),(2397,0),(2401,49),(2409,0),(2413,0),(2417,-98),(2421,-78),(2429,0),(2433,0),(2437,98),(2441,-58),(2449,0),(2453,0),(2457,0),(2461,0),(2469,0),(2473,26),(2477,-38),(2481,0),(2489,0),(2493,54),(2497,0),(2501,-100)]

theorem k5GroupActual_19 :
  k5GroupIndex_19.map (fun n:ℕ =>
    (n,GPT6FastE2605.fastE2605Coeff1D n)) =
      k5GroupPairs_19 := by
  simp only [k5GroupIndex_19, k5GroupPairs_19,
    List.map_cons, List.map_nil,
    GPT6Coeff5000.coeff_2381,
    GPT6Coeff5000.coeff_2389,
    GPT6Coeff5000.coeff_2393,
    GPT6Coeff5000.coeff_2397,
    GPT6Coeff5000.coeff_2401,
    GPT6Coeff5000.coeff_2409,
    GPT6Coeff5000.coeff_2413,
    GPT6Coeff5000.coeff_2417,
    GPT6Coeff5000.coeff_2421,
    GPT6Coeff5000.coeff_2429,
    GPT6Coeff5000.coeff_2433,
    GPT6Coeff5000.coeff_2437,
    GPT6Coeff5000.coeff_2441,
    GPT6Coeff5000.coeff_2449,
    GPT6Coeff5000.coeff_2453,
    GPT6Coeff5000.coeff_2457,
    GPT6Coeff5000.coeff_2461,
    GPT6Coeff5000.coeff_2469,
    GPT6Coeff5000.coeff_2473,
    GPT6Coeff5000.coeff_2477,
    GPT6Coeff5000.coeff_2481,
    GPT6Coeff5000.coeff_2489,
    GPT6Coeff5000.coeff_2493,
    GPT6Coeff5000.coeff_2497,
    GPT6Coeff5000.coeff_2501]

#print axioms k5GroupActual_19
end GPT6HardClose
