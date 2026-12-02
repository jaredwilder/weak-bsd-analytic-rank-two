import Coeff5000Shard_015
import Coeff5000Shard_016
/-! K5000 kernel assembly group 20: exactly 25
previously kernel-verified actual CM coefficient theorems, not
untrusted data, no recomputation of integer sqrt lattice. -/
namespace GPT6HardClose
set_option maxHeartbeats 100000000
set_option maxRecDepth 100000

def k5GroupIndex_20 : List ℕ := [2509,2513,2517,2521,2529,2533,2537,2541,2549,2553,2557,2561,2569,2573,2577,2581,2589,2593,2597,2601,2609,2613,2617,2621,2629]
def k5GroupPairs_20 : List (ℕ × ℤ) := [(2509,84),(2513,0),(2517,0),(2521,-70),(2529,30),(2533,-28),(2537,0),(2541,0),(2549,-14),(2553,0),(2557,-42),(2561,-12),(2569,0),(2573,0),(2577,0),(2581,100),(2589,0),(2593,34),(2597,98),(2601,39),(2609,-94),(2613,0),(2617,-102),(2621,22),(2629,0)]

theorem k5GroupActual_20 :
  k5GroupIndex_20.map (fun n:ℕ =>
    (n,GPT6FastE2605.fastE2605Coeff1D n)) =
      k5GroupPairs_20 := by
  simp only [k5GroupIndex_20, k5GroupPairs_20,
    List.map_cons, List.map_nil,
    GPT6Coeff5000.coeff_2509,
    GPT6Coeff5000.coeff_2513,
    GPT6Coeff5000.coeff_2517,
    GPT6Coeff5000.coeff_2521,
    GPT6Coeff5000.coeff_2529,
    GPT6Coeff5000.coeff_2533,
    GPT6Coeff5000.coeff_2537,
    GPT6Coeff5000.coeff_2541,
    GPT6Coeff5000.coeff_2549,
    GPT6Coeff5000.coeff_2553,
    GPT6Coeff5000.coeff_2557,
    GPT6Coeff5000.coeff_2561,
    GPT6Coeff5000.coeff_2569,
    GPT6Coeff5000.coeff_2573,
    GPT6Coeff5000.coeff_2577,
    GPT6Coeff5000.coeff_2581,
    GPT6Coeff5000.coeff_2589,
    GPT6Coeff5000.coeff_2593,
    GPT6Coeff5000.coeff_2597,
    GPT6Coeff5000.coeff_2601,
    GPT6Coeff5000.coeff_2609,
    GPT6Coeff5000.coeff_2613,
    GPT6Coeff5000.coeff_2617,
    GPT6Coeff5000.coeff_2621,
    GPT6Coeff5000.coeff_2629]

#print axioms k5GroupActual_20
end GPT6HardClose
