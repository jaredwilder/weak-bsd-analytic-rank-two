import Coeff5000Shard_017
import Coeff5000Shard_018
/-! K5000 kernel assembly group 22: exactly 25
previously kernel-verified actual CM coefficient theorems, not
untrusted data, no recomputation of integer sqrt lattice. -/
namespace GPT6HardClose
set_option maxHeartbeats 100000000
set_option maxRecDepth 100000

def k5GroupIndex_22 : List ℕ := [2757,2761,2769,2773,2777,2781,2789,2793,2797,2801,2809,2813,2817,2821,2829,2833,2837,2841,2849,2853,2857,2861,2869,2873,2877]
def k5GroupPairs_22 : List (ℕ × ℤ) := [(2757,0),(2761,0),(2769,0),(2773,0),(2777,58),(2781,0),(2789,34),(2793,0),(2797,102),(2801,98),(2809,143),(2813,180),(2817,78),(2821,0),(2829,0),(2833,46),(2837,82),(2841,0),(2849,0),(2853,66),(2857,-102),(2861,38),(2869,0),(2873,46),(2877,0)]

theorem k5GroupActual_22 :
  k5GroupIndex_22.map (fun n:ℕ =>
    (n,GPT6FastE2605.fastE2605Coeff1D n)) =
      k5GroupPairs_22 := by
  simp only [k5GroupIndex_22, k5GroupPairs_22,
    List.map_cons, List.map_nil,
    GPT6Coeff5000.coeff_2757,
    GPT6Coeff5000.coeff_2761,
    GPT6Coeff5000.coeff_2769,
    GPT6Coeff5000.coeff_2773,
    GPT6Coeff5000.coeff_2777,
    GPT6Coeff5000.coeff_2781,
    GPT6Coeff5000.coeff_2789,
    GPT6Coeff5000.coeff_2793,
    GPT6Coeff5000.coeff_2797,
    GPT6Coeff5000.coeff_2801,
    GPT6Coeff5000.coeff_2809,
    GPT6Coeff5000.coeff_2813,
    GPT6Coeff5000.coeff_2817,
    GPT6Coeff5000.coeff_2821,
    GPT6Coeff5000.coeff_2829,
    GPT6Coeff5000.coeff_2833,
    GPT6Coeff5000.coeff_2837,
    GPT6Coeff5000.coeff_2841,
    GPT6Coeff5000.coeff_2849,
    GPT6Coeff5000.coeff_2853,
    GPT6Coeff5000.coeff_2857,
    GPT6Coeff5000.coeff_2861,
    GPT6Coeff5000.coeff_2869,
    GPT6Coeff5000.coeff_2873,
    GPT6Coeff5000.coeff_2877]

#print axioms k5GroupActual_22
end GPT6HardClose
