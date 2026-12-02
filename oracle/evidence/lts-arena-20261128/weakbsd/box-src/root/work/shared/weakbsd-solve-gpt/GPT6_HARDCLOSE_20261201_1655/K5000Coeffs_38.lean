import Coeff5000Shard_037
import Coeff5000Shard_038
/-! K5000 kernel assembly group 38: exactly 25
previously kernel-verified actual CM coefficient theorems, not
untrusted data, no recomputation of integer sqrt lattice. -/
namespace GPT6HardClose
set_option maxHeartbeats 100000000
set_option maxRecDepth 100000

def k5GroupIndex_38 : List ℕ := [4761,4769,4773,4777,4781,4789,4793,4797,4801,4809,4813,4817,4821,4829,4833,4837,4841,4849,4853,4857,4861,4869,4873,4877,4881]
def k5GroupPairs_38 : List (ℕ × ℤ) := [(4761,69),(4769,0),(4773,0),(4777,-20),(4781,0),(4789,110),(4793,-26),(4797,-180),(4801,-130),(4809,0),(4813,-134),(4817,-82),(4821,0),(4829,0),(4833,0),(4837,0),(4841,0),(4849,84),(4853,0),(4857,0),(4861,138),(4869,126),(4873,0),(4877,122),(4881,0)]

theorem k5GroupActual_38 :
  k5GroupIndex_38.map (fun n:ℕ =>
    (n,GPT6FastE2605.fastE2605Coeff1D n)) =
      k5GroupPairs_38 := by
  simp only [k5GroupIndex_38, k5GroupPairs_38,
    List.map_cons, List.map_nil,
    GPT6Coeff5000.coeff_4761,
    GPT6Coeff5000.coeff_4769,
    GPT6Coeff5000.coeff_4773,
    GPT6Coeff5000.coeff_4777,
    GPT6Coeff5000.coeff_4781,
    GPT6Coeff5000.coeff_4789,
    GPT6Coeff5000.coeff_4793,
    GPT6Coeff5000.coeff_4797,
    GPT6Coeff5000.coeff_4801,
    GPT6Coeff5000.coeff_4809,
    GPT6Coeff5000.coeff_4813,
    GPT6Coeff5000.coeff_4817,
    GPT6Coeff5000.coeff_4821,
    GPT6Coeff5000.coeff_4829,
    GPT6Coeff5000.coeff_4833,
    GPT6Coeff5000.coeff_4837,
    GPT6Coeff5000.coeff_4841,
    GPT6Coeff5000.coeff_4849,
    GPT6Coeff5000.coeff_4853,
    GPT6Coeff5000.coeff_4857,
    GPT6Coeff5000.coeff_4861,
    GPT6Coeff5000.coeff_4869,
    GPT6Coeff5000.coeff_4873,
    GPT6Coeff5000.coeff_4877,
    GPT6Coeff5000.coeff_4881]

#print axioms k5GroupActual_38
end GPT6HardClose
