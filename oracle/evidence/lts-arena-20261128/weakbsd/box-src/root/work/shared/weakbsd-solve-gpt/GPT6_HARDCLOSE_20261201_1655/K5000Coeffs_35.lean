import Coeff5000Shard_033
import Coeff5000Shard_034
import Coeff5000Shard_035
/-! K5000 kernel assembly group 35: exactly 25
previously kernel-verified actual CM coefficient theorems, not
untrusted data, no recomputation of integer sqrt lattice. -/
namespace GPT6HardClose
set_option maxHeartbeats 100000000
set_option maxRecDepth 100000

def k5GroupIndex_35 : List ℕ := [4381,4389,4393,4397,4401,4409,4413,4417,4421,4429,4433,4437,4441,4449,4453,4457,4461,4469,4473,4477,4481,4489,4493,4497,4501]
def k5GroupPairs_35 : List (ℕ × ℤ) := [(4381,-108),(4389,0),(4393,0),(4397,-122),(4401,0),(4409,-106),(4413,0),(4417,0),(4421,130),(4429,0),(4433,0),(4437,60),(4441,58),(4449,0),(4453,-60),(4457,38),(4461,0),(4469,60),(4473,0),(4477,-22),(4481,130),(4489,-67),(4493,-134),(4497,0),(4501,0)]

theorem k5GroupActual_35 :
  k5GroupIndex_35.map (fun n:ℕ =>
    (n,GPT6FastE2605.fastE2605Coeff1D n)) =
      k5GroupPairs_35 := by
  simp only [k5GroupIndex_35, k5GroupPairs_35,
    List.map_cons, List.map_nil,
    GPT6Coeff5000.coeff_4381,
    GPT6Coeff5000.coeff_4389,
    GPT6Coeff5000.coeff_4393,
    GPT6Coeff5000.coeff_4397,
    GPT6Coeff5000.coeff_4401,
    GPT6Coeff5000.coeff_4409,
    GPT6Coeff5000.coeff_4413,
    GPT6Coeff5000.coeff_4417,
    GPT6Coeff5000.coeff_4421,
    GPT6Coeff5000.coeff_4429,
    GPT6Coeff5000.coeff_4433,
    GPT6Coeff5000.coeff_4437,
    GPT6Coeff5000.coeff_4441,
    GPT6Coeff5000.coeff_4449,
    GPT6Coeff5000.coeff_4453,
    GPT6Coeff5000.coeff_4457,
    GPT6Coeff5000.coeff_4461,
    GPT6Coeff5000.coeff_4469,
    GPT6Coeff5000.coeff_4473,
    GPT6Coeff5000.coeff_4477,
    GPT6Coeff5000.coeff_4481,
    GPT6Coeff5000.coeff_4489,
    GPT6Coeff5000.coeff_4493,
    GPT6Coeff5000.coeff_4497,
    GPT6Coeff5000.coeff_4501]

#print axioms k5GroupActual_35
end GPT6HardClose
