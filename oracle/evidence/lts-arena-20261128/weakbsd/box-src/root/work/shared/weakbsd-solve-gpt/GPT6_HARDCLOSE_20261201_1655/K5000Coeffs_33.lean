import Coeff5000Shard_031
import Coeff5000Shard_032
/-! K5000 kernel assembly group 33: exactly 25
previously kernel-verified actual CM coefficient theorems, not
untrusted data, no recomputation of integer sqrt lattice. -/
namespace GPT6HardClose
set_option maxHeartbeats 100000000
set_option maxRecDepth 100000

def k5GroupIndex_33 : List ℕ := [4133,4137,4141,4149,4153,4157,4161,4169,4173,4177,4181,4189,4193,4197,4201,4209,4213,4217,4221,4229,4233,4237,4241,4249,4253]
def k5GroupPairs_33 : List (ℕ × ℤ) := [(4133,-34),(4137,0),(4141,20),(4149,114),(4153,-86),(4157,-118),(4161,0),(4169,0),(4173,0),(4177,-18),(4181,28),(4189,0),(4193,0),(4197,0),(4201,102),(4209,0),(4213,0),(4217,22),(4221,0),(4229,130),(4233,0),(4237,0),(4241,-130),(4249,0),(4253,-106)]

theorem k5GroupActual_33 :
  k5GroupIndex_33.map (fun n:ℕ =>
    (n,GPT6FastE2605.fastE2605Coeff1D n)) =
      k5GroupPairs_33 := by
  simp only [k5GroupIndex_33, k5GroupPairs_33,
    List.map_cons, List.map_nil,
    GPT6Coeff5000.coeff_4133,
    GPT6Coeff5000.coeff_4137,
    GPT6Coeff5000.coeff_4141,
    GPT6Coeff5000.coeff_4149,
    GPT6Coeff5000.coeff_4153,
    GPT6Coeff5000.coeff_4157,
    GPT6Coeff5000.coeff_4161,
    GPT6Coeff5000.coeff_4169,
    GPT6Coeff5000.coeff_4173,
    GPT6Coeff5000.coeff_4177,
    GPT6Coeff5000.coeff_4181,
    GPT6Coeff5000.coeff_4189,
    GPT6Coeff5000.coeff_4193,
    GPT6Coeff5000.coeff_4197,
    GPT6Coeff5000.coeff_4201,
    GPT6Coeff5000.coeff_4209,
    GPT6Coeff5000.coeff_4213,
    GPT6Coeff5000.coeff_4217,
    GPT6Coeff5000.coeff_4221,
    GPT6Coeff5000.coeff_4229,
    GPT6Coeff5000.coeff_4233,
    GPT6Coeff5000.coeff_4237,
    GPT6Coeff5000.coeff_4241,
    GPT6Coeff5000.coeff_4249,
    GPT6Coeff5000.coeff_4253]

#print axioms k5GroupActual_33
end GPT6HardClose
