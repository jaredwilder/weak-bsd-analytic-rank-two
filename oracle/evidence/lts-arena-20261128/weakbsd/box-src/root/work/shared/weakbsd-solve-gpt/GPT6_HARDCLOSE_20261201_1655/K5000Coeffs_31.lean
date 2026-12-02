import Coeff5000Shard_028
import Coeff5000Shard_029
import Coeff5000Shard_030
/-! K5000 kernel assembly group 31: exactly 25
previously kernel-verified actual CM coefficient theorems, not
untrusted data, no recomputation of integer sqrt lattice. -/
namespace GPT6HardClose
set_option maxHeartbeats 100000000
set_option maxRecDepth 100000

def k5GroupIndex_31 : List ℕ := [3881,3889,3893,3897,3901,3909,3913,3917,3921,3929,3933,3937,3941,3949,3953,3957,3961,3969,3973,3977,3981,3989,3993,3997,4001]
def k5GroupPairs_31 : List (ℕ × ℤ) := [(3881,-118),(3889,34),(3893,-60),(3897,102),(3901,0),(3909,0),(3913,0),(3917,-122),(3921,0),(3929,70),(3933,0),(3937,0),(3941,0),(3949,0),(3953,0),(3957,0),(3961,-52),(3969,-63),(3973,220),(3977,180),(3981,0),(3989,50),(3993,0),(3997,0),(4001,-98)]

theorem k5GroupActual_31 :
  k5GroupIndex_31.map (fun n:ℕ =>
    (n,GPT6FastE2605.fastE2605Coeff1D n)) =
      k5GroupPairs_31 := by
  simp only [k5GroupIndex_31, k5GroupPairs_31,
    List.map_cons, List.map_nil,
    GPT6Coeff5000.coeff_3881,
    GPT6Coeff5000.coeff_3889,
    GPT6Coeff5000.coeff_3893,
    GPT6Coeff5000.coeff_3897,
    GPT6Coeff5000.coeff_3901,
    GPT6Coeff5000.coeff_3909,
    GPT6Coeff5000.coeff_3913,
    GPT6Coeff5000.coeff_3917,
    GPT6Coeff5000.coeff_3921,
    GPT6Coeff5000.coeff_3929,
    GPT6Coeff5000.coeff_3933,
    GPT6Coeff5000.coeff_3937,
    GPT6Coeff5000.coeff_3941,
    GPT6Coeff5000.coeff_3949,
    GPT6Coeff5000.coeff_3953,
    GPT6Coeff5000.coeff_3957,
    GPT6Coeff5000.coeff_3961,
    GPT6Coeff5000.coeff_3969,
    GPT6Coeff5000.coeff_3973,
    GPT6Coeff5000.coeff_3977,
    GPT6Coeff5000.coeff_3981,
    GPT6Coeff5000.coeff_3989,
    GPT6Coeff5000.coeff_3993,
    GPT6Coeff5000.coeff_3997,
    GPT6Coeff5000.coeff_4001]

#print axioms k5GroupActual_31
end GPT6HardClose
