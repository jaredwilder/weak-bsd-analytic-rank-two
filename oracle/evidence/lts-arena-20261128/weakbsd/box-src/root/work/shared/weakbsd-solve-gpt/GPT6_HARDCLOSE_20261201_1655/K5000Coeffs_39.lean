import Coeff5000Shard_038
import Coeff5000Shard_039
/-! K5000 kernel assembly group 39: exactly 23
previously kernel-verified actual CM coefficient theorems, not
untrusted data, no recomputation of integer sqrt lattice. -/
namespace GPT6HardClose
set_option maxHeartbeats 100000000
set_option maxRecDepth 100000

def k5GroupIndex_39 : List ℕ := [4889,4893,4897,4901,4909,4913,4917,4921,4929,4933,4937,4941,4949,4953,4957,4961,4969,4973,4977,4981,4989,4993,4997]
def k5GroupPairs_39 : List (ℕ × ℤ) := [(4889,-134),(4893,0),(4897,0),(4901,-230),(4909,6),(4913,-60),(4917,0),(4921,0),(4929,0),(4933,-66),(4937,-58),(4941,90),(4949,14),(4953,0),(4957,-138),(4961,110),(4969,-74),(4973,-134),(4977,0),(4981,68),(4989,0),(4993,-126),(4997,0)]

theorem k5GroupActual_39 :
  k5GroupIndex_39.map (fun n:ℕ =>
    (n,GPT6FastE2605.fastE2605Coeff1D n)) =
      k5GroupPairs_39 := by
  simp only [k5GroupIndex_39, k5GroupPairs_39,
    List.map_cons, List.map_nil,
    GPT6Coeff5000.coeff_4889,
    GPT6Coeff5000.coeff_4893,
    GPT6Coeff5000.coeff_4897,
    GPT6Coeff5000.coeff_4901,
    GPT6Coeff5000.coeff_4909,
    GPT6Coeff5000.coeff_4913,
    GPT6Coeff5000.coeff_4917,
    GPT6Coeff5000.coeff_4921,
    GPT6Coeff5000.coeff_4929,
    GPT6Coeff5000.coeff_4933,
    GPT6Coeff5000.coeff_4937,
    GPT6Coeff5000.coeff_4941,
    GPT6Coeff5000.coeff_4949,
    GPT6Coeff5000.coeff_4953,
    GPT6Coeff5000.coeff_4957,
    GPT6Coeff5000.coeff_4961,
    GPT6Coeff5000.coeff_4969,
    GPT6Coeff5000.coeff_4973,
    GPT6Coeff5000.coeff_4977,
    GPT6Coeff5000.coeff_4981,
    GPT6Coeff5000.coeff_4989,
    GPT6Coeff5000.coeff_4993,
    GPT6Coeff5000.coeff_4997]

#print axioms k5GroupActual_39
end GPT6HardClose
