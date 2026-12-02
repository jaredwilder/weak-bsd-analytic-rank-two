import Coeff5000Shard_036
import Coeff5000Shard_037
/-! K5000 kernel assembly group 37: exactly 25
previously kernel-verified actual CM coefficient theorems, not
untrusted data, no recomputation of integer sqrt lattice. -/
namespace GPT6HardClose
set_option maxHeartbeats 100000000
set_option maxRecDepth 100000

def k5GroupIndex_37 : List ℕ := [4633,4637,4641,4649,4653,4657,4661,4669,4673,4677,4681,4693,4697,4701,4709,4713,4717,4721,4729,4733,4737,4741,4749,4753,4757]
def k5GroupPairs_37 : List (ℕ × ℤ) := [(4633,-140),(4637,-118),(4641,0),(4649,10),(4653,0),(4657,78),(4661,0),(4669,0),(4673,14),(4677,0),(4681,0),(4693,114),(4697,0),(4701,0),(4709,-36),(4713,0),(4717,140),(4721,50),(4729,90),(4733,74),(4737,0),(4741,0),(4749,0),(4753,126),(4757,0)]

theorem k5GroupActual_37 :
  k5GroupIndex_37.map (fun n:ℕ =>
    (n,GPT6FastE2605.fastE2605Coeff1D n)) =
      k5GroupPairs_37 := by
  simp only [k5GroupIndex_37, k5GroupPairs_37,
    List.map_cons, List.map_nil,
    GPT6Coeff5000.coeff_4633,
    GPT6Coeff5000.coeff_4637,
    GPT6Coeff5000.coeff_4641,
    GPT6Coeff5000.coeff_4649,
    GPT6Coeff5000.coeff_4653,
    GPT6Coeff5000.coeff_4657,
    GPT6Coeff5000.coeff_4661,
    GPT6Coeff5000.coeff_4669,
    GPT6Coeff5000.coeff_4673,
    GPT6Coeff5000.coeff_4677,
    GPT6Coeff5000.coeff_4681,
    GPT6Coeff5000.coeff_4693,
    GPT6Coeff5000.coeff_4697,
    GPT6Coeff5000.coeff_4701,
    GPT6Coeff5000.coeff_4709,
    GPT6Coeff5000.coeff_4713,
    GPT6Coeff5000.coeff_4717,
    GPT6Coeff5000.coeff_4721,
    GPT6Coeff5000.coeff_4729,
    GPT6Coeff5000.coeff_4733,
    GPT6Coeff5000.coeff_4737,
    GPT6Coeff5000.coeff_4741,
    GPT6Coeff5000.coeff_4749,
    GPT6Coeff5000.coeff_4753,
    GPT6Coeff5000.coeff_4757]

#print axioms k5GroupActual_37
end GPT6HardClose
