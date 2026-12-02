import Coeff5000Shard_023
import Coeff5000Shard_024
import Coeff5000Shard_025
/-! K5000 kernel assembly group 27: exactly 25
previously kernel-verified actual CM coefficient theorems, not
untrusted data, no recomputation of integer sqrt lattice. -/
namespace GPT6HardClose
set_option maxHeartbeats 100000000
set_option maxRecDepth 100000

def k5GroupIndex_27 : List ℕ := [3381,3389,3393,3397,3401,3409,3413,3417,3421,3429,3433,3437,3441,3449,3453,3457,3461,3469,3473,3477,3481,3489,3493,3497,3501]
def k5GroupPairs_27 : List (ℕ × ℤ) := [(3381,0),(3389,-10),(3393,-180),(3397,0),(3401,0),(3409,0),(3413,-14),(3417,0),(3421,0),(3429,0),(3433,-54),(3437,0),(3441,0),(3449,-86),(3453,0),(3457,-78),(3461,-62),(3469,90),(3473,0),(3477,0),(3481,-59),(3489,0),(3493,0),(3497,-156),(3501,-102)]

theorem k5GroupActual_27 :
  k5GroupIndex_27.map (fun n:ℕ =>
    (n,GPT6FastE2605.fastE2605Coeff1D n)) =
      k5GroupPairs_27 := by
  simp only [k5GroupIndex_27, k5GroupPairs_27,
    List.map_cons, List.map_nil,
    GPT6Coeff5000.coeff_3381,
    GPT6Coeff5000.coeff_3389,
    GPT6Coeff5000.coeff_3393,
    GPT6Coeff5000.coeff_3397,
    GPT6Coeff5000.coeff_3401,
    GPT6Coeff5000.coeff_3409,
    GPT6Coeff5000.coeff_3413,
    GPT6Coeff5000.coeff_3417,
    GPT6Coeff5000.coeff_3421,
    GPT6Coeff5000.coeff_3429,
    GPT6Coeff5000.coeff_3433,
    GPT6Coeff5000.coeff_3437,
    GPT6Coeff5000.coeff_3441,
    GPT6Coeff5000.coeff_3449,
    GPT6Coeff5000.coeff_3453,
    GPT6Coeff5000.coeff_3457,
    GPT6Coeff5000.coeff_3461,
    GPT6Coeff5000.coeff_3469,
    GPT6Coeff5000.coeff_3473,
    GPT6Coeff5000.coeff_3477,
    GPT6Coeff5000.coeff_3481,
    GPT6Coeff5000.coeff_3489,
    GPT6Coeff5000.coeff_3493,
    GPT6Coeff5000.coeff_3497,
    GPT6Coeff5000.coeff_3501]

#print axioms k5GroupActual_27
end GPT6HardClose
