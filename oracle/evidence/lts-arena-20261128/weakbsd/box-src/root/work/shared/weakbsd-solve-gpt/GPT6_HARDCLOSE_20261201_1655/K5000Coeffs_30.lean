import Coeff5000Shard_027
import Coeff5000Shard_028
/-! K5000 kernel assembly group 30: exactly 25
previously kernel-verified actual CM coefficient theorems, not
untrusted data, no recomputation of integer sqrt lattice. -/
namespace GPT6HardClose
set_option maxHeartbeats 100000000
set_option maxRecDepth 100000

def k5GroupIndex_30 : List ℕ := [3757,3761,3769,3773,3777,3781,3789,3793,3797,3801,3809,3813,3817,3821,3829,3833,3837,3841,3849,3853,3857,3861,3869,3873,3877]
def k5GroupPairs_30 : List (ℕ × ℤ) := [(3757,78),(3761,50),(3769,-26),(3773,0),(3777,0),(3781,0),(3789,-90),(3793,66),(3797,-82),(3801,0),(3809,-204),(3813,0),(3817,0),(3821,122),(3829,0),(3833,106),(3837,0),(3841,0),(3849,0),(3853,6),(3857,0),(3861,0),(3869,84),(3873,0),(3877,62)]

theorem k5GroupActual_30 :
  k5GroupIndex_30.map (fun n:ℕ =>
    (n,GPT6FastE2605.fastE2605Coeff1D n)) =
      k5GroupPairs_30 := by
  simp only [k5GroupIndex_30, k5GroupPairs_30,
    List.map_cons, List.map_nil,
    GPT6Coeff5000.coeff_3757,
    GPT6Coeff5000.coeff_3761,
    GPT6Coeff5000.coeff_3769,
    GPT6Coeff5000.coeff_3773,
    GPT6Coeff5000.coeff_3777,
    GPT6Coeff5000.coeff_3781,
    GPT6Coeff5000.coeff_3789,
    GPT6Coeff5000.coeff_3793,
    GPT6Coeff5000.coeff_3797,
    GPT6Coeff5000.coeff_3801,
    GPT6Coeff5000.coeff_3809,
    GPT6Coeff5000.coeff_3813,
    GPT6Coeff5000.coeff_3817,
    GPT6Coeff5000.coeff_3821,
    GPT6Coeff5000.coeff_3829,
    GPT6Coeff5000.coeff_3833,
    GPT6Coeff5000.coeff_3837,
    GPT6Coeff5000.coeff_3841,
    GPT6Coeff5000.coeff_3849,
    GPT6Coeff5000.coeff_3853,
    GPT6Coeff5000.coeff_3857,
    GPT6Coeff5000.coeff_3861,
    GPT6Coeff5000.coeff_3869,
    GPT6Coeff5000.coeff_3873,
    GPT6Coeff5000.coeff_3877]

#print axioms k5GroupActual_30
end GPT6HardClose
