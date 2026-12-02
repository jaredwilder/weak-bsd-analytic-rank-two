import Coeff5000Shard_025
import Coeff5000Shard_026
/-! K5000 kernel assembly group 28: exactly 25
previously kernel-verified actual CM coefficient theorems, not
untrusted data, no recomputation of integer sqrt lattice. -/
namespace GPT6HardClose
set_option maxHeartbeats 100000000
set_option maxRecDepth 100000

def k5GroupIndex_28 : List ℕ := [3509,3513,3517,3521,3529,3533,3537,3541,3549,3553,3557,3561,3569,3573,3577,3581,3589,3593,3597,3601,3609,3613,3617,3621,3629]
def k5GroupPairs_28 : List (ℕ × ℤ) := [(3509,110),(3513,0),(3517,-118),(3521,0),(3529,-70),(3533,26),(3537,0),(3541,-50),(3549,0),(3553,0),(3557,98),(3561,0),(3569,0),(3573,114),(3577,42),(3581,-118),(3589,-36),(3593,106),(3597,0),(3601,108),(3609,6),(3613,86),(3617,82),(3621,0),(3629,0)]

theorem k5GroupActual_28 :
  k5GroupIndex_28.map (fun n:ℕ =>
    (n,GPT6FastE2605.fastE2605Coeff1D n)) =
      k5GroupPairs_28 := by
  simp only [k5GroupIndex_28, k5GroupPairs_28,
    List.map_cons, List.map_nil,
    GPT6Coeff5000.coeff_3509,
    GPT6Coeff5000.coeff_3513,
    GPT6Coeff5000.coeff_3517,
    GPT6Coeff5000.coeff_3521,
    GPT6Coeff5000.coeff_3529,
    GPT6Coeff5000.coeff_3533,
    GPT6Coeff5000.coeff_3537,
    GPT6Coeff5000.coeff_3541,
    GPT6Coeff5000.coeff_3549,
    GPT6Coeff5000.coeff_3553,
    GPT6Coeff5000.coeff_3557,
    GPT6Coeff5000.coeff_3561,
    GPT6Coeff5000.coeff_3569,
    GPT6Coeff5000.coeff_3573,
    GPT6Coeff5000.coeff_3577,
    GPT6Coeff5000.coeff_3581,
    GPT6Coeff5000.coeff_3589,
    GPT6Coeff5000.coeff_3593,
    GPT6Coeff5000.coeff_3597,
    GPT6Coeff5000.coeff_3601,
    GPT6Coeff5000.coeff_3609,
    GPT6Coeff5000.coeff_3613,
    GPT6Coeff5000.coeff_3617,
    GPT6Coeff5000.coeff_3621,
    GPT6Coeff5000.coeff_3629]

#print axioms k5GroupActual_28
end GPT6HardClose
