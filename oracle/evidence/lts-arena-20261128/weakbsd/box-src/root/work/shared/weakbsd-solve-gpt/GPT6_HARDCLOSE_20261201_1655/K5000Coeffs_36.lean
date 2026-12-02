import Coeff5000Shard_035
import Coeff5000Shard_036
/-! K5000 kernel assembly group 36: exactly 25
previously kernel-verified actual CM coefficient theorems, not
untrusted data, no recomputation of integer sqrt lattice. -/
namespace GPT6HardClose
set_option maxHeartbeats 100000000
set_option maxRecDepth 100000

def k5GroupIndex_36 : List ℕ := [4509,4513,4517,4521,4529,4533,4537,4541,4549,4553,4557,4561,4569,4573,4577,4581,4589,4593,4597,4601,4609,4613,4617,4621,4629]
def k5GroupPairs_36 : List (ℕ × ℤ) := [(4509,0),(4513,94),(4517,-98),(4521,0),(4529,0),(4533,0),(4537,-60),(4541,0),(4549,130),(4553,-220),(4557,0),(4561,-62),(4569,0),(4573,52),(4577,0),(4581,-30),(4589,204),(4593,0),(4597,-82),(4601,0),(4609,0),(4613,0),(4617,0),(4621,122),(4629,0)]

theorem k5GroupActual_36 :
  k5GroupIndex_36.map (fun n:ℕ =>
    (n,GPT6FastE2605.fastE2605Coeff1D n)) =
      k5GroupPairs_36 := by
  simp only [k5GroupIndex_36, k5GroupPairs_36,
    List.map_cons, List.map_nil,
    GPT6Coeff5000.coeff_4509,
    GPT6Coeff5000.coeff_4513,
    GPT6Coeff5000.coeff_4517,
    GPT6Coeff5000.coeff_4521,
    GPT6Coeff5000.coeff_4529,
    GPT6Coeff5000.coeff_4533,
    GPT6Coeff5000.coeff_4537,
    GPT6Coeff5000.coeff_4541,
    GPT6Coeff5000.coeff_4549,
    GPT6Coeff5000.coeff_4553,
    GPT6Coeff5000.coeff_4557,
    GPT6Coeff5000.coeff_4561,
    GPT6Coeff5000.coeff_4569,
    GPT6Coeff5000.coeff_4573,
    GPT6Coeff5000.coeff_4577,
    GPT6Coeff5000.coeff_4581,
    GPT6Coeff5000.coeff_4589,
    GPT6Coeff5000.coeff_4593,
    GPT6Coeff5000.coeff_4597,
    GPT6Coeff5000.coeff_4601,
    GPT6Coeff5000.coeff_4609,
    GPT6Coeff5000.coeff_4613,
    GPT6Coeff5000.coeff_4617,
    GPT6Coeff5000.coeff_4621,
    GPT6Coeff5000.coeff_4629]

#print axioms k5GroupActual_36
end GPT6HardClose
