import Coeff5000Shard_030
import Coeff5000Shard_031
/-! K5000 kernel assembly group 32: exactly 25
previously kernel-verified actual CM coefficient theorems, not
untrusted data, no recomputation of integer sqrt lattice. -/
namespace GPT6HardClose
set_option maxHeartbeats 100000000
set_option maxRecDepth 100000

def k5GroupIndex_32 : List ℕ := [4009,4013,4017,4021,4029,4033,4037,4041,4049,4053,4057,4061,4069,4073,4077,4081,4089,4093,4097,4101,4109,4113,4117,4121,4129]
def k5GroupPairs_32 : List (ℕ × ℤ) := [(4009,0),(4013,26),(4017,0),(4021,-78),(4029,0),(4033,-12),(4037,0),(4041,42),(4049,-110),(4053,0),(4057,-118),(4061,0),(4069,156),(4073,74),(4077,0),(4081,0),(4089,0),(4093,54),(4097,60),(4101,0),(4109,0),(4113,126),(4117,0),(4121,132),(4129,46)]

theorem k5GroupActual_32 :
  k5GroupIndex_32.map (fun n:ℕ =>
    (n,GPT6FastE2605.fastE2605Coeff1D n)) =
      k5GroupPairs_32 := by
  simp only [k5GroupIndex_32, k5GroupPairs_32,
    List.map_cons, List.map_nil,
    GPT6Coeff5000.coeff_4009,
    GPT6Coeff5000.coeff_4013,
    GPT6Coeff5000.coeff_4017,
    GPT6Coeff5000.coeff_4021,
    GPT6Coeff5000.coeff_4029,
    GPT6Coeff5000.coeff_4033,
    GPT6Coeff5000.coeff_4037,
    GPT6Coeff5000.coeff_4041,
    GPT6Coeff5000.coeff_4049,
    GPT6Coeff5000.coeff_4053,
    GPT6Coeff5000.coeff_4057,
    GPT6Coeff5000.coeff_4061,
    GPT6Coeff5000.coeff_4069,
    GPT6Coeff5000.coeff_4073,
    GPT6Coeff5000.coeff_4077,
    GPT6Coeff5000.coeff_4081,
    GPT6Coeff5000.coeff_4089,
    GPT6Coeff5000.coeff_4093,
    GPT6Coeff5000.coeff_4097,
    GPT6Coeff5000.coeff_4101,
    GPT6Coeff5000.coeff_4109,
    GPT6Coeff5000.coeff_4113,
    GPT6Coeff5000.coeff_4117,
    GPT6Coeff5000.coeff_4121,
    GPT6Coeff5000.coeff_4129]

#print axioms k5GroupActual_32
end GPT6HardClose
