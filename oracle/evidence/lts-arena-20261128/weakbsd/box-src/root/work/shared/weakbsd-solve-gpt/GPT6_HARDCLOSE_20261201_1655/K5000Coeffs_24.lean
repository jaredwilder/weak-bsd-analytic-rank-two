import Coeff5000Shard_020
import Coeff5000Shard_021
/-! K5000 kernel assembly group 24: exactly 25
previously kernel-verified actual CM coefficient theorems, not
untrusted data, no recomputation of integer sqrt lattice. -/
namespace GPT6HardClose
set_option maxHeartbeats 100000000
set_option maxRecDepth 100000

def k5GroupIndex_24 : List ℕ := [3009,3013,3017,3021,3029,3033,3037,3041,3049,3053,3057,3061,3069,3073,3077,3081,3089,3093,3097,3101,3109,3113,3117,3121,3129]
def k5GroupPairs_24 : List (ℕ × ℤ) := [(3009,0),(3013,0),(3017,0),(3021,0),(3029,156),(3033,-54),(3037,22),(3041,110),(3049,-90),(3053,0),(3057,0),(3061,110),(3069,0),(3073,0),(3077,36),(3081,0),(3089,-110),(3093,0),(3097,0),(3101,0),(3109,-94),(3113,0),(3117,0),(3121,-78),(3129,0)]

theorem k5GroupActual_24 :
  k5GroupIndex_24.map (fun n:ℕ =>
    (n,GPT6FastE2605.fastE2605Coeff1D n)) =
      k5GroupPairs_24 := by
  simp only [k5GroupIndex_24, k5GroupPairs_24,
    List.map_cons, List.map_nil,
    GPT6Coeff5000.coeff_3009,
    GPT6Coeff5000.coeff_3013,
    GPT6Coeff5000.coeff_3017,
    GPT6Coeff5000.coeff_3021,
    GPT6Coeff5000.coeff_3029,
    GPT6Coeff5000.coeff_3033,
    GPT6Coeff5000.coeff_3037,
    GPT6Coeff5000.coeff_3041,
    GPT6Coeff5000.coeff_3049,
    GPT6Coeff5000.coeff_3053,
    GPT6Coeff5000.coeff_3057,
    GPT6Coeff5000.coeff_3061,
    GPT6Coeff5000.coeff_3069,
    GPT6Coeff5000.coeff_3073,
    GPT6Coeff5000.coeff_3077,
    GPT6Coeff5000.coeff_3081,
    GPT6Coeff5000.coeff_3089,
    GPT6Coeff5000.coeff_3093,
    GPT6Coeff5000.coeff_3097,
    GPT6Coeff5000.coeff_3101,
    GPT6Coeff5000.coeff_3109,
    GPT6Coeff5000.coeff_3113,
    GPT6Coeff5000.coeff_3117,
    GPT6Coeff5000.coeff_3121,
    GPT6Coeff5000.coeff_3129]

#print axioms k5GroupActual_24
end GPT6HardClose
