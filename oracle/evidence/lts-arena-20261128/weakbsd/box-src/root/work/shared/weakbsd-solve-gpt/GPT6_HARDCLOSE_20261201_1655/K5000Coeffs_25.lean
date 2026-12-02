import Coeff5000Shard_021
import Coeff5000Shard_022
/-! K5000 kernel assembly group 25: exactly 25
previously kernel-verified actual CM coefficient theorems, not
untrusted data, no recomputation of integer sqrt lattice. -/
namespace GPT6HardClose
set_option maxHeartbeats 100000000
set_option maxRecDepth 100000

def k5GroupIndex_25 : List ℕ := [3133,3137,3141,3149,3153,3157,3161,3169,3173,3177,3181,3189,3193,3197,3201,3209,3213,3217,3221,3229,3233,3237,3241,3249,3253]
def k5GroupPairs_25 : List (ℕ × ℤ) := [(3133,-180),(3137,-2),(3141,-30),(3149,0),(3153,0),(3157,0),(3161,60),(3169,110),(3173,0),(3177,102),(3181,-90),(3189,0),(3193,0),(3197,0),(3201,0),(3209,106),(3213,0),(3217,18),(3221,-110),(3229,-54),(3233,-140),(3237,0),(3241,0),(3249,57),(3253,114)]

theorem k5GroupActual_25 :
  k5GroupIndex_25.map (fun n:ℕ =>
    (n,GPT6FastE2605.fastE2605Coeff1D n)) =
      k5GroupPairs_25 := by
  simp only [k5GroupIndex_25, k5GroupPairs_25,
    List.map_cons, List.map_nil,
    GPT6Coeff5000.coeff_3133,
    GPT6Coeff5000.coeff_3137,
    GPT6Coeff5000.coeff_3141,
    GPT6Coeff5000.coeff_3149,
    GPT6Coeff5000.coeff_3153,
    GPT6Coeff5000.coeff_3157,
    GPT6Coeff5000.coeff_3161,
    GPT6Coeff5000.coeff_3169,
    GPT6Coeff5000.coeff_3173,
    GPT6Coeff5000.coeff_3177,
    GPT6Coeff5000.coeff_3181,
    GPT6Coeff5000.coeff_3189,
    GPT6Coeff5000.coeff_3193,
    GPT6Coeff5000.coeff_3197,
    GPT6Coeff5000.coeff_3201,
    GPT6Coeff5000.coeff_3209,
    GPT6Coeff5000.coeff_3213,
    GPT6Coeff5000.coeff_3217,
    GPT6Coeff5000.coeff_3221,
    GPT6Coeff5000.coeff_3229,
    GPT6Coeff5000.coeff_3233,
    GPT6Coeff5000.coeff_3237,
    GPT6Coeff5000.coeff_3241,
    GPT6Coeff5000.coeff_3249,
    GPT6Coeff5000.coeff_3253]

#print axioms k5GroupActual_25
end GPT6HardClose
