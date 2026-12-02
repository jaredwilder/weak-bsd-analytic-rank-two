import Coeff5000Shard_022
import Coeff5000Shard_023
/-! K5000 kernel assembly group 26: exactly 25
previously kernel-verified actual CM coefficient theorems, not
untrusted data, no recomputation of integer sqrt lattice. -/
namespace GPT6HardClose
set_option maxHeartbeats 100000000
set_option maxRecDepth 100000

def k5GroupIndex_26 : List ℕ := [3257,3261,3269,3273,3277,3281,3289,3293,3297,3301,3309,3313,3317,3321,3329,3333,3337,3341,3349,3353,3357,3361,3369,3373,3377]
def k5GroupPairs_26 : List (ℕ × ℤ) := [(3257,-22),(3261,0),(3269,0),(3273,0),(3277,-140),(3281,-28),(3289,0),(3293,-20),(3297,0),(3301,98),(3309,0),(3313,114),(3317,0),(3321,-90),(3329,-50),(3333,0),(3337,0),(3341,-12),(3349,4),(3353,0),(3357,42),(3361,-30),(3369,0),(3373,6),(3377,0)]

theorem k5GroupActual_26 :
  k5GroupIndex_26.map (fun n:ℕ =>
    (n,GPT6FastE2605.fastE2605Coeff1D n)) =
      k5GroupPairs_26 := by
  simp only [k5GroupIndex_26, k5GroupPairs_26,
    List.map_cons, List.map_nil,
    GPT6Coeff5000.coeff_3257,
    GPT6Coeff5000.coeff_3261,
    GPT6Coeff5000.coeff_3269,
    GPT6Coeff5000.coeff_3273,
    GPT6Coeff5000.coeff_3277,
    GPT6Coeff5000.coeff_3281,
    GPT6Coeff5000.coeff_3289,
    GPT6Coeff5000.coeff_3293,
    GPT6Coeff5000.coeff_3297,
    GPT6Coeff5000.coeff_3301,
    GPT6Coeff5000.coeff_3309,
    GPT6Coeff5000.coeff_3313,
    GPT6Coeff5000.coeff_3317,
    GPT6Coeff5000.coeff_3321,
    GPT6Coeff5000.coeff_3329,
    GPT6Coeff5000.coeff_3333,
    GPT6Coeff5000.coeff_3337,
    GPT6Coeff5000.coeff_3341,
    GPT6Coeff5000.coeff_3349,
    GPT6Coeff5000.coeff_3353,
    GPT6Coeff5000.coeff_3357,
    GPT6Coeff5000.coeff_3361,
    GPT6Coeff5000.coeff_3369,
    GPT6Coeff5000.coeff_3373,
    GPT6Coeff5000.coeff_3377]

#print axioms k5GroupActual_26
end GPT6HardClose
