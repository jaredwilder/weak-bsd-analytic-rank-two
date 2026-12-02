import Coeff5000Shard_026
import Coeff5000Shard_027
/-! K5000 kernel assembly group 29: exactly 25
previously kernel-verified actual CM coefficient theorems, not
untrusted data, no recomputation of integer sqrt lattice. -/
namespace GPT6HardClose
set_option maxHeartbeats 100000000
set_option maxRecDepth 100000

def k5GroupIndex_29 : List ℕ := [3633,3637,3641,3649,3653,3657,3661,3669,3673,3677,3681,3689,3693,3697,3701,3709,3713,3717,3721,3729,3733,3737,3741,3749,3753]
def k5GroupPairs_29 : List (ℕ × ℤ) := [(3633,0),(3637,-78),(3641,0),(3649,100),(3653,60),(3657,0),(3661,0),(3669,0),(3673,-74),(3677,118),(3681,-18),(3689,0),(3693,0),(3697,-98),(3701,-110),(3709,-106),(3713,0),(3717,0),(3721,39),(3729,0),(3733,-114),(3737,-4),(3741,0),(3749,0),(3753,0)]

theorem k5GroupActual_29 :
  k5GroupIndex_29.map (fun n:ℕ =>
    (n,GPT6FastE2605.fastE2605Coeff1D n)) =
      k5GroupPairs_29 := by
  simp only [k5GroupIndex_29, k5GroupPairs_29,
    List.map_cons, List.map_nil,
    GPT6Coeff5000.coeff_3633,
    GPT6Coeff5000.coeff_3637,
    GPT6Coeff5000.coeff_3641,
    GPT6Coeff5000.coeff_3649,
    GPT6Coeff5000.coeff_3653,
    GPT6Coeff5000.coeff_3657,
    GPT6Coeff5000.coeff_3661,
    GPT6Coeff5000.coeff_3669,
    GPT6Coeff5000.coeff_3673,
    GPT6Coeff5000.coeff_3677,
    GPT6Coeff5000.coeff_3681,
    GPT6Coeff5000.coeff_3689,
    GPT6Coeff5000.coeff_3693,
    GPT6Coeff5000.coeff_3697,
    GPT6Coeff5000.coeff_3701,
    GPT6Coeff5000.coeff_3709,
    GPT6Coeff5000.coeff_3713,
    GPT6Coeff5000.coeff_3717,
    GPT6Coeff5000.coeff_3721,
    GPT6Coeff5000.coeff_3729,
    GPT6Coeff5000.coeff_3733,
    GPT6Coeff5000.coeff_3737,
    GPT6Coeff5000.coeff_3741,
    GPT6Coeff5000.coeff_3749,
    GPT6Coeff5000.coeff_3753]

#print axioms k5GroupActual_29
end GPT6HardClose
