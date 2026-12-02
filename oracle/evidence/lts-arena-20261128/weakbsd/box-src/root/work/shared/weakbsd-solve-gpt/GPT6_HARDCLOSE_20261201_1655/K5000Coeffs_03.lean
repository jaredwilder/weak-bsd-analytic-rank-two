import Coeff1000Shard_004
import Coeff1000Shard_005
import Coeff1000Shard_006
/-! K5000 kernel assembly group 03: exactly 25
previously kernel-verified actual CM coefficient theorems, not
untrusted data, no recomputation of integer sqrt lattice. -/
namespace GPT6HardClose
set_option maxHeartbeats 100000000
set_option maxRecDepth 100000

def k5GroupIndex_03 : List ℕ := [377,381,389,393,397,401,409,413,417,421,429,433,437,441,449,453,457,461,469,473,477,481,489,493,497]
def k5GroupPairs_03 : List (ℕ × ℤ) := [(377,60),(381,0),(389,34),(393,0),(397,-38),(401,-2),(409,6),(413,0),(417,0),(421,30),(429,0),(433,-34),(437,0),(441,21),(449,-14),(453,0),(457,-42),(461,-38),(469,0),(473,0),(477,42),(481,-12),(489,0),(493,-20),(497,0)]

theorem k5GroupActual_03 :
  k5GroupIndex_03.map (fun n:ℕ =>
    (n,GPT6FastE2605.fastE2605Coeff1D n)) =
      k5GroupPairs_03 := by
  simp only [k5GroupIndex_03, k5GroupPairs_03,
    List.map_cons, List.map_nil,
    GPT6Coeff1000.coeff_377,
    GPT6Coeff1000.coeff_381,
    GPT6Coeff1000.coeff_389,
    GPT6Coeff1000.coeff_393,
    GPT6Coeff1000.coeff_397,
    GPT6Coeff1000.coeff_401,
    GPT6Coeff1000.coeff_409,
    GPT6Coeff1000.coeff_413,
    GPT6Coeff1000.coeff_417,
    GPT6Coeff1000.coeff_421,
    GPT6Coeff1000.coeff_429,
    GPT6Coeff1000.coeff_433,
    GPT6Coeff1000.coeff_437,
    GPT6Coeff1000.coeff_441,
    GPT6Coeff1000.coeff_449,
    GPT6Coeff1000.coeff_453,
    GPT6Coeff1000.coeff_457,
    GPT6Coeff1000.coeff_461,
    GPT6Coeff1000.coeff_469,
    GPT6Coeff1000.coeff_473,
    GPT6Coeff1000.coeff_477,
    GPT6Coeff1000.coeff_481,
    GPT6Coeff1000.coeff_489,
    GPT6Coeff1000.coeff_493,
    GPT6Coeff1000.coeff_497]

#print axioms k5GroupActual_03
end GPT6HardClose
