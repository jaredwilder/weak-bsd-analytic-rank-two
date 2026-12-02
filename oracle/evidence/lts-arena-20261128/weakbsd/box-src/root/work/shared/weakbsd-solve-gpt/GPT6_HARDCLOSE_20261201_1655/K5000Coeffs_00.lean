import Coeff1000Shard_000
import Coeff1000Shard_001
/-! K5000 kernel assembly group 00: exactly 25
previously kernel-verified actual CM coefficient theorems, not
untrusted data, no recomputation of integer sqrt lattice. -/
namespace GPT6HardClose
set_option maxHeartbeats 100000000
set_option maxRecDepth 100000

def k5GroupIndex_00 : List ℕ := [1,9,13,17,21,29,33,37,41,49,53,57,61,69,73,77,81,89,93,97,101,109,113,117,121]
def k5GroupPairs_00 : List (ℕ × ℤ) := [(1,1),(9,-3),(13,-6),(17,2),(21,0),(29,-10),(33,0),(37,2),(41,-10),(49,-7),(53,-14),(57,0),(61,10),(69,0),(73,-6),(77,0),(81,9),(89,-10),(93,0),(97,-18),(101,-2),(109,-6),(113,14),(117,18),(121,-11)]

theorem k5GroupActual_00 :
  k5GroupIndex_00.map (fun n:ℕ =>
    (n,GPT6FastE2605.fastE2605Coeff1D n)) =
      k5GroupPairs_00 := by
  simp only [k5GroupIndex_00, k5GroupPairs_00,
    List.map_cons, List.map_nil,
    GPT6Coeff1000.coeff_1,
    GPT6Coeff1000.coeff_9,
    GPT6Coeff1000.coeff_13,
    GPT6Coeff1000.coeff_17,
    GPT6Coeff1000.coeff_21,
    GPT6Coeff1000.coeff_29,
    GPT6Coeff1000.coeff_33,
    GPT6Coeff1000.coeff_37,
    GPT6Coeff1000.coeff_41,
    GPT6Coeff1000.coeff_49,
    GPT6Coeff1000.coeff_53,
    GPT6Coeff1000.coeff_57,
    GPT6Coeff1000.coeff_61,
    GPT6Coeff1000.coeff_69,
    GPT6Coeff1000.coeff_73,
    GPT6Coeff1000.coeff_77,
    GPT6Coeff1000.coeff_81,
    GPT6Coeff1000.coeff_89,
    GPT6Coeff1000.coeff_93,
    GPT6Coeff1000.coeff_97,
    GPT6Coeff1000.coeff_101,
    GPT6Coeff1000.coeff_109,
    GPT6Coeff1000.coeff_113,
    GPT6Coeff1000.coeff_117,
    GPT6Coeff1000.coeff_121]

#print axioms k5GroupActual_00
end GPT6HardClose
