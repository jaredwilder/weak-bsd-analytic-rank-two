import Coeff5000Shard_005
import Coeff5000Shard_006
/-! K5000 kernel assembly group 12: exactly 25
previously kernel-verified actual CM coefficient theorems, not
untrusted data, no recomputation of integer sqrt lattice. -/
namespace GPT6HardClose
set_option maxHeartbeats 100000000
set_option maxRecDepth 100000

def k5GroupIndex_12 : List ℕ := [1509,1513,1517,1521,1529,1533,1537,1541,1549,1553,1557,1561,1569,1573,1577,1581,1589,1593,1597,1601,1609,1613,1617,1621,1629]
def k5GroupPairs_12 : List (ℕ × ℤ) := [(1509,0),(1513,-20),(1517,-20),(1521,-69),(1529,0),(1533,0),(1537,140),(1541,0),(1549,-70),(1553,46),(1557,78),(1561,0),(1569,0),(1573,66),(1577,0),(1581,0),(1589,0),(1593,0),(1597,-42),(1601,-2),(1609,6),(1613,26),(1617,0),(1621,78),(1629,-54)]

theorem k5GroupActual_12 :
  k5GroupIndex_12.map (fun n:ℕ =>
    (n,GPT6FastE2605.fastE2605Coeff1D n)) =
      k5GroupPairs_12 := by
  simp only [k5GroupIndex_12, k5GroupPairs_12,
    List.map_cons, List.map_nil,
    GPT6Coeff5000.coeff_1509,
    GPT6Coeff5000.coeff_1513,
    GPT6Coeff5000.coeff_1517,
    GPT6Coeff5000.coeff_1521,
    GPT6Coeff5000.coeff_1529,
    GPT6Coeff5000.coeff_1533,
    GPT6Coeff5000.coeff_1537,
    GPT6Coeff5000.coeff_1541,
    GPT6Coeff5000.coeff_1549,
    GPT6Coeff5000.coeff_1553,
    GPT6Coeff5000.coeff_1557,
    GPT6Coeff5000.coeff_1561,
    GPT6Coeff5000.coeff_1569,
    GPT6Coeff5000.coeff_1573,
    GPT6Coeff5000.coeff_1577,
    GPT6Coeff5000.coeff_1581,
    GPT6Coeff5000.coeff_1589,
    GPT6Coeff5000.coeff_1593,
    GPT6Coeff5000.coeff_1597,
    GPT6Coeff5000.coeff_1601,
    GPT6Coeff5000.coeff_1609,
    GPT6Coeff5000.coeff_1613,
    GPT6Coeff5000.coeff_1617,
    GPT6Coeff5000.coeff_1621,
    GPT6Coeff5000.coeff_1629]

#print axioms k5GroupActual_12
end GPT6HardClose
