import Coeff5000Shard_003
import Coeff5000Shard_004
import Coeff5000Shard_005
/-! K5000 kernel assembly group 11: exactly 25
previously kernel-verified actual CM coefficient theorems, not
untrusted data, no recomputation of integer sqrt lattice. -/
namespace GPT6HardClose
set_option maxHeartbeats 100000000
set_option maxRecDepth 100000

def k5GroupIndex_11 : List ℕ := [1381,1389,1393,1397,1401,1409,1413,1417,1421,1429,1433,1437,1441,1449,1453,1457,1461,1469,1473,1477,1481,1489,1493,1497,1501]
def k5GroupPairs_11 : List (ℕ × ℤ) := [(1381,-30),(1389,0),(1393,0),(1397,0),(1401,0),(1409,-50),(1413,-66),(1417,36),(1421,70),(1429,-46),(1433,-74),(1437,0),(1441,0),(1449,0),(1453,-6),(1457,0),(1461,0),(1469,-84),(1473,0),(1477,0),(1481,70),(1489,66),(1493,14),(1497,0),(1501,0)]

theorem k5GroupActual_11 :
  k5GroupIndex_11.map (fun n:ℕ =>
    (n,GPT6FastE2605.fastE2605Coeff1D n)) =
      k5GroupPairs_11 := by
  simp only [k5GroupIndex_11, k5GroupPairs_11,
    List.map_cons, List.map_nil,
    GPT6Coeff5000.coeff_1381,
    GPT6Coeff5000.coeff_1389,
    GPT6Coeff5000.coeff_1393,
    GPT6Coeff5000.coeff_1397,
    GPT6Coeff5000.coeff_1401,
    GPT6Coeff5000.coeff_1409,
    GPT6Coeff5000.coeff_1413,
    GPT6Coeff5000.coeff_1417,
    GPT6Coeff5000.coeff_1421,
    GPT6Coeff5000.coeff_1429,
    GPT6Coeff5000.coeff_1433,
    GPT6Coeff5000.coeff_1437,
    GPT6Coeff5000.coeff_1441,
    GPT6Coeff5000.coeff_1449,
    GPT6Coeff5000.coeff_1453,
    GPT6Coeff5000.coeff_1457,
    GPT6Coeff5000.coeff_1461,
    GPT6Coeff5000.coeff_1469,
    GPT6Coeff5000.coeff_1473,
    GPT6Coeff5000.coeff_1477,
    GPT6Coeff5000.coeff_1481,
    GPT6Coeff5000.coeff_1489,
    GPT6Coeff5000.coeff_1493,
    GPT6Coeff5000.coeff_1497,
    GPT6Coeff5000.coeff_1501]

#print axioms k5GroupActual_11
end GPT6HardClose
