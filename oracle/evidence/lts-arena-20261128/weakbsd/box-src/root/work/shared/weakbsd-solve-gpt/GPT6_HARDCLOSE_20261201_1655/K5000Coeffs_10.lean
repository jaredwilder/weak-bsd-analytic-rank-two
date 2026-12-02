import Coeff5000Shard_002
import Coeff5000Shard_003
/-! K5000 kernel assembly group 10: exactly 25
previously kernel-verified actual CM coefficient theorems, not
untrusted data, no recomputation of integer sqrt lattice. -/
namespace GPT6HardClose
set_option maxHeartbeats 100000000
set_option maxRecDepth 100000

def k5GroupIndex_10 : List ℕ := [1257,1261,1269,1273,1277,1281,1289,1293,1297,1301,1309,1313,1317,1321,1329,1333,1337,1341,1349,1353,1357,1361,1369,1373,1377]
def k5GroupPairs_10 : List (ℕ × ℤ) := [(1257,0),(1261,108),(1269,0),(1273,0),(1277,-22),(1281,0),(1289,70),(1293,0),(1297,-2),(1301,50),(1309,0),(1313,12),(1317,0),(1321,10),(1329,0),(1333,0),(1337,0),(1341,42),(1349,0),(1353,0),(1357,0),(1361,-62),(1369,-33),(1373,-74),(1377,18)]

theorem k5GroupActual_10 :
  k5GroupIndex_10.map (fun n:ℕ =>
    (n,GPT6FastE2605.fastE2605Coeff1D n)) =
      k5GroupPairs_10 := by
  simp only [k5GroupIndex_10, k5GroupPairs_10,
    List.map_cons, List.map_nil,
    GPT6Coeff5000.coeff_1257,
    GPT6Coeff5000.coeff_1261,
    GPT6Coeff5000.coeff_1269,
    GPT6Coeff5000.coeff_1273,
    GPT6Coeff5000.coeff_1277,
    GPT6Coeff5000.coeff_1281,
    GPT6Coeff5000.coeff_1289,
    GPT6Coeff5000.coeff_1293,
    GPT6Coeff5000.coeff_1297,
    GPT6Coeff5000.coeff_1301,
    GPT6Coeff5000.coeff_1309,
    GPT6Coeff5000.coeff_1313,
    GPT6Coeff5000.coeff_1317,
    GPT6Coeff5000.coeff_1321,
    GPT6Coeff5000.coeff_1329,
    GPT6Coeff5000.coeff_1333,
    GPT6Coeff5000.coeff_1337,
    GPT6Coeff5000.coeff_1341,
    GPT6Coeff5000.coeff_1349,
    GPT6Coeff5000.coeff_1353,
    GPT6Coeff5000.coeff_1357,
    GPT6Coeff5000.coeff_1361,
    GPT6Coeff5000.coeff_1369,
    GPT6Coeff5000.coeff_1373,
    GPT6Coeff5000.coeff_1377]

#print axioms k5GroupActual_10
end GPT6HardClose
