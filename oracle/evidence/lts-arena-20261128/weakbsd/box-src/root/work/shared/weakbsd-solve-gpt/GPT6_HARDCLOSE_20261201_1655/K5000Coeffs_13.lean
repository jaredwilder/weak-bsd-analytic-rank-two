import Coeff5000Shard_006
import Coeff5000Shard_007
/-! K5000 kernel assembly group 13: exactly 25
previously kernel-verified actual CM coefficient theorems, not
untrusted data, no recomputation of integer sqrt lattice. -/
namespace GPT6HardClose
set_option maxHeartbeats 100000000
set_option maxRecDepth 100000

def k5GroupIndex_13 : List ℕ := [1633,1637,1641,1649,1653,1657,1661,1669,1673,1677,1681,1689,1693,1697,1701,1709,1713,1717,1721,1729,1733,1737,1741,1749,1753]
def k5GroupPairs_13 : List (ℕ × ℤ) := [(1633,0),(1637,-62),(1641,0),(1649,-36),(1653,0),(1657,38),(1661,0),(1669,30),(1673,0),(1677,0),(1681,59),(1689,0),(1693,74),(1697,82),(1701,0),(1709,-70),(1713,0),(1717,-4),(1721,22),(1729,0),(1733,-34),(1737,42),(1741,58),(1749,0),(1753,-54)]

theorem k5GroupActual_13 :
  k5GroupIndex_13.map (fun n:ℕ =>
    (n,GPT6FastE2605.fastE2605Coeff1D n)) =
      k5GroupPairs_13 := by
  simp only [k5GroupIndex_13, k5GroupPairs_13,
    List.map_cons, List.map_nil,
    GPT6Coeff5000.coeff_1633,
    GPT6Coeff5000.coeff_1637,
    GPT6Coeff5000.coeff_1641,
    GPT6Coeff5000.coeff_1649,
    GPT6Coeff5000.coeff_1653,
    GPT6Coeff5000.coeff_1657,
    GPT6Coeff5000.coeff_1661,
    GPT6Coeff5000.coeff_1669,
    GPT6Coeff5000.coeff_1673,
    GPT6Coeff5000.coeff_1677,
    GPT6Coeff5000.coeff_1681,
    GPT6Coeff5000.coeff_1689,
    GPT6Coeff5000.coeff_1693,
    GPT6Coeff5000.coeff_1697,
    GPT6Coeff5000.coeff_1701,
    GPT6Coeff5000.coeff_1709,
    GPT6Coeff5000.coeff_1713,
    GPT6Coeff5000.coeff_1717,
    GPT6Coeff5000.coeff_1721,
    GPT6Coeff5000.coeff_1729,
    GPT6Coeff5000.coeff_1733,
    GPT6Coeff5000.coeff_1737,
    GPT6Coeff5000.coeff_1741,
    GPT6Coeff5000.coeff_1749,
    GPT6Coeff5000.coeff_1753]

#print axioms k5GroupActual_13
end GPT6HardClose
