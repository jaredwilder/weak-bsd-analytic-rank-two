import Coeff5000Shard_008
import Coeff5000Shard_009
import Coeff5000Shard_010
/-! K5000 kernel assembly group 15: exactly 25
previously kernel-verified actual CM coefficient theorems, not
untrusted data, no recomputation of integer sqrt lattice. -/
namespace GPT6HardClose
set_option maxHeartbeats 100000000
set_option maxRecDepth 100000

def k5GroupIndex_15 : List ℕ := [1881,1889,1893,1897,1901,1909,1913,1917,1921,1929,1933,1937,1941,1949,1953,1957,1961,1969,1973,1977,1981,1989,1993,1997,2001]
def k5GroupPairs_15 : List (ℕ × ℤ) := [(1881,0),(1889,-34),(1893,0),(1897,0),(1901,70),(1909,0),(1913,-86),(1917,0),(1921,28),(1929,0),(1933,26),(1937,84),(1941,0),(1949,-86),(1953,0),(1957,0),(1961,-28),(1969,0),(1973,46),(1977,0),(1981,0),(1989,36),(1993,-86),(1997,-58),(2001,0)]

theorem k5GroupActual_15 :
  k5GroupIndex_15.map (fun n:ℕ =>
    (n,GPT6FastE2605.fastE2605Coeff1D n)) =
      k5GroupPairs_15 := by
  simp only [k5GroupIndex_15, k5GroupPairs_15,
    List.map_cons, List.map_nil,
    GPT6Coeff5000.coeff_1881,
    GPT6Coeff5000.coeff_1889,
    GPT6Coeff5000.coeff_1893,
    GPT6Coeff5000.coeff_1897,
    GPT6Coeff5000.coeff_1901,
    GPT6Coeff5000.coeff_1909,
    GPT6Coeff5000.coeff_1913,
    GPT6Coeff5000.coeff_1917,
    GPT6Coeff5000.coeff_1921,
    GPT6Coeff5000.coeff_1929,
    GPT6Coeff5000.coeff_1933,
    GPT6Coeff5000.coeff_1937,
    GPT6Coeff5000.coeff_1941,
    GPT6Coeff5000.coeff_1949,
    GPT6Coeff5000.coeff_1953,
    GPT6Coeff5000.coeff_1957,
    GPT6Coeff5000.coeff_1961,
    GPT6Coeff5000.coeff_1969,
    GPT6Coeff5000.coeff_1973,
    GPT6Coeff5000.coeff_1977,
    GPT6Coeff5000.coeff_1981,
    GPT6Coeff5000.coeff_1989,
    GPT6Coeff5000.coeff_1993,
    GPT6Coeff5000.coeff_1997,
    GPT6Coeff5000.coeff_2001]

#print axioms k5GroupActual_15
end GPT6HardClose
