import K5000Coeffs_10
import K5000Coeffs_11
import K5000Coeffs_12
import K5000Coeffs_13
import K5000Coeffs_14
import K5000Coeffs_15
import K5000Coeffs_16
import K5000Coeffs_17
import K5000Coeffs_18
import K5000Coeffs_19
import PairListSemantics
/-! Genuine gaussian CM exact 250-value list aggregation using only
ten separately compiled kernel-shard theorems; no numeric oracle. -/
namespace GPT6HardClose
open GPT6CoeffTable
set_option maxHeartbeats 1000000000
set_option maxRecDepth 100000
def k5AggIndex_01 : List ℕ := k5GroupIndex_10 ++
  k5GroupIndex_11 ++
  k5GroupIndex_12 ++
  k5GroupIndex_13 ++
  k5GroupIndex_14 ++
  k5GroupIndex_15 ++
  k5GroupIndex_16 ++
  k5GroupIndex_17 ++
  k5GroupIndex_18 ++
  k5GroupIndex_19
def k5AggPairs_01 : List (ℕ × ℤ) := k5GroupPairs_10 ++
  k5GroupPairs_11 ++
  k5GroupPairs_12 ++
  k5GroupPairs_13 ++
  k5GroupPairs_14 ++
  k5GroupPairs_15 ++
  k5GroupPairs_16 ++
  k5GroupPairs_17 ++
  k5GroupPairs_18 ++
  k5GroupPairs_19
def k5AggPos_01 : List (ℕ × ℕ) := [(1261,108),(1289,70),(1301,50),(1313,12),(1321,10),(1341,42),(1377,18),(1417,36),(1421,70),(1481,70),(1489,66),(1493,14),(1537,140),(1553,46),(1557,78),(1573,66),(1609,6),(1613,26),(1621,78),(1657,38),(1669,30),(1681,59),(1693,74),(1697,82),(1721,22),(1737,42),(1741,58),(1781,132),(1901,70),(1921,28),(1933,26),(1937,84),(1973,46),(1989,36),(2009,70),(2017,18),(2053,34),(2061,90),(2069,50),(2089,90),(2097,78),(2117,60),(2161,30),(2173,140),(2221,90),(2237,22),(2249,156),(2257,20),(2273,94),(2281,90),(2293,46),(2309,94),(2333,86),(2357,82),(2389,50),(2401,49),(2437,98),(2473,26),(2493,54)]
def k5AggNeg_01 : List (ℕ × ℕ) := [(1277,22),(1297,2),(1361,62),(1369,33),(1373,74),(1381,30),(1409,50),(1413,66),(1429,46),(1433,74),(1453,6),(1469,84),(1513,20),(1517,20),(1521,69),(1549,70),(1597,42),(1601,2),(1629,54),(1637,62),(1649,36),(1709,70),(1717,4),(1733,34),(1753,54),(1769,100),(1773,6),(1777,78),(1789,10),(1801,70),(1813,14),(1849,43),(1853,12),(1861,62),(1873,66),(1877,82),(1889,34),(1913,86),(1949,86),(1961,28),(1993,86),(1997,58),(2029,90),(2041,132),(2057,22),(2081,82),(2113,66),(2129,46),(2137,58),(2141,10),(2153,74),(2169,90),(2197,60),(2209,47),(2213,94),(2269,74),(2297,38),(2313,6),(2329,44),(2341,30),(2349,90),(2353,108),(2377,42),(2381,70),(2393,74),(2417,98),(2421,78),(2441,58),(2477,38),(2501,100)]

theorem k5AggActual_01 :
    k5AggIndex_01.map (fun n:ℕ =>
      (n,GPT6FastE2605.fastE2605Coeff1D n)) = k5AggPairs_01 := by
  simp only [k5AggIndex_01,k5AggPairs_01,List.map_append,
    k5GroupActual_10,
    k5GroupActual_11,
    k5GroupActual_12,
    k5GroupActual_13,
    k5GroupActual_14,
    k5GroupActual_15,
    k5GroupActual_16,
    k5GroupActual_17,
    k5GroupActual_18,
    k5GroupActual_19]

theorem k5AggPosExact_01 :
    positivePairsOf k5AggPairs_01 = k5AggPos_01 := by decide
theorem k5AggNegExact_01 :
    negativePairsOf k5AggPairs_01 = k5AggNeg_01 := by decide
#print axioms k5AggActual_01
#print axioms k5AggPosExact_01
#print axioms k5AggNegExact_01
end GPT6HardClose
