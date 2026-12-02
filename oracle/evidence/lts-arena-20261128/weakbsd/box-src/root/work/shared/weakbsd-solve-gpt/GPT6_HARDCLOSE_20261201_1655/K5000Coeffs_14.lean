import Coeff5000Shard_007
import Coeff5000Shard_008
/-! K5000 kernel assembly group 14: exactly 25
previously kernel-verified actual CM coefficient theorems, not
untrusted data, no recomputation of integer sqrt lattice. -/
namespace GPT6HardClose
set_option maxHeartbeats 100000000
set_option maxRecDepth 100000

def k5GroupIndex_14 : List ℕ := [1757,1761,1769,1773,1777,1781,1789,1793,1797,1801,1809,1813,1817,1821,1829,1833,1837,1841,1849,1853,1857,1861,1869,1873,1877]
def k5GroupPairs_14 : List (ℕ × ℤ) := [(1757,0),(1761,0),(1769,-100),(1773,-6),(1777,-78),(1781,132),(1789,-10),(1793,0),(1797,0),(1801,-70),(1809,0),(1813,-14),(1817,0),(1821,0),(1829,0),(1833,0),(1837,0),(1841,0),(1849,-43),(1853,-12),(1857,0),(1861,-62),(1869,0),(1873,-66),(1877,-82)]

theorem k5GroupActual_14 :
  k5GroupIndex_14.map (fun n:ℕ =>
    (n,GPT6FastE2605.fastE2605Coeff1D n)) =
      k5GroupPairs_14 := by
  simp only [k5GroupIndex_14, k5GroupPairs_14,
    List.map_cons, List.map_nil,
    GPT6Coeff5000.coeff_1757,
    GPT6Coeff5000.coeff_1761,
    GPT6Coeff5000.coeff_1769,
    GPT6Coeff5000.coeff_1773,
    GPT6Coeff5000.coeff_1777,
    GPT6Coeff5000.coeff_1781,
    GPT6Coeff5000.coeff_1789,
    GPT6Coeff5000.coeff_1793,
    GPT6Coeff5000.coeff_1797,
    GPT6Coeff5000.coeff_1801,
    GPT6Coeff5000.coeff_1809,
    GPT6Coeff5000.coeff_1813,
    GPT6Coeff5000.coeff_1817,
    GPT6Coeff5000.coeff_1821,
    GPT6Coeff5000.coeff_1829,
    GPT6Coeff5000.coeff_1833,
    GPT6Coeff5000.coeff_1837,
    GPT6Coeff5000.coeff_1841,
    GPT6Coeff5000.coeff_1849,
    GPT6Coeff5000.coeff_1853,
    GPT6Coeff5000.coeff_1857,
    GPT6Coeff5000.coeff_1861,
    GPT6Coeff5000.coeff_1869,
    GPT6Coeff5000.coeff_1873,
    GPT6Coeff5000.coeff_1877]

#print axioms k5GroupActual_14
end GPT6HardClose
