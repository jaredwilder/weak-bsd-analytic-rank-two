import Coeff5000Shard_010
import Coeff5000Shard_011
/-! K5000 kernel assembly group 16: exactly 25
previously kernel-verified actual CM coefficient theorems, not
untrusted data, no recomputation of integer sqrt lattice. -/
namespace GPT6HardClose
set_option maxHeartbeats 100000000
set_option maxRecDepth 100000

def k5GroupIndex_16 : List ℕ := [2009,2013,2017,2021,2029,2033,2037,2041,2049,2053,2057,2061,2069,2073,2077,2081,2089,2093,2097,2101,2109,2113,2117,2121,2129]
def k5GroupPairs_16 : List (ℕ × ℤ) := [(2009,70),(2013,0),(2017,18),(2021,0),(2029,-90),(2033,0),(2037,0),(2041,-132),(2049,0),(2053,34),(2057,-22),(2061,90),(2069,50),(2073,0),(2077,0),(2081,-82),(2089,90),(2093,0),(2097,78),(2101,0),(2109,0),(2113,-66),(2117,60),(2121,0),(2129,-46)]

theorem k5GroupActual_16 :
  k5GroupIndex_16.map (fun n:ℕ =>
    (n,GPT6FastE2605.fastE2605Coeff1D n)) =
      k5GroupPairs_16 := by
  simp only [k5GroupIndex_16, k5GroupPairs_16,
    List.map_cons, List.map_nil,
    GPT6Coeff5000.coeff_2009,
    GPT6Coeff5000.coeff_2013,
    GPT6Coeff5000.coeff_2017,
    GPT6Coeff5000.coeff_2021,
    GPT6Coeff5000.coeff_2029,
    GPT6Coeff5000.coeff_2033,
    GPT6Coeff5000.coeff_2037,
    GPT6Coeff5000.coeff_2041,
    GPT6Coeff5000.coeff_2049,
    GPT6Coeff5000.coeff_2053,
    GPT6Coeff5000.coeff_2057,
    GPT6Coeff5000.coeff_2061,
    GPT6Coeff5000.coeff_2069,
    GPT6Coeff5000.coeff_2073,
    GPT6Coeff5000.coeff_2077,
    GPT6Coeff5000.coeff_2081,
    GPT6Coeff5000.coeff_2089,
    GPT6Coeff5000.coeff_2093,
    GPT6Coeff5000.coeff_2097,
    GPT6Coeff5000.coeff_2101,
    GPT6Coeff5000.coeff_2109,
    GPT6Coeff5000.coeff_2113,
    GPT6Coeff5000.coeff_2117,
    GPT6Coeff5000.coeff_2121,
    GPT6Coeff5000.coeff_2129]

#print axioms k5GroupActual_16
end GPT6HardClose
