import Coeff5000Shard_011
import Coeff5000Shard_012
/-! K5000 kernel assembly group 17: exactly 25
previously kernel-verified actual CM coefficient theorems, not
untrusted data, no recomputation of integer sqrt lattice. -/
namespace GPT6HardClose
set_option maxHeartbeats 100000000
set_option maxRecDepth 100000

def k5GroupIndex_17 : List ℕ := [2133,2137,2141,2149,2153,2157,2161,2169,2173,2177,2181,2189,2193,2197,2201,2209,2213,2217,2221,2229,2233,2237,2241,2249,2253]
def k5GroupPairs_17 : List (ℕ × ℤ) := [(2133,0),(2137,-58),(2141,-10),(2149,0),(2153,-74),(2157,0),(2161,30),(2169,-90),(2173,140),(2177,0),(2181,0),(2189,0),(2193,0),(2197,-60),(2201,0),(2209,-47),(2213,-94),(2217,0),(2221,90),(2229,0),(2233,0),(2237,22),(2241,0),(2249,156),(2253,0)]

theorem k5GroupActual_17 :
  k5GroupIndex_17.map (fun n:ℕ =>
    (n,GPT6FastE2605.fastE2605Coeff1D n)) =
      k5GroupPairs_17 := by
  simp only [k5GroupIndex_17, k5GroupPairs_17,
    List.map_cons, List.map_nil,
    GPT6Coeff5000.coeff_2133,
    GPT6Coeff5000.coeff_2137,
    GPT6Coeff5000.coeff_2141,
    GPT6Coeff5000.coeff_2149,
    GPT6Coeff5000.coeff_2153,
    GPT6Coeff5000.coeff_2157,
    GPT6Coeff5000.coeff_2161,
    GPT6Coeff5000.coeff_2169,
    GPT6Coeff5000.coeff_2173,
    GPT6Coeff5000.coeff_2177,
    GPT6Coeff5000.coeff_2181,
    GPT6Coeff5000.coeff_2189,
    GPT6Coeff5000.coeff_2193,
    GPT6Coeff5000.coeff_2197,
    GPT6Coeff5000.coeff_2201,
    GPT6Coeff5000.coeff_2209,
    GPT6Coeff5000.coeff_2213,
    GPT6Coeff5000.coeff_2217,
    GPT6Coeff5000.coeff_2221,
    GPT6Coeff5000.coeff_2229,
    GPT6Coeff5000.coeff_2233,
    GPT6Coeff5000.coeff_2237,
    GPT6Coeff5000.coeff_2241,
    GPT6Coeff5000.coeff_2249,
    GPT6Coeff5000.coeff_2253]

#print axioms k5GroupActual_17
end GPT6HardClose
