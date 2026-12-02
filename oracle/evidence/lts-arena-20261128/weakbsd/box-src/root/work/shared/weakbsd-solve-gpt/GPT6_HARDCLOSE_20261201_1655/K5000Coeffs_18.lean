import Coeff5000Shard_012
import Coeff5000Shard_013
/-! K5000 kernel assembly group 18: exactly 25
previously kernel-verified actual CM coefficient theorems, not
untrusted data, no recomputation of integer sqrt lattice. -/
namespace GPT6HardClose
set_option maxHeartbeats 100000000
set_option maxRecDepth 100000

def k5GroupIndex_18 : List ℕ := [2257,2261,2269,2273,2277,2281,2289,2293,2297,2301,2309,2313,2317,2321,2329,2333,2337,2341,2349,2353,2357,2361,2369,2373,2377]
def k5GroupPairs_18 : List (ℕ × ℤ) := [(2257,20),(2261,0),(2269,-74),(2273,94),(2277,0),(2281,90),(2289,0),(2293,46),(2297,-38),(2301,0),(2309,94),(2313,-6),(2317,0),(2321,0),(2329,-44),(2333,86),(2337,0),(2341,-30),(2349,-90),(2353,-108),(2357,82),(2361,0),(2369,0),(2373,0),(2377,-42)]

theorem k5GroupActual_18 :
  k5GroupIndex_18.map (fun n:ℕ =>
    (n,GPT6FastE2605.fastE2605Coeff1D n)) =
      k5GroupPairs_18 := by
  simp only [k5GroupIndex_18, k5GroupPairs_18,
    List.map_cons, List.map_nil,
    GPT6Coeff5000.coeff_2257,
    GPT6Coeff5000.coeff_2261,
    GPT6Coeff5000.coeff_2269,
    GPT6Coeff5000.coeff_2273,
    GPT6Coeff5000.coeff_2277,
    GPT6Coeff5000.coeff_2281,
    GPT6Coeff5000.coeff_2289,
    GPT6Coeff5000.coeff_2293,
    GPT6Coeff5000.coeff_2297,
    GPT6Coeff5000.coeff_2301,
    GPT6Coeff5000.coeff_2309,
    GPT6Coeff5000.coeff_2313,
    GPT6Coeff5000.coeff_2317,
    GPT6Coeff5000.coeff_2321,
    GPT6Coeff5000.coeff_2329,
    GPT6Coeff5000.coeff_2333,
    GPT6Coeff5000.coeff_2337,
    GPT6Coeff5000.coeff_2341,
    GPT6Coeff5000.coeff_2349,
    GPT6Coeff5000.coeff_2353,
    GPT6Coeff5000.coeff_2357,
    GPT6Coeff5000.coeff_2361,
    GPT6Coeff5000.coeff_2369,
    GPT6Coeff5000.coeff_2373,
    GPT6Coeff5000.coeff_2377]

#print axioms k5GroupActual_18
end GPT6HardClose
