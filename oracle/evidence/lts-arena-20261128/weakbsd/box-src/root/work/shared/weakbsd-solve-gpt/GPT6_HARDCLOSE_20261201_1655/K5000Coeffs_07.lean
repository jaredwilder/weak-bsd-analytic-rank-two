import Coeff1000Shard_010
import Coeff1000Shard_011
import Coeff1000Shard_012
import Coeff5000Shard_000
/-! K5000 kernel assembly group 07: exactly 25
previously kernel-verified actual CM coefficient theorems, not
untrusted data, no recomputation of integer sqrt lattice. -/
namespace GPT6HardClose
set_option maxHeartbeats 100000000
set_option maxRecDepth 100000

def k5GroupIndex_07 : List ℕ := [881,889,893,897,901,909,913,917,921,929,933,937,941,949,953,957,961,969,973,977,981,989,993,997,1001]
def k5GroupPairs_07 : List (ℕ × ℤ) := [(881,50),(889,0),(893,0),(897,0),(901,-28),(909,6),(913,0),(917,0),(921,0),(929,-46),(933,0),(937,38),(941,-58),(949,36),(953,26),(957,0),(961,-31),(969,0),(973,0),(977,62),(981,18),(989,0),(993,0),(997,-62),(1001,0)]

theorem k5GroupActual_07 :
  k5GroupIndex_07.map (fun n:ℕ =>
    (n,GPT6FastE2605.fastE2605Coeff1D n)) =
      k5GroupPairs_07 := by
  simp only [k5GroupIndex_07, k5GroupPairs_07,
    List.map_cons, List.map_nil,
    GPT6Coeff1000.coeff_881,
    GPT6Coeff1000.coeff_889,
    GPT6Coeff1000.coeff_893,
    GPT6Coeff1000.coeff_897,
    GPT6Coeff1000.coeff_901,
    GPT6Coeff1000.coeff_909,
    GPT6Coeff1000.coeff_913,
    GPT6Coeff1000.coeff_917,
    GPT6Coeff1000.coeff_921,
    GPT6Coeff1000.coeff_929,
    GPT6Coeff1000.coeff_933,
    GPT6Coeff1000.coeff_937,
    GPT6Coeff1000.coeff_941,
    GPT6Coeff1000.coeff_949,
    GPT6Coeff1000.coeff_953,
    GPT6Coeff1000.coeff_957,
    GPT6Coeff1000.coeff_961,
    GPT6Coeff1000.coeff_969,
    GPT6Coeff1000.coeff_973,
    GPT6Coeff1000.coeff_977,
    GPT6Coeff1000.coeff_981,
    GPT6Coeff1000.coeff_989,
    GPT6Coeff1000.coeff_993,
    GPT6Coeff1000.coeff_997,
    GPT6Coeff5000.coeff_1001]

#print axioms k5GroupActual_07
end GPT6HardClose
