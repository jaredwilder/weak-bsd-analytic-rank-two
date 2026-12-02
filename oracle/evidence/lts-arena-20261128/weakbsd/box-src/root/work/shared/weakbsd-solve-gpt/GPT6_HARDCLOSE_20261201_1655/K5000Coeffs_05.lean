import Coeff1000Shard_007
import Coeff1000Shard_008
import Coeff1000Shard_009
/-! K5000 kernel assembly group 05: exactly 25
previously kernel-verified actual CM coefficient theorems, not
untrusted data, no recomputation of integer sqrt lattice. -/
namespace GPT6HardClose
set_option maxHeartbeats 100000000
set_option maxRecDepth 100000

def k5GroupIndex_05 : List ℕ := [633,637,641,649,653,657,661,669,673,677,681,689,693,697,701,709,713,717,721,729,733,737,741,749,753]
def k5GroupPairs_05 : List (ℕ × ℤ) := [(633,0),(637,42),(641,-50),(649,0),(653,-26),(657,18),(661,50),(669,0),(673,-46),(677,-2),(681,0),(689,84),(693,0),(697,-20),(701,-10),(709,30),(713,0),(717,0),(721,0),(729,-27),(733,-54),(737,0),(741,0),(749,0),(753,0)]

theorem k5GroupActual_05 :
  k5GroupIndex_05.map (fun n:ℕ =>
    (n,GPT6FastE2605.fastE2605Coeff1D n)) =
      k5GroupPairs_05 := by
  simp only [k5GroupIndex_05, k5GroupPairs_05,
    List.map_cons, List.map_nil,
    GPT6Coeff1000.coeff_633,
    GPT6Coeff1000.coeff_637,
    GPT6Coeff1000.coeff_641,
    GPT6Coeff1000.coeff_649,
    GPT6Coeff1000.coeff_653,
    GPT6Coeff1000.coeff_657,
    GPT6Coeff1000.coeff_661,
    GPT6Coeff1000.coeff_669,
    GPT6Coeff1000.coeff_673,
    GPT6Coeff1000.coeff_677,
    GPT6Coeff1000.coeff_681,
    GPT6Coeff1000.coeff_689,
    GPT6Coeff1000.coeff_693,
    GPT6Coeff1000.coeff_697,
    GPT6Coeff1000.coeff_701,
    GPT6Coeff1000.coeff_709,
    GPT6Coeff1000.coeff_713,
    GPT6Coeff1000.coeff_717,
    GPT6Coeff1000.coeff_721,
    GPT6Coeff1000.coeff_729,
    GPT6Coeff1000.coeff_733,
    GPT6Coeff1000.coeff_737,
    GPT6Coeff1000.coeff_741,
    GPT6Coeff1000.coeff_749,
    GPT6Coeff1000.coeff_753]

#print axioms k5GroupActual_05
end GPT6HardClose
