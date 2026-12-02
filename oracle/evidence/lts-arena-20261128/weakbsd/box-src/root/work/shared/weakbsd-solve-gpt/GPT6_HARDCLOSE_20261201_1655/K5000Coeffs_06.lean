import Coeff1000Shard_009
import Coeff1000Shard_010
/-! K5000 kernel assembly group 06: exactly 25
previously kernel-verified actual CM coefficient theorems, not
untrusted data, no recomputation of integer sqrt lattice. -/
namespace GPT6HardClose
set_option maxHeartbeats 100000000
set_option maxRecDepth 100000

def k5GroupIndex_06 : List ℕ := [757,761,769,773,777,781,789,793,797,801,809,813,817,821,829,833,837,841,849,853,857,861,869,873,877]
def k5GroupPairs_06 : List (ℕ × ℤ) := [(757,18),(761,38),(769,50),(773,-34),(777,0),(781,0),(789,0),(793,-60),(797,-22),(801,30),(809,10),(813,0),(817,0),(821,50),(829,-54),(833,-14),(837,0),(841,71),(849,0),(853,-46),(857,-58),(861,0),(869,0),(873,54),(877,-58)]

theorem k5GroupActual_06 :
  k5GroupIndex_06.map (fun n:ℕ =>
    (n,GPT6FastE2605.fastE2605Coeff1D n)) =
      k5GroupPairs_06 := by
  simp only [k5GroupIndex_06, k5GroupPairs_06,
    List.map_cons, List.map_nil,
    GPT6Coeff1000.coeff_757,
    GPT6Coeff1000.coeff_761,
    GPT6Coeff1000.coeff_769,
    GPT6Coeff1000.coeff_773,
    GPT6Coeff1000.coeff_777,
    GPT6Coeff1000.coeff_781,
    GPT6Coeff1000.coeff_789,
    GPT6Coeff1000.coeff_793,
    GPT6Coeff1000.coeff_797,
    GPT6Coeff1000.coeff_801,
    GPT6Coeff1000.coeff_809,
    GPT6Coeff1000.coeff_813,
    GPT6Coeff1000.coeff_817,
    GPT6Coeff1000.coeff_821,
    GPT6Coeff1000.coeff_829,
    GPT6Coeff1000.coeff_833,
    GPT6Coeff1000.coeff_837,
    GPT6Coeff1000.coeff_841,
    GPT6Coeff1000.coeff_849,
    GPT6Coeff1000.coeff_853,
    GPT6Coeff1000.coeff_857,
    GPT6Coeff1000.coeff_861,
    GPT6Coeff1000.coeff_869,
    GPT6Coeff1000.coeff_873,
    GPT6Coeff1000.coeff_877]

#print axioms k5GroupActual_06
end GPT6HardClose
