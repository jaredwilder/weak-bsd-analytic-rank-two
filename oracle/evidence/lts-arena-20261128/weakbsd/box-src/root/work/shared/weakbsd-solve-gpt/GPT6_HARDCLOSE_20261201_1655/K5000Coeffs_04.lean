import Coeff1000Shard_006
import Coeff1000Shard_007
/-! K5000 kernel assembly group 04: exactly 25
previously kernel-verified actual CM coefficient theorems, not
untrusted data, no recomputation of integer sqrt lattice. -/
namespace GPT6HardClose
set_option maxHeartbeats 100000000
set_option maxRecDepth 100000

def k5GroupIndex_04 : List ℕ := [501,509,513,517,529,533,537,541,549,553,557,561,569,573,577,581,589,593,597,601,609,613,617,621,629]
def k5GroupPairs_04 : List (ℕ × ℤ) := [(501,0),(509,10),(513,0),(517,0),(529,-23),(533,60),(537,0),(541,-42),(549,-30),(553,0),(557,-38),(561,0),(569,-26),(573,0),(577,2),(581,0),(589,0),(593,46),(597,0),(601,10),(609,0),(613,-34),(617,-38),(621,0),(629,4)]

theorem k5GroupActual_04 :
  k5GroupIndex_04.map (fun n:ℕ =>
    (n,GPT6FastE2605.fastE2605Coeff1D n)) =
      k5GroupPairs_04 := by
  simp only [k5GroupIndex_04, k5GroupPairs_04,
    List.map_cons, List.map_nil,
    GPT6Coeff1000.coeff_501,
    GPT6Coeff1000.coeff_509,
    GPT6Coeff1000.coeff_513,
    GPT6Coeff1000.coeff_517,
    GPT6Coeff1000.coeff_529,
    GPT6Coeff1000.coeff_533,
    GPT6Coeff1000.coeff_537,
    GPT6Coeff1000.coeff_541,
    GPT6Coeff1000.coeff_549,
    GPT6Coeff1000.coeff_553,
    GPT6Coeff1000.coeff_557,
    GPT6Coeff1000.coeff_561,
    GPT6Coeff1000.coeff_569,
    GPT6Coeff1000.coeff_573,
    GPT6Coeff1000.coeff_577,
    GPT6Coeff1000.coeff_581,
    GPT6Coeff1000.coeff_589,
    GPT6Coeff1000.coeff_593,
    GPT6Coeff1000.coeff_597,
    GPT6Coeff1000.coeff_601,
    GPT6Coeff1000.coeff_609,
    GPT6Coeff1000.coeff_613,
    GPT6Coeff1000.coeff_617,
    GPT6Coeff1000.coeff_621,
    GPT6Coeff1000.coeff_629]

#print axioms k5GroupActual_04
end GPT6HardClose
