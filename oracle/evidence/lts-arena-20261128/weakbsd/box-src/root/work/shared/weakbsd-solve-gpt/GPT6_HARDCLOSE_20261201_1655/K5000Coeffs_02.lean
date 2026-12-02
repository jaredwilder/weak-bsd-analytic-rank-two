import Coeff1000Shard_003
import Coeff1000Shard_004
/-! K5000 kernel assembly group 02: exactly 25
previously kernel-verified actual CM coefficient theorems, not
untrusted data, no recomputation of integer sqrt lattice. -/
namespace GPT6HardClose
set_option maxHeartbeats 100000000
set_option maxRecDepth 100000

def k5GroupIndex_02 : List ℕ := [253,257,261,269,273,277,281,289,293,297,301,309,313,317,321,329,333,337,341,349,353,357,361,369,373]
def k5GroupPairs_02 : List (ℕ × ℤ) := [(253,0),(257,2),(261,30),(269,26),(273,0),(277,-18),(281,-10),(289,-13),(293,34),(297,0),(301,0),(309,0),(313,-26),(317,-22),(321,0),(329,0),(333,-6),(337,18),(341,0),(349,10),(353,-34),(357,0),(361,-19),(369,30),(373,-14)]

theorem k5GroupActual_02 :
  k5GroupIndex_02.map (fun n:ℕ =>
    (n,GPT6FastE2605.fastE2605Coeff1D n)) =
      k5GroupPairs_02 := by
  simp only [k5GroupIndex_02, k5GroupPairs_02,
    List.map_cons, List.map_nil,
    GPT6Coeff1000.coeff_253,
    GPT6Coeff1000.coeff_257,
    GPT6Coeff1000.coeff_261,
    GPT6Coeff1000.coeff_269,
    GPT6Coeff1000.coeff_273,
    GPT6Coeff1000.coeff_277,
    GPT6Coeff1000.coeff_281,
    GPT6Coeff1000.coeff_289,
    GPT6Coeff1000.coeff_293,
    GPT6Coeff1000.coeff_297,
    GPT6Coeff1000.coeff_301,
    GPT6Coeff1000.coeff_309,
    GPT6Coeff1000.coeff_313,
    GPT6Coeff1000.coeff_317,
    GPT6Coeff1000.coeff_321,
    GPT6Coeff1000.coeff_329,
    GPT6Coeff1000.coeff_333,
    GPT6Coeff1000.coeff_337,
    GPT6Coeff1000.coeff_341,
    GPT6Coeff1000.coeff_349,
    GPT6Coeff1000.coeff_353,
    GPT6Coeff1000.coeff_357,
    GPT6Coeff1000.coeff_361,
    GPT6Coeff1000.coeff_369,
    GPT6Coeff1000.coeff_373]

#print axioms k5GroupActual_02
end GPT6HardClose
