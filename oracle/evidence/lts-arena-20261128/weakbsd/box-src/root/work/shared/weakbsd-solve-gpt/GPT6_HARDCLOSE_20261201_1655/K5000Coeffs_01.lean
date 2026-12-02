import Coeff1000Shard_001
import Coeff1000Shard_002
import Coeff1000Shard_003
/-! K5000 kernel assembly group 01: exactly 25
previously kernel-verified actual CM coefficient theorems, not
untrusted data, no recomputation of integer sqrt lattice. -/
namespace GPT6HardClose
set_option maxHeartbeats 100000000
set_option maxRecDepth 100000

def k5GroupIndex_01 : List ℕ := [129,133,137,141,149,153,157,161,169,173,177,181,189,193,197,201,209,213,217,221,229,233,237,241,249]
def k5GroupPairs_01 : List (ℕ × ℤ) := [(129,0),(133,0),(137,-22),(141,0),(149,-14),(153,-6),(157,22),(161,0),(169,23),(173,-26),(177,0),(181,18),(189,0),(193,-14),(197,2),(201,0),(209,0),(213,0),(217,0),(221,-12),(229,-30),(233,-26),(237,0),(241,30),(249,0)]

theorem k5GroupActual_01 :
  k5GroupIndex_01.map (fun n:ℕ =>
    (n,GPT6FastE2605.fastE2605Coeff1D n)) =
      k5GroupPairs_01 := by
  simp only [k5GroupIndex_01, k5GroupPairs_01,
    List.map_cons, List.map_nil,
    GPT6Coeff1000.coeff_129,
    GPT6Coeff1000.coeff_133,
    GPT6Coeff1000.coeff_137,
    GPT6Coeff1000.coeff_141,
    GPT6Coeff1000.coeff_149,
    GPT6Coeff1000.coeff_153,
    GPT6Coeff1000.coeff_157,
    GPT6Coeff1000.coeff_161,
    GPT6Coeff1000.coeff_169,
    GPT6Coeff1000.coeff_173,
    GPT6Coeff1000.coeff_177,
    GPT6Coeff1000.coeff_181,
    GPT6Coeff1000.coeff_189,
    GPT6Coeff1000.coeff_193,
    GPT6Coeff1000.coeff_197,
    GPT6Coeff1000.coeff_201,
    GPT6Coeff1000.coeff_209,
    GPT6Coeff1000.coeff_213,
    GPT6Coeff1000.coeff_217,
    GPT6Coeff1000.coeff_221,
    GPT6Coeff1000.coeff_229,
    GPT6Coeff1000.coeff_233,
    GPT6Coeff1000.coeff_237,
    GPT6Coeff1000.coeff_241,
    GPT6Coeff1000.coeff_249]

#print axioms k5GroupActual_01
end GPT6HardClose
