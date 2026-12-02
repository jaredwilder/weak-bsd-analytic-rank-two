import Coeff1000Shard_000
import Coeff1000Shard_001
import FinitePolynomialListBridge
/-! Compare a finite LIST of 32 true kernel-checked original coefficients
against an untrusted integer witness without redoing the expensive
one-dimensional Gaussian arithmetic (all coeff lemmas are imported). -/
namespace GPT6CoeffTable
set_option maxHeartbeats 10000000
def demoIndices : List ℕ := [1,9,13,17,21,29,33,37,41,49,53,57,61,69,73,77,81,89,93,97,101,109,113,117,121,129,133,137,141,149,153,157]
def demoPairs : List (ℕ × ℤ) := [(1,1),(9,-3),(13,-6),(17,2),(21,0),(29,-10),(33,0),(37,2),(41,-10),(49,-7),(53,-14),(57,0),(61,10),(69,0),(73,-6),(77,0),(81,9),(89,-10),(93,0),(97,-18),(101,-2),(109,-6),(113,14),(117,18),(121,-11),(129,0),(133,0),(137,-22),(141,0),(149,-14),(153,-6),(157,22)]

theorem demoPairs_exact :
   (demoIndices.map (fun n => (n,GPT6FastE2605.fastE2605Coeff1D n))) = demoPairs := by
  simp only [demoIndices, demoPairs, List.map_cons, List.map_nil,
    GPT6Coeff1000.coeff_1,
    GPT6Coeff1000.coeff_9,
    GPT6Coeff1000.coeff_13,
    GPT6Coeff1000.coeff_17,
    GPT6Coeff1000.coeff_21,
    GPT6Coeff1000.coeff_29,
    GPT6Coeff1000.coeff_33,
    GPT6Coeff1000.coeff_37,
    GPT6Coeff1000.coeff_41,
    GPT6Coeff1000.coeff_49,
    GPT6Coeff1000.coeff_53,
    GPT6Coeff1000.coeff_57,
    GPT6Coeff1000.coeff_61,
    GPT6Coeff1000.coeff_69,
    GPT6Coeff1000.coeff_73,
    GPT6Coeff1000.coeff_77,
    GPT6Coeff1000.coeff_81,
    GPT6Coeff1000.coeff_89,
    GPT6Coeff1000.coeff_93,
    GPT6Coeff1000.coeff_97,
    GPT6Coeff1000.coeff_101,
    GPT6Coeff1000.coeff_109,
    GPT6Coeff1000.coeff_113,
    GPT6Coeff1000.coeff_117,
    GPT6Coeff1000.coeff_121,
    GPT6Coeff1000.coeff_129,
    GPT6Coeff1000.coeff_133,
    GPT6Coeff1000.coeff_137,
    GPT6Coeff1000.coeff_141,
    GPT6Coeff1000.coeff_149,
    GPT6Coeff1000.coeff_153,
    GPT6Coeff1000.coeff_157]
#print axioms demoPairs_exact
end GPT6CoeffTable
