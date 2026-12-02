import K5000Agg_00
import K5000Agg_01
import K5000Agg_02
import K5000Agg_03
import K5000HornerData
import PairListSemantics
import Mathlib
/-! Fast top-level COMPLETE 998-value true Gaussian CM signed Fourier
table. All value lemmas consumed from 53 already-kernel checked peer
source modules, grouped 25x,10x,4x. No data axiom or native_decide. -/
namespace GPT6HardClose
open GPT6CoeffTable
set_option maxHeartbeats 1000000000
set_option maxRecDepth 100000

def k5AllIndices : List ℕ := k5AggIndex_00 ++
  k5AggIndex_01 ++
  k5AggIndex_02 ++
  k5AggIndex_03
def k5AllPairs : List (ℕ × ℤ) := k5AggPairs_00 ++
  k5AggPairs_01 ++
  k5AggPairs_02 ++
  k5AggPairs_03

theorem k5AllActualCoefficients :
    k5AllIndices.map (fun n:ℕ =>
      (n,GPT6FastE2605.fastE2605Coeff1D n)) = k5AllPairs := by
  simp only [k5AllIndices,k5AllPairs,List.map_append,
    k5AggActual_00,k5AggActual_01,k5AggActual_02,k5AggActual_03]

theorem k5AllIndicesLength : k5AllIndices.length = 998 := by decide
theorem k5AllIndicesNoDup : k5AllIndices.Nodup := by
  have hidx : k5AllIndices =
      (List.range 5001).filter
        (fun n => 1 ≤ n ∧ n % 4 = 1 ∧ ¬5 ∣ n ∧ ¬521 ∣ n) := by decide
  rw [hidx]
  exact List.Nodup.filter _ List.nodup_range

theorem k5AllPositiveMatchesHorner :
    GPT6CoeffTable.positivePairsOf k5AllPairs = k5PosPairs := by
  simp only [k5AllPairs, GPT6CoeffTable.positivePairs_append,
    k5AggPosExact_00,k5AggPosExact_01,k5AggPosExact_02,k5AggPosExact_03]
  decide

theorem k5AllNegativeMatchesHorner :
    GPT6CoeffTable.negativePairsOf k5AllPairs = k5NegPairs := by
  simp only [k5AllPairs, GPT6CoeffTable.negativePairs_append,
    k5AggNegExact_00,k5AggNegExact_01,k5AggNegExact_02,k5AggNegExact_03]
  decide

#print axioms k5AllActualCoefficients
#print axioms k5AllIndicesNoDup
#print axioms k5AllPositiveMatchesHorner
#print axioms k5AllNegativeMatchesHorner
end GPT6HardClose
