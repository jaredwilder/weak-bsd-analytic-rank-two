import CoeffDataGroup25K_033
import CoeffDataGroup25K_034
import CoeffDataGroup25K_035
import CoeffDataGroup25K_036
import CoeffDataGroup25K_037
import CoeffDataGroup25K_038
import CoeffDataGroup25K_039
import CoeffDataGroup25K_040
import CoeffDataGroup25K_041
import CoeffDataGroup25K_042
import CoeffDataGroup25K_043
import PairListSemantics
/-! Hierarchical Lean proof: 25K exact coefficient LIST group aggregate
3/4; combines 11 independently kernel-checked coefficient groups
without rerunning expensive CM integer norm-form evaluations. -/
namespace GPT6CoeffCertified25K
set_option maxHeartbeats 100000000
set_option maxRecDepth 100000

def aggIndices_03 : List ℕ :=
    groupIndices_033 ++
    groupIndices_034 ++
    groupIndices_035 ++
    groupIndices_036 ++
    groupIndices_037 ++
    groupIndices_038 ++
    groupIndices_039 ++
    groupIndices_040 ++
    groupIndices_041 ++
    groupIndices_042 ++
    groupIndices_043
def aggPairs_03 : List (ℕ × ℤ) :=
    groupPairs_033 ++
    groupPairs_034 ++
    groupPairs_035 ++
    groupPairs_036 ++
    groupPairs_037 ++
    groupPairs_038 ++
    groupPairs_039 ++
    groupPairs_040 ++
    groupPairs_041 ++
    groupPairs_042 ++
    groupPairs_043
def aggPos_03 : List (ℕ × ℕ) :=
    posPairData_033 ++
    posPairData_034 ++
    posPairData_035 ++
    posPairData_036 ++
    posPairData_037 ++
    posPairData_038 ++
    posPairData_039 ++
    posPairData_040 ++
    posPairData_041 ++
    posPairData_042 ++
    posPairData_043
def aggNeg_03 : List (ℕ × ℕ) :=
    negPairData_033 ++
    negPairData_034 ++
    negPairData_035 ++
    negPairData_036 ++
    negPairData_037 ++
    negPairData_038 ++
    negPairData_039 ++
    negPairData_040 ++
    negPairData_041 ++
    negPairData_042 ++
    negPairData_043

theorem aggMapExact_03 :
    (aggIndices_03.map (fun n => (n,GPT6FastE2605.fastE2605Coeff1D n))) = aggPairs_03 := by
  simp only [aggIndices_03, aggPairs_03, List.map_append,
    groupMatches_033,
    groupMatches_034,
    groupMatches_035,
    groupMatches_036,
    groupMatches_037,
    groupMatches_038,
    groupMatches_039,
    groupMatches_040,
    groupMatches_041,
    groupMatches_042,
    groupMatches_043]

theorem aggPosExact_03 :
    GPT6CoeffTable.positivePairsOf aggPairs_03 = aggPos_03 := by
  simp only [aggPairs_03, aggPos_03, GPT6CoeffTable.positivePairs_append,
    posPairData_valid_033,
    posPairData_valid_034,
    posPairData_valid_035,
    posPairData_valid_036,
    posPairData_valid_037,
    posPairData_valid_038,
    posPairData_valid_039,
    posPairData_valid_040,
    posPairData_valid_041,
    posPairData_valid_042,
    posPairData_valid_043]

theorem aggNegExact_03 :
    GPT6CoeffTable.negativePairsOf aggPairs_03 = aggNeg_03 := by
  simp only [aggPairs_03, aggNeg_03, GPT6CoeffTable.negativePairs_append,
    negPairData_valid_033,
    negPairData_valid_034,
    negPairData_valid_035,
    negPairData_valid_036,
    negPairData_valid_037,
    negPairData_valid_038,
    negPairData_valid_039,
    negPairData_valid_040,
    negPairData_valid_041,
    negPairData_valid_042,
    negPairData_valid_043]

#print axioms aggMapExact_03
#print axioms aggPosExact_03
#print axioms aggNegExact_03
end GPT6CoeffCertified25K
