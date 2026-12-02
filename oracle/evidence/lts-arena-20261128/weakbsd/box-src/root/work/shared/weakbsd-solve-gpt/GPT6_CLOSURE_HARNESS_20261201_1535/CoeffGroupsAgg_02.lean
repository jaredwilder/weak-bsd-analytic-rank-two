import CoeffDataGroup25K_022
import CoeffDataGroup25K_023
import CoeffDataGroup25K_024
import CoeffDataGroup25K_025
import CoeffDataGroup25K_026
import CoeffDataGroup25K_027
import CoeffDataGroup25K_028
import CoeffDataGroup25K_029
import CoeffDataGroup25K_030
import CoeffDataGroup25K_031
import CoeffDataGroup25K_032
import PairListSemantics
/-! Hierarchical Lean proof: 25K exact coefficient LIST group aggregate
2/4; combines 11 independently kernel-checked coefficient groups
without rerunning expensive CM integer norm-form evaluations. -/
namespace GPT6CoeffCertified25K
set_option maxHeartbeats 100000000
set_option maxRecDepth 100000

def aggIndices_02 : List ℕ :=
    groupIndices_022 ++
    groupIndices_023 ++
    groupIndices_024 ++
    groupIndices_025 ++
    groupIndices_026 ++
    groupIndices_027 ++
    groupIndices_028 ++
    groupIndices_029 ++
    groupIndices_030 ++
    groupIndices_031 ++
    groupIndices_032
def aggPairs_02 : List (ℕ × ℤ) :=
    groupPairs_022 ++
    groupPairs_023 ++
    groupPairs_024 ++
    groupPairs_025 ++
    groupPairs_026 ++
    groupPairs_027 ++
    groupPairs_028 ++
    groupPairs_029 ++
    groupPairs_030 ++
    groupPairs_031 ++
    groupPairs_032
def aggPos_02 : List (ℕ × ℕ) :=
    posPairData_022 ++
    posPairData_023 ++
    posPairData_024 ++
    posPairData_025 ++
    posPairData_026 ++
    posPairData_027 ++
    posPairData_028 ++
    posPairData_029 ++
    posPairData_030 ++
    posPairData_031 ++
    posPairData_032
def aggNeg_02 : List (ℕ × ℕ) :=
    negPairData_022 ++
    negPairData_023 ++
    negPairData_024 ++
    negPairData_025 ++
    negPairData_026 ++
    negPairData_027 ++
    negPairData_028 ++
    negPairData_029 ++
    negPairData_030 ++
    negPairData_031 ++
    negPairData_032

theorem aggMapExact_02 :
    (aggIndices_02.map (fun n => (n,GPT6FastE2605.fastE2605Coeff1D n))) = aggPairs_02 := by
  simp only [aggIndices_02, aggPairs_02, List.map_append,
    groupMatches_022,
    groupMatches_023,
    groupMatches_024,
    groupMatches_025,
    groupMatches_026,
    groupMatches_027,
    groupMatches_028,
    groupMatches_029,
    groupMatches_030,
    groupMatches_031,
    groupMatches_032]

theorem aggPosExact_02 :
    GPT6CoeffTable.positivePairsOf aggPairs_02 = aggPos_02 := by
  simp only [aggPairs_02, aggPos_02, GPT6CoeffTable.positivePairs_append,
    posPairData_valid_022,
    posPairData_valid_023,
    posPairData_valid_024,
    posPairData_valid_025,
    posPairData_valid_026,
    posPairData_valid_027,
    posPairData_valid_028,
    posPairData_valid_029,
    posPairData_valid_030,
    posPairData_valid_031,
    posPairData_valid_032]

theorem aggNegExact_02 :
    GPT6CoeffTable.negativePairsOf aggPairs_02 = aggNeg_02 := by
  simp only [aggPairs_02, aggNeg_02, GPT6CoeffTable.negativePairs_append,
    negPairData_valid_022,
    negPairData_valid_023,
    negPairData_valid_024,
    negPairData_valid_025,
    negPairData_valid_026,
    negPairData_valid_027,
    negPairData_valid_028,
    negPairData_valid_029,
    negPairData_valid_030,
    negPairData_valid_031,
    negPairData_valid_032]

#print axioms aggMapExact_02
#print axioms aggPosExact_02
#print axioms aggNegExact_02
end GPT6CoeffCertified25K
