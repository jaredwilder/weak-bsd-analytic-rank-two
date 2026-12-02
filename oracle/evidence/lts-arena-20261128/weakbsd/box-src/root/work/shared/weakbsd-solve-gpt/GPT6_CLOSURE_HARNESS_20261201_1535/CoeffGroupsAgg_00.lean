import CoeffDataGroup25K_000
import CoeffDataGroup25K_001
import CoeffDataGroup25K_002
import CoeffDataGroup25K_003
import CoeffDataGroup25K_004
import CoeffDataGroup25K_005
import CoeffDataGroup25K_006
import CoeffDataGroup25K_007
import CoeffDataGroup25K_008
import CoeffDataGroup25K_009
import CoeffDataGroup25K_010
import PairListSemantics
/-! Hierarchical Lean proof: 25K exact coefficient LIST group aggregate
0/4; combines 11 independently kernel-checked coefficient groups
without rerunning expensive CM integer norm-form evaluations. -/
namespace GPT6CoeffCertified25K
set_option maxHeartbeats 100000000
set_option maxRecDepth 100000

def aggIndices_00 : List ℕ :=
    groupIndices_000 ++
    groupIndices_001 ++
    groupIndices_002 ++
    groupIndices_003 ++
    groupIndices_004 ++
    groupIndices_005 ++
    groupIndices_006 ++
    groupIndices_007 ++
    groupIndices_008 ++
    groupIndices_009 ++
    groupIndices_010
def aggPairs_00 : List (ℕ × ℤ) :=
    groupPairs_000 ++
    groupPairs_001 ++
    groupPairs_002 ++
    groupPairs_003 ++
    groupPairs_004 ++
    groupPairs_005 ++
    groupPairs_006 ++
    groupPairs_007 ++
    groupPairs_008 ++
    groupPairs_009 ++
    groupPairs_010
def aggPos_00 : List (ℕ × ℕ) :=
    posPairData_000 ++
    posPairData_001 ++
    posPairData_002 ++
    posPairData_003 ++
    posPairData_004 ++
    posPairData_005 ++
    posPairData_006 ++
    posPairData_007 ++
    posPairData_008 ++
    posPairData_009 ++
    posPairData_010
def aggNeg_00 : List (ℕ × ℕ) :=
    negPairData_000 ++
    negPairData_001 ++
    negPairData_002 ++
    negPairData_003 ++
    negPairData_004 ++
    negPairData_005 ++
    negPairData_006 ++
    negPairData_007 ++
    negPairData_008 ++
    negPairData_009 ++
    negPairData_010

theorem aggMapExact_00 :
    (aggIndices_00.map (fun n => (n,GPT6FastE2605.fastE2605Coeff1D n))) = aggPairs_00 := by
  simp only [aggIndices_00, aggPairs_00, List.map_append,
    groupMatches_000,
    groupMatches_001,
    groupMatches_002,
    groupMatches_003,
    groupMatches_004,
    groupMatches_005,
    groupMatches_006,
    groupMatches_007,
    groupMatches_008,
    groupMatches_009,
    groupMatches_010]

theorem aggPosExact_00 :
    GPT6CoeffTable.positivePairsOf aggPairs_00 = aggPos_00 := by
  simp only [aggPairs_00, aggPos_00, GPT6CoeffTable.positivePairs_append,
    posPairData_valid_000,
    posPairData_valid_001,
    posPairData_valid_002,
    posPairData_valid_003,
    posPairData_valid_004,
    posPairData_valid_005,
    posPairData_valid_006,
    posPairData_valid_007,
    posPairData_valid_008,
    posPairData_valid_009,
    posPairData_valid_010]

theorem aggNegExact_00 :
    GPT6CoeffTable.negativePairsOf aggPairs_00 = aggNeg_00 := by
  simp only [aggPairs_00, aggNeg_00, GPT6CoeffTable.negativePairs_append,
    negPairData_valid_000,
    negPairData_valid_001,
    negPairData_valid_002,
    negPairData_valid_003,
    negPairData_valid_004,
    negPairData_valid_005,
    negPairData_valid_006,
    negPairData_valid_007,
    negPairData_valid_008,
    negPairData_valid_009,
    negPairData_valid_010]

#print axioms aggMapExact_00
#print axioms aggPosExact_00
#print axioms aggNegExact_00
end GPT6CoeffCertified25K
