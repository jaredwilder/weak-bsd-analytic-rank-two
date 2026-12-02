import CoeffDataGroup25K_011
import CoeffDataGroup25K_012
import CoeffDataGroup25K_013
import CoeffDataGroup25K_014
import CoeffDataGroup25K_015
import CoeffDataGroup25K_016
import CoeffDataGroup25K_017
import CoeffDataGroup25K_018
import CoeffDataGroup25K_019
import CoeffDataGroup25K_020
import CoeffDataGroup25K_021
import PairListSemantics
/-! Hierarchical Lean proof: 25K exact coefficient LIST group aggregate
1/4; combines 11 independently kernel-checked coefficient groups
without rerunning expensive CM integer norm-form evaluations. -/
namespace GPT6CoeffCertified25K
set_option maxHeartbeats 100000000
set_option maxRecDepth 100000

def aggIndices_01 : List ℕ :=
    groupIndices_011 ++
    groupIndices_012 ++
    groupIndices_013 ++
    groupIndices_014 ++
    groupIndices_015 ++
    groupIndices_016 ++
    groupIndices_017 ++
    groupIndices_018 ++
    groupIndices_019 ++
    groupIndices_020 ++
    groupIndices_021
def aggPairs_01 : List (ℕ × ℤ) :=
    groupPairs_011 ++
    groupPairs_012 ++
    groupPairs_013 ++
    groupPairs_014 ++
    groupPairs_015 ++
    groupPairs_016 ++
    groupPairs_017 ++
    groupPairs_018 ++
    groupPairs_019 ++
    groupPairs_020 ++
    groupPairs_021
def aggPos_01 : List (ℕ × ℕ) :=
    posPairData_011 ++
    posPairData_012 ++
    posPairData_013 ++
    posPairData_014 ++
    posPairData_015 ++
    posPairData_016 ++
    posPairData_017 ++
    posPairData_018 ++
    posPairData_019 ++
    posPairData_020 ++
    posPairData_021
def aggNeg_01 : List (ℕ × ℕ) :=
    negPairData_011 ++
    negPairData_012 ++
    negPairData_013 ++
    negPairData_014 ++
    negPairData_015 ++
    negPairData_016 ++
    negPairData_017 ++
    negPairData_018 ++
    negPairData_019 ++
    negPairData_020 ++
    negPairData_021

theorem aggMapExact_01 :
    (aggIndices_01.map (fun n => (n,GPT6FastE2605.fastE2605Coeff1D n))) = aggPairs_01 := by
  simp only [aggIndices_01, aggPairs_01, List.map_append,
    groupMatches_011,
    groupMatches_012,
    groupMatches_013,
    groupMatches_014,
    groupMatches_015,
    groupMatches_016,
    groupMatches_017,
    groupMatches_018,
    groupMatches_019,
    groupMatches_020,
    groupMatches_021]

theorem aggPosExact_01 :
    GPT6CoeffTable.positivePairsOf aggPairs_01 = aggPos_01 := by
  simp only [aggPairs_01, aggPos_01, GPT6CoeffTable.positivePairs_append,
    posPairData_valid_011,
    posPairData_valid_012,
    posPairData_valid_013,
    posPairData_valid_014,
    posPairData_valid_015,
    posPairData_valid_016,
    posPairData_valid_017,
    posPairData_valid_018,
    posPairData_valid_019,
    posPairData_valid_020,
    posPairData_valid_021]

theorem aggNegExact_01 :
    GPT6CoeffTable.negativePairsOf aggPairs_01 = aggNeg_01 := by
  simp only [aggPairs_01, aggNeg_01, GPT6CoeffTable.negativePairs_append,
    negPairData_valid_011,
    negPairData_valid_012,
    negPairData_valid_013,
    negPairData_valid_014,
    negPairData_valid_015,
    negPairData_valid_016,
    negPairData_valid_017,
    negPairData_valid_018,
    negPairData_valid_019,
    negPairData_valid_020,
    negPairData_valid_021]

#print axioms aggMapExact_01
#print axioms aggPosExact_01
#print axioms aggNegExact_01
end GPT6CoeffCertified25K
