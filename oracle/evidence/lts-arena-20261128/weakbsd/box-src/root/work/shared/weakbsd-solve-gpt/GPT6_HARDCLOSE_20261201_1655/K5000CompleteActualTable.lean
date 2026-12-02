import K5000Coeffs_00
import K5000Coeffs_01
import K5000Coeffs_02
import K5000Coeffs_03
import K5000Coeffs_04
import K5000Coeffs_05
import K5000Coeffs_06
import K5000Coeffs_07
import K5000Coeffs_08
import K5000Coeffs_09
import K5000Coeffs_10
import K5000Coeffs_11
import K5000Coeffs_12
import K5000Coeffs_13
import K5000Coeffs_14
import K5000Coeffs_15
import K5000Coeffs_16
import K5000Coeffs_17
import K5000Coeffs_18
import K5000Coeffs_19
import K5000Coeffs_20
import K5000Coeffs_21
import K5000Coeffs_22
import K5000Coeffs_23
import K5000Coeffs_24
import K5000Coeffs_25
import K5000Coeffs_26
import K5000Coeffs_27
import K5000Coeffs_28
import K5000Coeffs_29
import K5000Coeffs_30
import K5000Coeffs_31
import K5000Coeffs_32
import K5000Coeffs_33
import K5000Coeffs_34
import K5000Coeffs_35
import K5000Coeffs_36
import K5000Coeffs_37
import K5000Coeffs_38
import K5000Coeffs_39
import PairListSemantics
import K5000HornerData
import Mathlib
/-! Genuine COMPLETE original E2605 L-function coefficient table
n≤5000 (eligible support); each value obtained from previously
kernel-verified Gaussian CM peer shards. Prove signed exponent/weight
polynomial list identity exact for ALL real q, not sampled values.
-/
namespace GPT6HardClose
open GPT6CoeffTable
set_option maxHeartbeats 1000000000
set_option maxRecDepth 100000
def k5AllIndices : List ℕ := k5GroupIndex_00 ++
  k5GroupIndex_01 ++
  k5GroupIndex_02 ++
  k5GroupIndex_03 ++
  k5GroupIndex_04 ++
  k5GroupIndex_05 ++
  k5GroupIndex_06 ++
  k5GroupIndex_07 ++
  k5GroupIndex_08 ++
  k5GroupIndex_09 ++
  k5GroupIndex_10 ++
  k5GroupIndex_11 ++
  k5GroupIndex_12 ++
  k5GroupIndex_13 ++
  k5GroupIndex_14 ++
  k5GroupIndex_15 ++
  k5GroupIndex_16 ++
  k5GroupIndex_17 ++
  k5GroupIndex_18 ++
  k5GroupIndex_19 ++
  k5GroupIndex_20 ++
  k5GroupIndex_21 ++
  k5GroupIndex_22 ++
  k5GroupIndex_23 ++
  k5GroupIndex_24 ++
  k5GroupIndex_25 ++
  k5GroupIndex_26 ++
  k5GroupIndex_27 ++
  k5GroupIndex_28 ++
  k5GroupIndex_29 ++
  k5GroupIndex_30 ++
  k5GroupIndex_31 ++
  k5GroupIndex_32 ++
  k5GroupIndex_33 ++
  k5GroupIndex_34 ++
  k5GroupIndex_35 ++
  k5GroupIndex_36 ++
  k5GroupIndex_37 ++
  k5GroupIndex_38 ++
  k5GroupIndex_39
def k5AllPairs : List (ℕ × ℤ) := k5GroupPairs_00 ++
  k5GroupPairs_01 ++
  k5GroupPairs_02 ++
  k5GroupPairs_03 ++
  k5GroupPairs_04 ++
  k5GroupPairs_05 ++
  k5GroupPairs_06 ++
  k5GroupPairs_07 ++
  k5GroupPairs_08 ++
  k5GroupPairs_09 ++
  k5GroupPairs_10 ++
  k5GroupPairs_11 ++
  k5GroupPairs_12 ++
  k5GroupPairs_13 ++
  k5GroupPairs_14 ++
  k5GroupPairs_15 ++
  k5GroupPairs_16 ++
  k5GroupPairs_17 ++
  k5GroupPairs_18 ++
  k5GroupPairs_19 ++
  k5GroupPairs_20 ++
  k5GroupPairs_21 ++
  k5GroupPairs_22 ++
  k5GroupPairs_23 ++
  k5GroupPairs_24 ++
  k5GroupPairs_25 ++
  k5GroupPairs_26 ++
  k5GroupPairs_27 ++
  k5GroupPairs_28 ++
  k5GroupPairs_29 ++
  k5GroupPairs_30 ++
  k5GroupPairs_31 ++
  k5GroupPairs_32 ++
  k5GroupPairs_33 ++
  k5GroupPairs_34 ++
  k5GroupPairs_35 ++
  k5GroupPairs_36 ++
  k5GroupPairs_37 ++
  k5GroupPairs_38 ++
  k5GroupPairs_39

theorem k5AllActualCoefficients :
    k5AllIndices.map (fun n:ℕ =>
      (n,GPT6FastE2605.fastE2605Coeff1D n)) = k5AllPairs := by
  simp only [k5AllIndices,k5AllPairs,List.map_append,
    k5GroupActual_00,
    k5GroupActual_01,
    k5GroupActual_02,
    k5GroupActual_03,
    k5GroupActual_04,
    k5GroupActual_05,
    k5GroupActual_06,
    k5GroupActual_07,
    k5GroupActual_08,
    k5GroupActual_09,
    k5GroupActual_10,
    k5GroupActual_11,
    k5GroupActual_12,
    k5GroupActual_13,
    k5GroupActual_14,
    k5GroupActual_15,
    k5GroupActual_16,
    k5GroupActual_17,
    k5GroupActual_18,
    k5GroupActual_19,
    k5GroupActual_20,
    k5GroupActual_21,
    k5GroupActual_22,
    k5GroupActual_23,
    k5GroupActual_24,
    k5GroupActual_25,
    k5GroupActual_26,
    k5GroupActual_27,
    k5GroupActual_28,
    k5GroupActual_29,
    k5GroupActual_30,
    k5GroupActual_31,
    k5GroupActual_32,
    k5GroupActual_33,
    k5GroupActual_34,
    k5GroupActual_35,
    k5GroupActual_36,
    k5GroupActual_37,
    k5GroupActual_38,
    k5GroupActual_39]

theorem k5AllIndicesLength : k5AllIndices.length = 998 := by decide
theorem k5AllIndicesNoDup : k5AllIndices.Nodup := by decide
theorem k5AllPositiveMatchesHorner :
    GPT6CoeffTable.positivePairsOf k5AllPairs =
      k5PosPairs := by decide
theorem k5AllNegativeMatchesHorner :
    GPT6CoeffTable.negativePairsOf k5AllPairs =
      k5NegPairs := by decide

#print axioms k5AllActualCoefficients
#print axioms k5AllIndicesNoDup
#print axioms k5AllPositiveMatchesHorner
#print axioms k5AllNegativeMatchesHorner
end GPT6HardClose
