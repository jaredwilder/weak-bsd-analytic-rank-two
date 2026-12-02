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
import PairListSemantics
/-! Genuine gaussian CM exact 250-value list aggregation using only
ten separately compiled kernel-shard theorems; no numeric oracle. -/
namespace GPT6HardClose
open GPT6CoeffTable
set_option maxHeartbeats 1000000000
set_option maxRecDepth 100000
def k5AggIndex_00 : List ℕ := k5GroupIndex_00 ++
  k5GroupIndex_01 ++
  k5GroupIndex_02 ++
  k5GroupIndex_03 ++
  k5GroupIndex_04 ++
  k5GroupIndex_05 ++
  k5GroupIndex_06 ++
  k5GroupIndex_07 ++
  k5GroupIndex_08 ++
  k5GroupIndex_09
def k5AggPairs_00 : List (ℕ × ℤ) := k5GroupPairs_00 ++
  k5GroupPairs_01 ++
  k5GroupPairs_02 ++
  k5GroupPairs_03 ++
  k5GroupPairs_04 ++
  k5GroupPairs_05 ++
  k5GroupPairs_06 ++
  k5GroupPairs_07 ++
  k5GroupPairs_08 ++
  k5GroupPairs_09
def k5AggPos_00 : List (ℕ × ℕ) := [(1,1),(17,2),(37,2),(61,10),(81,9),(113,14),(117,18),(157,22),(169,23),(181,18),(197,2),(241,30),(257,2),(261,30),(269,26),(293,34),(337,18),(349,10),(369,30),(377,60),(389,34),(409,6),(421,30),(441,21),(477,42),(509,10),(533,60),(577,2),(593,46),(601,10),(629,4),(637,42),(657,18),(661,50),(689,84),(709,30),(757,18),(761,38),(769,50),(801,30),(809,10),(821,50),(841,71),(873,54),(881,50),(909,6),(937,38),(949,36),(953,26),(977,62),(981,18),(1009,30),(1021,22),(1033,6),(1037,20),(1069,26),(1089,33),(1093,66),(1109,50),(1129,54),(1153,66),(1157,60),(1181,10),(1189,100),(1213,54),(1233,66),(1249,30)]
def k5AggNeg_00 : List (ℕ × ℕ) := [(9,3),(13,6),(29,10),(41,10),(49,7),(53,14),(73,6),(89,10),(97,18),(101,2),(109,6),(121,11),(137,22),(149,14),(153,6),(173,26),(193,14),(221,12),(229,30),(233,26),(277,18),(281,10),(289,13),(313,26),(317,22),(333,6),(353,34),(361,19),(373,14),(397,38),(401,2),(433,34),(449,14),(457,42),(461,38),(481,12),(493,20),(529,23),(541,42),(549,30),(557,38),(569,26),(613,34),(617,38),(641,50),(653,26),(673,46),(677,2),(697,20),(701,10),(729,27),(733,54),(773,34),(793,60),(797,22),(829,54),(833,14),(853,46),(857,58),(877,58),(901,28),(929,46),(941,58),(961,31),(997,62),(1013,46),(1017,42),(1049,10),(1053,54),(1061,62),(1073,20),(1097,58),(1117,42),(1193,26),(1201,50),(1217,62),(1229,70),(1237,18),(1241,12)]

theorem k5AggActual_00 :
    k5AggIndex_00.map (fun n:ℕ =>
      (n,GPT6FastE2605.fastE2605Coeff1D n)) = k5AggPairs_00 := by
  simp only [k5AggIndex_00,k5AggPairs_00,List.map_append,
    k5GroupActual_00,
    k5GroupActual_01,
    k5GroupActual_02,
    k5GroupActual_03,
    k5GroupActual_04,
    k5GroupActual_05,
    k5GroupActual_06,
    k5GroupActual_07,
    k5GroupActual_08,
    k5GroupActual_09]

theorem k5AggPosExact_00 :
    positivePairsOf k5AggPairs_00 = k5AggPos_00 := by decide
theorem k5AggNegExact_00 :
    negativePairsOf k5AggPairs_00 = k5AggNeg_00 := by decide
#print axioms k5AggActual_00
#print axioms k5AggPosExact_00
#print axioms k5AggNegExact_00
end GPT6HardClose
