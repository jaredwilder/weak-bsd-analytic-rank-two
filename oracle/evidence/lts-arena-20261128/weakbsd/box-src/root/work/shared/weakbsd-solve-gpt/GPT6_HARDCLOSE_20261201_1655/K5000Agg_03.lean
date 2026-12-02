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
/-! Genuine gaussian CM exact 250-value list aggregation using only
ten separately compiled kernel-shard theorems; no numeric oracle. -/
namespace GPT6HardClose
open GPT6CoeffTable
set_option maxHeartbeats 1000000000
set_option maxRecDepth 100000
def k5AggIndex_03 : List ℕ := k5GroupIndex_30 ++
  k5GroupIndex_31 ++
  k5GroupIndex_32 ++
  k5GroupIndex_33 ++
  k5GroupIndex_34 ++
  k5GroupIndex_35 ++
  k5GroupIndex_36 ++
  k5GroupIndex_37 ++
  k5GroupIndex_38 ++
  k5GroupIndex_39
def k5AggPairs_03 : List (ℕ × ℤ) := k5GroupPairs_30 ++
  k5GroupPairs_31 ++
  k5GroupPairs_32 ++
  k5GroupPairs_33 ++
  k5GroupPairs_34 ++
  k5GroupPairs_35 ++
  k5GroupPairs_36 ++
  k5GroupPairs_37 ++
  k5GroupPairs_38 ++
  k5GroupPairs_39
def k5AggPos_03 : List (ℕ × ℕ) := [(3757,78),(3761,50),(3793,66),(3821,122),(3833,106),(3853,6),(3869,84),(3877,62),(3889,34),(3897,102),(3929,70),(3973,220),(3977,180),(3989,50),(4013,26),(4041,42),(4069,156),(4073,74),(4093,54),(4097,60),(4113,126),(4121,132),(4129,46),(4141,20),(4149,114),(4181,28),(4201,102),(4217,22),(4229,130),(4261,130),(4289,130),(4321,140),(4329,36),(4357,2),(4361,70),(4369,4),(4373,46),(4421,130),(4437,60),(4441,58),(4457,38),(4469,60),(4481,130),(4513,94),(4549,130),(4573,52),(4589,204),(4621,122),(4649,10),(4657,78),(4673,14),(4693,114),(4717,140),(4721,50),(4729,90),(4733,74),(4753,126),(4761,69),(4789,110),(4849,84),(4861,138),(4869,126),(4877,122),(4909,6),(4941,90),(4949,14),(4961,110),(4981,68)]
def k5AggNeg_03 : List (ℕ × ℕ) := [(3769,26),(3789,90),(3797,82),(3809,204),(3881,118),(3893,60),(3917,122),(3961,52),(3969,63),(4001,98),(4021,78),(4033,12),(4049,110),(4057,118),(4133,34),(4153,86),(4157,118),(4177,18),(4241,130),(4253,106),(4273,114),(4293,126),(4297,122),(4337,98),(4349,86),(4381,108),(4397,122),(4409,106),(4453,60),(4477,22),(4489,67),(4493,134),(4517,98),(4537,60),(4553,220),(4561,62),(4581,30),(4597,82),(4633,140),(4637,118),(4709,36),(4777,20),(4793,26),(4797,180),(4801,130),(4813,134),(4817,82),(4889,134),(4901,230),(4913,60),(4933,66),(4937,58),(4957,138),(4969,74),(4973,134),(4993,126)]

theorem k5AggActual_03 :
    k5AggIndex_03.map (fun n:ℕ =>
      (n,GPT6FastE2605.fastE2605Coeff1D n)) = k5AggPairs_03 := by
  simp only [k5AggIndex_03,k5AggPairs_03,List.map_append,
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

theorem k5AggPosExact_03 :
    positivePairsOf k5AggPairs_03 = k5AggPos_03 := by decide
theorem k5AggNegExact_03 :
    negativePairsOf k5AggPairs_03 = k5AggNeg_03 := by decide
#print axioms k5AggActual_03
#print axioms k5AggPosExact_03
#print axioms k5AggNegExact_03
end GPT6HardClose
