import Coeff5000Shard_001
import Coeff5000Shard_002
/-! K5000 kernel assembly group 09: exactly 25
previously kernel-verified actual CM coefficient theorems, not
untrusted data, no recomputation of integer sqrt lattice. -/
namespace GPT6HardClose
set_option maxHeartbeats 100000000
set_option maxRecDepth 100000

def k5GroupIndex_09 : List ℕ := [1133,1137,1141,1149,1153,1157,1161,1169,1173,1177,1181,1189,1193,1197,1201,1209,1213,1217,1221,1229,1233,1237,1241,1249,1253]
def k5GroupPairs_09 : List (ℕ × ℤ) := [(1133,0),(1137,0),(1141,0),(1149,0),(1153,66),(1157,60),(1161,0),(1169,0),(1173,0),(1177,0),(1181,10),(1189,100),(1193,-26),(1197,0),(1201,-50),(1209,0),(1213,54),(1217,-62),(1221,0),(1229,-70),(1233,66),(1237,-18),(1241,-12),(1249,30),(1253,0)]

theorem k5GroupActual_09 :
  k5GroupIndex_09.map (fun n:ℕ =>
    (n,GPT6FastE2605.fastE2605Coeff1D n)) =
      k5GroupPairs_09 := by
  simp only [k5GroupIndex_09, k5GroupPairs_09,
    List.map_cons, List.map_nil,
    GPT6Coeff5000.coeff_1133,
    GPT6Coeff5000.coeff_1137,
    GPT6Coeff5000.coeff_1141,
    GPT6Coeff5000.coeff_1149,
    GPT6Coeff5000.coeff_1153,
    GPT6Coeff5000.coeff_1157,
    GPT6Coeff5000.coeff_1161,
    GPT6Coeff5000.coeff_1169,
    GPT6Coeff5000.coeff_1173,
    GPT6Coeff5000.coeff_1177,
    GPT6Coeff5000.coeff_1181,
    GPT6Coeff5000.coeff_1189,
    GPT6Coeff5000.coeff_1193,
    GPT6Coeff5000.coeff_1197,
    GPT6Coeff5000.coeff_1201,
    GPT6Coeff5000.coeff_1209,
    GPT6Coeff5000.coeff_1213,
    GPT6Coeff5000.coeff_1217,
    GPT6Coeff5000.coeff_1221,
    GPT6Coeff5000.coeff_1229,
    GPT6Coeff5000.coeff_1233,
    GPT6Coeff5000.coeff_1237,
    GPT6Coeff5000.coeff_1241,
    GPT6Coeff5000.coeff_1249,
    GPT6Coeff5000.coeff_1253]

#print axioms k5GroupActual_09
end GPT6HardClose
