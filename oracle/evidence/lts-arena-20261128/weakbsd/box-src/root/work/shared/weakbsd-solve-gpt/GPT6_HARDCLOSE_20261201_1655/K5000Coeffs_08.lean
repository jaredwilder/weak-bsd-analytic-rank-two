import Coeff5000Shard_000
import Coeff5000Shard_001
/-! K5000 kernel assembly group 08: exactly 25
previously kernel-verified actual CM coefficient theorems, not
untrusted data, no recomputation of integer sqrt lattice. -/
namespace GPT6HardClose
set_option maxHeartbeats 100000000
set_option maxRecDepth 100000

def k5GroupIndex_08 : List ℕ := [1009,1013,1017,1021,1029,1033,1037,1041,1049,1053,1057,1061,1069,1073,1077,1081,1089,1093,1097,1101,1109,1113,1117,1121,1129]
def k5GroupPairs_08 : List (ℕ × ℤ) := [(1009,30),(1013,-46),(1017,-42),(1021,22),(1029,0),(1033,6),(1037,20),(1041,0),(1049,-10),(1053,-54),(1057,0),(1061,-62),(1069,26),(1073,-20),(1077,0),(1081,0),(1089,33),(1093,66),(1097,-58),(1101,0),(1109,50),(1113,0),(1117,-42),(1121,0),(1129,54)]

theorem k5GroupActual_08 :
  k5GroupIndex_08.map (fun n:ℕ =>
    (n,GPT6FastE2605.fastE2605Coeff1D n)) =
      k5GroupPairs_08 := by
  simp only [k5GroupIndex_08, k5GroupPairs_08,
    List.map_cons, List.map_nil,
    GPT6Coeff5000.coeff_1009,
    GPT6Coeff5000.coeff_1013,
    GPT6Coeff5000.coeff_1017,
    GPT6Coeff5000.coeff_1021,
    GPT6Coeff5000.coeff_1029,
    GPT6Coeff5000.coeff_1033,
    GPT6Coeff5000.coeff_1037,
    GPT6Coeff5000.coeff_1041,
    GPT6Coeff5000.coeff_1049,
    GPT6Coeff5000.coeff_1053,
    GPT6Coeff5000.coeff_1057,
    GPT6Coeff5000.coeff_1061,
    GPT6Coeff5000.coeff_1069,
    GPT6Coeff5000.coeff_1073,
    GPT6Coeff5000.coeff_1077,
    GPT6Coeff5000.coeff_1081,
    GPT6Coeff5000.coeff_1089,
    GPT6Coeff5000.coeff_1093,
    GPT6Coeff5000.coeff_1097,
    GPT6Coeff5000.coeff_1101,
    GPT6Coeff5000.coeff_1109,
    GPT6Coeff5000.coeff_1113,
    GPT6Coeff5000.coeff_1117,
    GPT6Coeff5000.coeff_1121,
    GPT6Coeff5000.coeff_1129]

#print axioms k5GroupActual_08
end GPT6HardClose
