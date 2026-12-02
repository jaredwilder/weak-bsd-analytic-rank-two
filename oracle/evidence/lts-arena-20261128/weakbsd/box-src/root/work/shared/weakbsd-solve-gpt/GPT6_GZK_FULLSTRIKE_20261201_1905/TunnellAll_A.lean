import Tunnell80755Core
import TunnellRows_A_00
import TunnellRows_A_01
import TunnellRows_A_02
import TunnellRows_A_03
import TunnellRows_A_04
import TunnellRows_A_05
import TunnellRows_A_06
import TunnellRows_A_07
import TunnellRows_A_08
import TunnellRows_A_09
import TunnellRows_A_10
import TunnellRows_A_11
import TunnellRows_A_12
/-! Whole Tunnell ternary count by exactly kernel-verified row
counts. A naive untrusted Python integer guess cannot pass the proof.
-/
namespace GPT6GZKFullStrike
set_option maxHeartbeats 1000000000
set_option maxRecDepth 100000

def tunnellARows : List ℕ := [0,8,16,8,8,0,16,8,0,8,0,0,0,0,8,0,8,0,8,8,0,0,8,16,8,0,8,8,16,8,0,0,0,8,0,0,16,8,8,16,0,8,8,8,8,0,16,0,8,8,0,0,8,0,8,0,8,0,0,0,0,16,0,8,0,0,0,8,16,8,0,8,16,16,8,0,16,0,8,0,0,0,16,8,0,0,8,16,8,8,0,16,8,0,8,0,8,8,8,8,0]

theorem tunnell_A_all_rows (z:ℕ) (hz:z<101) :
    tunnellRow 80755 8 z = tunnellARows.getD z 0 := by
  interval_cases z
  · simpa [tunnellARows] using tunnell_A_row_000
  · simpa [tunnellARows] using tunnell_A_row_001
  · simpa [tunnellARows] using tunnell_A_row_002
  · simpa [tunnellARows] using tunnell_A_row_003
  · simpa [tunnellARows] using tunnell_A_row_004
  · simpa [tunnellARows] using tunnell_A_row_005
  · simpa [tunnellARows] using tunnell_A_row_006
  · simpa [tunnellARows] using tunnell_A_row_007
  · simpa [tunnellARows] using tunnell_A_row_008
  · simpa [tunnellARows] using tunnell_A_row_009
  · simpa [tunnellARows] using tunnell_A_row_010
  · simpa [tunnellARows] using tunnell_A_row_011
  · simpa [tunnellARows] using tunnell_A_row_012
  · simpa [tunnellARows] using tunnell_A_row_013
  · simpa [tunnellARows] using tunnell_A_row_014
  · simpa [tunnellARows] using tunnell_A_row_015
  · simpa [tunnellARows] using tunnell_A_row_016
  · simpa [tunnellARows] using tunnell_A_row_017
  · simpa [tunnellARows] using tunnell_A_row_018
  · simpa [tunnellARows] using tunnell_A_row_019
  · simpa [tunnellARows] using tunnell_A_row_020
  · simpa [tunnellARows] using tunnell_A_row_021
  · simpa [tunnellARows] using tunnell_A_row_022
  · simpa [tunnellARows] using tunnell_A_row_023
  · simpa [tunnellARows] using tunnell_A_row_024
  · simpa [tunnellARows] using tunnell_A_row_025
  · simpa [tunnellARows] using tunnell_A_row_026
  · simpa [tunnellARows] using tunnell_A_row_027
  · simpa [tunnellARows] using tunnell_A_row_028
  · simpa [tunnellARows] using tunnell_A_row_029
  · simpa [tunnellARows] using tunnell_A_row_030
  · simpa [tunnellARows] using tunnell_A_row_031
  · simpa [tunnellARows] using tunnell_A_row_032
  · simpa [tunnellARows] using tunnell_A_row_033
  · simpa [tunnellARows] using tunnell_A_row_034
  · simpa [tunnellARows] using tunnell_A_row_035
  · simpa [tunnellARows] using tunnell_A_row_036
  · simpa [tunnellARows] using tunnell_A_row_037
  · simpa [tunnellARows] using tunnell_A_row_038
  · simpa [tunnellARows] using tunnell_A_row_039
  · simpa [tunnellARows] using tunnell_A_row_040
  · simpa [tunnellARows] using tunnell_A_row_041
  · simpa [tunnellARows] using tunnell_A_row_042
  · simpa [tunnellARows] using tunnell_A_row_043
  · simpa [tunnellARows] using tunnell_A_row_044
  · simpa [tunnellARows] using tunnell_A_row_045
  · simpa [tunnellARows] using tunnell_A_row_046
  · simpa [tunnellARows] using tunnell_A_row_047
  · simpa [tunnellARows] using tunnell_A_row_048
  · simpa [tunnellARows] using tunnell_A_row_049
  · simpa [tunnellARows] using tunnell_A_row_050
  · simpa [tunnellARows] using tunnell_A_row_051
  · simpa [tunnellARows] using tunnell_A_row_052
  · simpa [tunnellARows] using tunnell_A_row_053
  · simpa [tunnellARows] using tunnell_A_row_054
  · simpa [tunnellARows] using tunnell_A_row_055
  · simpa [tunnellARows] using tunnell_A_row_056
  · simpa [tunnellARows] using tunnell_A_row_057
  · simpa [tunnellARows] using tunnell_A_row_058
  · simpa [tunnellARows] using tunnell_A_row_059
  · simpa [tunnellARows] using tunnell_A_row_060
  · simpa [tunnellARows] using tunnell_A_row_061
  · simpa [tunnellARows] using tunnell_A_row_062
  · simpa [tunnellARows] using tunnell_A_row_063
  · simpa [tunnellARows] using tunnell_A_row_064
  · simpa [tunnellARows] using tunnell_A_row_065
  · simpa [tunnellARows] using tunnell_A_row_066
  · simpa [tunnellARows] using tunnell_A_row_067
  · simpa [tunnellARows] using tunnell_A_row_068
  · simpa [tunnellARows] using tunnell_A_row_069
  · simpa [tunnellARows] using tunnell_A_row_070
  · simpa [tunnellARows] using tunnell_A_row_071
  · simpa [tunnellARows] using tunnell_A_row_072
  · simpa [tunnellARows] using tunnell_A_row_073
  · simpa [tunnellARows] using tunnell_A_row_074
  · simpa [tunnellARows] using tunnell_A_row_075
  · simpa [tunnellARows] using tunnell_A_row_076
  · simpa [tunnellARows] using tunnell_A_row_077
  · simpa [tunnellARows] using tunnell_A_row_078
  · simpa [tunnellARows] using tunnell_A_row_079
  · simpa [tunnellARows] using tunnell_A_row_080
  · simpa [tunnellARows] using tunnell_A_row_081
  · simpa [tunnellARows] using tunnell_A_row_082
  · simpa [tunnellARows] using tunnell_A_row_083
  · simpa [tunnellARows] using tunnell_A_row_084
  · simpa [tunnellARows] using tunnell_A_row_085
  · simpa [tunnellARows] using tunnell_A_row_086
  · simpa [tunnellARows] using tunnell_A_row_087
  · simpa [tunnellARows] using tunnell_A_row_088
  · simpa [tunnellARows] using tunnell_A_row_089
  · simpa [tunnellARows] using tunnell_A_row_090
  · simpa [tunnellARows] using tunnell_A_row_091
  · simpa [tunnellARows] using tunnell_A_row_092
  · simpa [tunnellARows] using tunnell_A_row_093
  · simpa [tunnellARows] using tunnell_A_row_094
  · simpa [tunnellARows] using tunnell_A_row_095
  · simpa [tunnellARows] using tunnell_A_row_096
  · simpa [tunnellARows] using tunnell_A_row_097
  · simpa [tunnellARows] using tunnell_A_row_098
  · simpa [tunnellARows] using tunnell_A_row_099
  · simpa [tunnellARows] using tunnell_A_row_100

theorem tunnell_A_weighted_total :
    tunnellWeightedCount 80755 8 = 576 := by
  unfold tunnellWeightedCount
  have hroot : Nat.sqrt (80755 / 8)+1 = 101 := by decide +kernel
  rw [hroot]
  calc
    (∑ z ∈ Finset.range 101, tunnellRow 80755 8 z) =
       ∑ z ∈ Finset.range 101, tunnellARows.getD z 0 := by
         apply Finset.sum_congr rfl
         intro z hz
         exact tunnell_A_all_rows z (Finset.mem_range.mp hz)
    _ = 576 := by decide +kernel
#print axioms tunnell_A_all_rows
#print axioms tunnell_A_weighted_total
end GPT6GZKFullStrike
