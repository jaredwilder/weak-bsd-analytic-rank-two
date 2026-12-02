import Tunnell80755Core
import TunnellRows_B_00
import TunnellRows_B_01
import TunnellRows_B_02
import TunnellRows_B_03
import TunnellRows_B_04
import TunnellRows_B_05
import TunnellRows_B_06
/-! Whole Tunnell ternary count by exactly kernel-verified row
counts. A naive untrusted Python integer guess cannot pass the proof.
-/
namespace GPT6GZKFullStrike
set_option maxHeartbeats 1000000000
set_option maxRecDepth 100000

def tunnellBRows : List ℕ := [0,16,8,16,0,0,0,8,8,8,0,8,8,8,16,0,0,0,16,8,0,8,8,16,8,0,8,8,8,0,0,0,0,0,16,0,16,8,16,8,0,16,0,8,8,0,8,8,8,8,0]

theorem tunnell_B_all_rows (z:ℕ) (hz:z<51) :
    tunnellRow 80755 32 z = tunnellBRows.getD z 0 := by
  interval_cases z
  · simpa [tunnellBRows] using tunnell_B_row_000
  · simpa [tunnellBRows] using tunnell_B_row_001
  · simpa [tunnellBRows] using tunnell_B_row_002
  · simpa [tunnellBRows] using tunnell_B_row_003
  · simpa [tunnellBRows] using tunnell_B_row_004
  · simpa [tunnellBRows] using tunnell_B_row_005
  · simpa [tunnellBRows] using tunnell_B_row_006
  · simpa [tunnellBRows] using tunnell_B_row_007
  · simpa [tunnellBRows] using tunnell_B_row_008
  · simpa [tunnellBRows] using tunnell_B_row_009
  · simpa [tunnellBRows] using tunnell_B_row_010
  · simpa [tunnellBRows] using tunnell_B_row_011
  · simpa [tunnellBRows] using tunnell_B_row_012
  · simpa [tunnellBRows] using tunnell_B_row_013
  · simpa [tunnellBRows] using tunnell_B_row_014
  · simpa [tunnellBRows] using tunnell_B_row_015
  · simpa [tunnellBRows] using tunnell_B_row_016
  · simpa [tunnellBRows] using tunnell_B_row_017
  · simpa [tunnellBRows] using tunnell_B_row_018
  · simpa [tunnellBRows] using tunnell_B_row_019
  · simpa [tunnellBRows] using tunnell_B_row_020
  · simpa [tunnellBRows] using tunnell_B_row_021
  · simpa [tunnellBRows] using tunnell_B_row_022
  · simpa [tunnellBRows] using tunnell_B_row_023
  · simpa [tunnellBRows] using tunnell_B_row_024
  · simpa [tunnellBRows] using tunnell_B_row_025
  · simpa [tunnellBRows] using tunnell_B_row_026
  · simpa [tunnellBRows] using tunnell_B_row_027
  · simpa [tunnellBRows] using tunnell_B_row_028
  · simpa [tunnellBRows] using tunnell_B_row_029
  · simpa [tunnellBRows] using tunnell_B_row_030
  · simpa [tunnellBRows] using tunnell_B_row_031
  · simpa [tunnellBRows] using tunnell_B_row_032
  · simpa [tunnellBRows] using tunnell_B_row_033
  · simpa [tunnellBRows] using tunnell_B_row_034
  · simpa [tunnellBRows] using tunnell_B_row_035
  · simpa [tunnellBRows] using tunnell_B_row_036
  · simpa [tunnellBRows] using tunnell_B_row_037
  · simpa [tunnellBRows] using tunnell_B_row_038
  · simpa [tunnellBRows] using tunnell_B_row_039
  · simpa [tunnellBRows] using tunnell_B_row_040
  · simpa [tunnellBRows] using tunnell_B_row_041
  · simpa [tunnellBRows] using tunnell_B_row_042
  · simpa [tunnellBRows] using tunnell_B_row_043
  · simpa [tunnellBRows] using tunnell_B_row_044
  · simpa [tunnellBRows] using tunnell_B_row_045
  · simpa [tunnellBRows] using tunnell_B_row_046
  · simpa [tunnellBRows] using tunnell_B_row_047
  · simpa [tunnellBRows] using tunnell_B_row_048
  · simpa [tunnellBRows] using tunnell_B_row_049
  · simpa [tunnellBRows] using tunnell_B_row_050

theorem tunnell_B_weighted_total :
    tunnellWeightedCount 80755 32 = 320 := by
  unfold tunnellWeightedCount
  have hroot : Nat.sqrt (80755 / 32)+1 = 51 := by decide +kernel
  rw [hroot]
  calc
    (∑ z ∈ Finset.range 51, tunnellRow 80755 32 z) =
       ∑ z ∈ Finset.range 51, tunnellBRows.getD z 0 := by
         apply Finset.sum_congr rfl
         intro z hz
         exact tunnell_B_all_rows z (Finset.mem_range.mp hz)
    _ = 320 := by decide +kernel
#print axioms tunnell_B_all_rows
#print axioms tunnell_B_weighted_total
end GPT6GZKFullStrike
