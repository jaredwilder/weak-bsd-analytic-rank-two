import Tunnell80755Core
/-! Genuine square-root enumeration of 8 Tunnell (x,z) rows in the
ACTUAL 80755 ternary count. External integers are proposals only;
all checked by the Lean kernel, no native_decide, no sorry.
-/
namespace GPT6GZKFullStrike
set_option maxHeartbeats 1000000000
set_option maxRecDepth 100000


theorem tunnell_B_row_024 :
    tunnellRow 80755 32 24 = 8 := by
  decide +kernel
#print axioms tunnell_B_row_024

theorem tunnell_B_row_025 :
    tunnellRow 80755 32 25 = 0 := by
  decide +kernel
#print axioms tunnell_B_row_025

theorem tunnell_B_row_026 :
    tunnellRow 80755 32 26 = 8 := by
  decide +kernel
#print axioms tunnell_B_row_026

theorem tunnell_B_row_027 :
    tunnellRow 80755 32 27 = 8 := by
  decide +kernel
#print axioms tunnell_B_row_027

theorem tunnell_B_row_028 :
    tunnellRow 80755 32 28 = 8 := by
  decide +kernel
#print axioms tunnell_B_row_028

theorem tunnell_B_row_029 :
    tunnellRow 80755 32 29 = 0 := by
  decide +kernel
#print axioms tunnell_B_row_029

theorem tunnell_B_row_030 :
    tunnellRow 80755 32 30 = 0 := by
  decide +kernel
#print axioms tunnell_B_row_030

theorem tunnell_B_row_031 :
    tunnellRow 80755 32 31 = 0 := by
  decide +kernel
#print axioms tunnell_B_row_031
end GPT6GZKFullStrike
