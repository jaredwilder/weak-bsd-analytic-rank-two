import Tunnell80755Core
/-! Genuine square-root enumeration of 8 Tunnell (x,z) rows in the
ACTUAL 80755 ternary count. External integers are proposals only;
all checked by the Lean kernel, no native_decide, no sorry.
-/
namespace GPT6GZKFullStrike
set_option maxHeartbeats 1000000000
set_option maxRecDepth 100000


theorem tunnell_A_row_024 :
    tunnellRow 80755 8 24 = 8 := by
  decide +kernel
#print axioms tunnell_A_row_024

theorem tunnell_A_row_025 :
    tunnellRow 80755 8 25 = 0 := by
  decide +kernel
#print axioms tunnell_A_row_025

theorem tunnell_A_row_026 :
    tunnellRow 80755 8 26 = 8 := by
  decide +kernel
#print axioms tunnell_A_row_026

theorem tunnell_A_row_027 :
    tunnellRow 80755 8 27 = 8 := by
  decide +kernel
#print axioms tunnell_A_row_027

theorem tunnell_A_row_028 :
    tunnellRow 80755 8 28 = 16 := by
  decide +kernel
#print axioms tunnell_A_row_028

theorem tunnell_A_row_029 :
    tunnellRow 80755 8 29 = 8 := by
  decide +kernel
#print axioms tunnell_A_row_029

theorem tunnell_A_row_030 :
    tunnellRow 80755 8 30 = 0 := by
  decide +kernel
#print axioms tunnell_A_row_030

theorem tunnell_A_row_031 :
    tunnellRow 80755 8 31 = 0 := by
  decide +kernel
#print axioms tunnell_A_row_031
end GPT6GZKFullStrike
