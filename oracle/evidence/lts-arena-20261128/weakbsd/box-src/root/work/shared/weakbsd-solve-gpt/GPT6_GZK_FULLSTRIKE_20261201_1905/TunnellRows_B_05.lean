import Tunnell80755Core
/-! Genuine square-root enumeration of 8 Tunnell (x,z) rows in the
ACTUAL 80755 ternary count. External integers are proposals only;
all checked by the Lean kernel, no native_decide, no sorry.
-/
namespace GPT6GZKFullStrike
set_option maxHeartbeats 1000000000
set_option maxRecDepth 100000


theorem tunnell_B_row_040 :
    tunnellRow 80755 32 40 = 0 := by
  decide +kernel
#print axioms tunnell_B_row_040

theorem tunnell_B_row_041 :
    tunnellRow 80755 32 41 = 16 := by
  decide +kernel
#print axioms tunnell_B_row_041

theorem tunnell_B_row_042 :
    tunnellRow 80755 32 42 = 0 := by
  decide +kernel
#print axioms tunnell_B_row_042

theorem tunnell_B_row_043 :
    tunnellRow 80755 32 43 = 8 := by
  decide +kernel
#print axioms tunnell_B_row_043

theorem tunnell_B_row_044 :
    tunnellRow 80755 32 44 = 8 := by
  decide +kernel
#print axioms tunnell_B_row_044

theorem tunnell_B_row_045 :
    tunnellRow 80755 32 45 = 0 := by
  decide +kernel
#print axioms tunnell_B_row_045

theorem tunnell_B_row_046 :
    tunnellRow 80755 32 46 = 8 := by
  decide +kernel
#print axioms tunnell_B_row_046

theorem tunnell_B_row_047 :
    tunnellRow 80755 32 47 = 8 := by
  decide +kernel
#print axioms tunnell_B_row_047
end GPT6GZKFullStrike
