import Tunnell80755Core
/-! Genuine square-root enumeration of 8 Tunnell (x,z) rows in the
ACTUAL 80755 ternary count. External integers are proposals only;
all checked by the Lean kernel, no native_decide, no sorry.
-/
namespace GPT6GZKFullStrike
set_option maxHeartbeats 1000000000
set_option maxRecDepth 100000


theorem tunnell_A_row_040 :
    tunnellRow 80755 8 40 = 0 := by
  decide +kernel
#print axioms tunnell_A_row_040

theorem tunnell_A_row_041 :
    tunnellRow 80755 8 41 = 8 := by
  decide +kernel
#print axioms tunnell_A_row_041

theorem tunnell_A_row_042 :
    tunnellRow 80755 8 42 = 8 := by
  decide +kernel
#print axioms tunnell_A_row_042

theorem tunnell_A_row_043 :
    tunnellRow 80755 8 43 = 8 := by
  decide +kernel
#print axioms tunnell_A_row_043

theorem tunnell_A_row_044 :
    tunnellRow 80755 8 44 = 8 := by
  decide +kernel
#print axioms tunnell_A_row_044

theorem tunnell_A_row_045 :
    tunnellRow 80755 8 45 = 0 := by
  decide +kernel
#print axioms tunnell_A_row_045

theorem tunnell_A_row_046 :
    tunnellRow 80755 8 46 = 16 := by
  decide +kernel
#print axioms tunnell_A_row_046

theorem tunnell_A_row_047 :
    tunnellRow 80755 8 47 = 0 := by
  decide +kernel
#print axioms tunnell_A_row_047
end GPT6GZKFullStrike
