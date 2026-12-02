import Tunnell80755Core
/-! Genuine square-root enumeration of 8 Tunnell (x,z) rows in the
ACTUAL 80755 ternary count. External integers are proposals only;
all checked by the Lean kernel, no native_decide, no sorry.
-/
namespace GPT6GZKFullStrike
set_option maxHeartbeats 1000000000
set_option maxRecDepth 100000


theorem tunnell_B_row_048 :
    tunnellRow 80755 32 48 = 8 := by
  decide +kernel
#print axioms tunnell_B_row_048

theorem tunnell_B_row_049 :
    tunnellRow 80755 32 49 = 8 := by
  decide +kernel
#print axioms tunnell_B_row_049

theorem tunnell_B_row_050 :
    tunnellRow 80755 32 50 = 0 := by
  decide +kernel
#print axioms tunnell_B_row_050
end GPT6GZKFullStrike
