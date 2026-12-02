import Tunnell80755Core
/-! Genuine square-root enumeration of 8 Tunnell (x,z) rows in the
ACTUAL 80755 ternary count. External integers are proposals only;
all checked by the Lean kernel, no native_decide, no sorry.
-/
namespace GPT6GZKFullStrike
set_option maxHeartbeats 1000000000
set_option maxRecDepth 100000


theorem tunnell_A_row_096 :
    tunnellRow 80755 8 96 = 8 := by
  decide +kernel
#print axioms tunnell_A_row_096

theorem tunnell_A_row_097 :
    tunnellRow 80755 8 97 = 8 := by
  decide +kernel
#print axioms tunnell_A_row_097

theorem tunnell_A_row_098 :
    tunnellRow 80755 8 98 = 8 := by
  decide +kernel
#print axioms tunnell_A_row_098

theorem tunnell_A_row_099 :
    tunnellRow 80755 8 99 = 8 := by
  decide +kernel
#print axioms tunnell_A_row_099

theorem tunnell_A_row_100 :
    tunnellRow 80755 8 100 = 0 := by
  decide +kernel
#print axioms tunnell_A_row_100
end GPT6GZKFullStrike
