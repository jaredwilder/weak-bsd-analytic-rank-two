import Tunnell80755Core
/-! Genuine square-root enumeration of 8 Tunnell (x,z) rows in the
ACTUAL 80755 ternary count. External integers are proposals only;
all checked by the Lean kernel, no native_decide, no sorry.
-/
namespace GPT6GZKFullStrike
set_option maxHeartbeats 1000000000
set_option maxRecDepth 100000


theorem tunnell_B_row_032 :
    tunnellRow 80755 32 32 = 0 := by
  decide +kernel
#print axioms tunnell_B_row_032

theorem tunnell_B_row_033 :
    tunnellRow 80755 32 33 = 0 := by
  decide +kernel
#print axioms tunnell_B_row_033

theorem tunnell_B_row_034 :
    tunnellRow 80755 32 34 = 16 := by
  decide +kernel
#print axioms tunnell_B_row_034

theorem tunnell_B_row_035 :
    tunnellRow 80755 32 35 = 0 := by
  decide +kernel
#print axioms tunnell_B_row_035

theorem tunnell_B_row_036 :
    tunnellRow 80755 32 36 = 16 := by
  decide +kernel
#print axioms tunnell_B_row_036

theorem tunnell_B_row_037 :
    tunnellRow 80755 32 37 = 8 := by
  decide +kernel
#print axioms tunnell_B_row_037

theorem tunnell_B_row_038 :
    tunnellRow 80755 32 38 = 16 := by
  decide +kernel
#print axioms tunnell_B_row_038

theorem tunnell_B_row_039 :
    tunnellRow 80755 32 39 = 8 := by
  decide +kernel
#print axioms tunnell_B_row_039
end GPT6GZKFullStrike
