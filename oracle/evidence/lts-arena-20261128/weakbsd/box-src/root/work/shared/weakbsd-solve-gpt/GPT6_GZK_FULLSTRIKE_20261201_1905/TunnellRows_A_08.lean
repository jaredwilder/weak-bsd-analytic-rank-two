import Tunnell80755Core
/-! Genuine square-root enumeration of 8 Tunnell (x,z) rows in the
ACTUAL 80755 ternary count. External integers are proposals only;
all checked by the Lean kernel, no native_decide, no sorry.
-/
namespace GPT6GZKFullStrike
set_option maxHeartbeats 1000000000
set_option maxRecDepth 100000


theorem tunnell_A_row_064 :
    tunnellRow 80755 8 64 = 0 := by
  decide +kernel
#print axioms tunnell_A_row_064

theorem tunnell_A_row_065 :
    tunnellRow 80755 8 65 = 0 := by
  decide +kernel
#print axioms tunnell_A_row_065

theorem tunnell_A_row_066 :
    tunnellRow 80755 8 66 = 0 := by
  decide +kernel
#print axioms tunnell_A_row_066

theorem tunnell_A_row_067 :
    tunnellRow 80755 8 67 = 8 := by
  decide +kernel
#print axioms tunnell_A_row_067

theorem tunnell_A_row_068 :
    tunnellRow 80755 8 68 = 16 := by
  decide +kernel
#print axioms tunnell_A_row_068

theorem tunnell_A_row_069 :
    tunnellRow 80755 8 69 = 8 := by
  decide +kernel
#print axioms tunnell_A_row_069

theorem tunnell_A_row_070 :
    tunnellRow 80755 8 70 = 0 := by
  decide +kernel
#print axioms tunnell_A_row_070

theorem tunnell_A_row_071 :
    tunnellRow 80755 8 71 = 8 := by
  decide +kernel
#print axioms tunnell_A_row_071
end GPT6GZKFullStrike
