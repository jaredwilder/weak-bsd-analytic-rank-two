import Tunnell80755Core
/-! Genuine square-root enumeration of 8 Tunnell (x,z) rows in the
ACTUAL 80755 ternary count. External integers are proposals only;
all checked by the Lean kernel, no native_decide, no sorry.
-/
namespace GPT6GZKFullStrike
set_option maxHeartbeats 1000000000
set_option maxRecDepth 100000


theorem tunnell_A_row_080 :
    tunnellRow 80755 8 80 = 0 := by
  decide +kernel
#print axioms tunnell_A_row_080

theorem tunnell_A_row_081 :
    tunnellRow 80755 8 81 = 0 := by
  decide +kernel
#print axioms tunnell_A_row_081

theorem tunnell_A_row_082 :
    tunnellRow 80755 8 82 = 16 := by
  decide +kernel
#print axioms tunnell_A_row_082

theorem tunnell_A_row_083 :
    tunnellRow 80755 8 83 = 8 := by
  decide +kernel
#print axioms tunnell_A_row_083

theorem tunnell_A_row_084 :
    tunnellRow 80755 8 84 = 0 := by
  decide +kernel
#print axioms tunnell_A_row_084

theorem tunnell_A_row_085 :
    tunnellRow 80755 8 85 = 0 := by
  decide +kernel
#print axioms tunnell_A_row_085

theorem tunnell_A_row_086 :
    tunnellRow 80755 8 86 = 8 := by
  decide +kernel
#print axioms tunnell_A_row_086

theorem tunnell_A_row_087 :
    tunnellRow 80755 8 87 = 16 := by
  decide +kernel
#print axioms tunnell_A_row_087
end GPT6GZKFullStrike
