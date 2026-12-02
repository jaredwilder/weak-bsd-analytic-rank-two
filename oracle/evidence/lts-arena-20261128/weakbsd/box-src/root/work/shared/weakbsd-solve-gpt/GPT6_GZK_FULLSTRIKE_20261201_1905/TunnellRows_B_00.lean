import Tunnell80755Core
/-! Genuine square-root enumeration of 8 Tunnell (x,z) rows in the
ACTUAL 80755 ternary count. External integers are proposals only;
all checked by the Lean kernel, no native_decide, no sorry.
-/
namespace GPT6GZKFullStrike
set_option maxHeartbeats 1000000000
set_option maxRecDepth 100000


theorem tunnell_B_row_000 :
    tunnellRow 80755 32 0 = 0 := by
  decide +kernel
#print axioms tunnell_B_row_000

theorem tunnell_B_row_001 :
    tunnellRow 80755 32 1 = 16 := by
  decide +kernel
#print axioms tunnell_B_row_001

theorem tunnell_B_row_002 :
    tunnellRow 80755 32 2 = 8 := by
  decide +kernel
#print axioms tunnell_B_row_002

theorem tunnell_B_row_003 :
    tunnellRow 80755 32 3 = 16 := by
  decide +kernel
#print axioms tunnell_B_row_003

theorem tunnell_B_row_004 :
    tunnellRow 80755 32 4 = 0 := by
  decide +kernel
#print axioms tunnell_B_row_004

theorem tunnell_B_row_005 :
    tunnellRow 80755 32 5 = 0 := by
  decide +kernel
#print axioms tunnell_B_row_005

theorem tunnell_B_row_006 :
    tunnellRow 80755 32 6 = 0 := by
  decide +kernel
#print axioms tunnell_B_row_006

theorem tunnell_B_row_007 :
    tunnellRow 80755 32 7 = 8 := by
  decide +kernel
#print axioms tunnell_B_row_007
end GPT6GZKFullStrike
