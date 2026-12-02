import Tunnell80755Core
/-! Genuine square-root enumeration of 8 Tunnell (x,z) rows in the
ACTUAL 80755 ternary count. External integers are proposals only;
all checked by the Lean kernel, no native_decide, no sorry.
-/
namespace GPT6GZKFullStrike
set_option maxHeartbeats 1000000000
set_option maxRecDepth 100000


theorem tunnell_B_row_008 :
    tunnellRow 80755 32 8 = 8 := by
  decide +kernel
#print axioms tunnell_B_row_008

theorem tunnell_B_row_009 :
    tunnellRow 80755 32 9 = 8 := by
  decide +kernel
#print axioms tunnell_B_row_009

theorem tunnell_B_row_010 :
    tunnellRow 80755 32 10 = 0 := by
  decide +kernel
#print axioms tunnell_B_row_010

theorem tunnell_B_row_011 :
    tunnellRow 80755 32 11 = 8 := by
  decide +kernel
#print axioms tunnell_B_row_011

theorem tunnell_B_row_012 :
    tunnellRow 80755 32 12 = 8 := by
  decide +kernel
#print axioms tunnell_B_row_012

theorem tunnell_B_row_013 :
    tunnellRow 80755 32 13 = 8 := by
  decide +kernel
#print axioms tunnell_B_row_013

theorem tunnell_B_row_014 :
    tunnellRow 80755 32 14 = 16 := by
  decide +kernel
#print axioms tunnell_B_row_014

theorem tunnell_B_row_015 :
    tunnellRow 80755 32 15 = 0 := by
  decide +kernel
#print axioms tunnell_B_row_015
end GPT6GZKFullStrike
