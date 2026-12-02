import Tunnell80755Core
/-! Genuine square-root enumeration of 8 Tunnell (x,z) rows in the
ACTUAL 80755 ternary count. External integers are proposals only;
all checked by the Lean kernel, no native_decide, no sorry.
-/
namespace GPT6GZKFullStrike
set_option maxHeartbeats 1000000000
set_option maxRecDepth 100000


theorem tunnell_A_row_016 :
    tunnellRow 80755 8 16 = 8 := by
  decide +kernel
#print axioms tunnell_A_row_016

theorem tunnell_A_row_017 :
    tunnellRow 80755 8 17 = 0 := by
  decide +kernel
#print axioms tunnell_A_row_017

theorem tunnell_A_row_018 :
    tunnellRow 80755 8 18 = 8 := by
  decide +kernel
#print axioms tunnell_A_row_018

theorem tunnell_A_row_019 :
    tunnellRow 80755 8 19 = 8 := by
  decide +kernel
#print axioms tunnell_A_row_019

theorem tunnell_A_row_020 :
    tunnellRow 80755 8 20 = 0 := by
  decide +kernel
#print axioms tunnell_A_row_020

theorem tunnell_A_row_021 :
    tunnellRow 80755 8 21 = 0 := by
  decide +kernel
#print axioms tunnell_A_row_021

theorem tunnell_A_row_022 :
    tunnellRow 80755 8 22 = 8 := by
  decide +kernel
#print axioms tunnell_A_row_022

theorem tunnell_A_row_023 :
    tunnellRow 80755 8 23 = 16 := by
  decide +kernel
#print axioms tunnell_A_row_023
end GPT6GZKFullStrike
