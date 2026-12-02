import Tunnell80755Core
/-! Genuine square-root enumeration of 8 Tunnell (x,z) rows in the
ACTUAL 80755 ternary count. External integers are proposals only;
all checked by the Lean kernel, no native_decide, no sorry.
-/
namespace GPT6GZKFullStrike
set_option maxHeartbeats 1000000000
set_option maxRecDepth 100000


theorem tunnell_A_row_072 :
    tunnellRow 80755 8 72 = 16 := by
  decide +kernel
#print axioms tunnell_A_row_072

theorem tunnell_A_row_073 :
    tunnellRow 80755 8 73 = 16 := by
  decide +kernel
#print axioms tunnell_A_row_073

theorem tunnell_A_row_074 :
    tunnellRow 80755 8 74 = 8 := by
  decide +kernel
#print axioms tunnell_A_row_074

theorem tunnell_A_row_075 :
    tunnellRow 80755 8 75 = 0 := by
  decide +kernel
#print axioms tunnell_A_row_075

theorem tunnell_A_row_076 :
    tunnellRow 80755 8 76 = 16 := by
  decide +kernel
#print axioms tunnell_A_row_076

theorem tunnell_A_row_077 :
    tunnellRow 80755 8 77 = 0 := by
  decide +kernel
#print axioms tunnell_A_row_077

theorem tunnell_A_row_078 :
    tunnellRow 80755 8 78 = 8 := by
  decide +kernel
#print axioms tunnell_A_row_078

theorem tunnell_A_row_079 :
    tunnellRow 80755 8 79 = 0 := by
  decide +kernel
#print axioms tunnell_A_row_079
end GPT6GZKFullStrike
