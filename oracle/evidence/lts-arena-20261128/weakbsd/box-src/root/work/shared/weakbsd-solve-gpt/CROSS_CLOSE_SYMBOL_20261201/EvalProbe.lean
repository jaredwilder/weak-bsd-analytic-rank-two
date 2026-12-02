import Mathlib
set_option maxHeartbeats 0
set_option maxRecDepth 10000
example : jacobiSym 6 80755 = -1 := by norm_num
#eval jacobiSym 6 80755
#eval jacobiSym 100 521
example : jacobiSym 100 521 = 1 := by decide +kernel
