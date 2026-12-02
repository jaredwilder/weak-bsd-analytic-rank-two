import Actual80755OnePassCoefficients
import Mathlib
set_option maxHeartbeats 100000000
set_option maxRecDepth 20000
#eval (FearlessSquarefreeCoeff.χJ 80755) 1
#eval (FearlessSquarefreeCoeff.χJ 80755) 2
#eval (FearlessSquarefreeCoeff.χJ 80755) 3
#eval (FearlessSquarefreeCoeff.χJ 80755) 7
#eval (FearlessSquarefreeCoeff.χJ 80755) 11
#eval GPT6CMHistogram.cmHistogramOnePass 10
example : (FearlessSquarefreeCoeff.χJ 80755) 1 = 1 := by decide +kernel
