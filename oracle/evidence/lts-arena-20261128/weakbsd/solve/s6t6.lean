import Mathlib
/-! /solve run 6 step 6 (/thinkbigger) probe: Mathlib lattice summability for the hB bound. -/
open EisensteinSeries
#check @EisensteinSeries.summable_one_div_norm_rpow
#check @summable_one_div_norm_rpow
#check @EisensteinSeries.summable_norm_eisSummand
#check @summable_one_div_int_add_rpow
#check @Real.summable_one_div_int_pow
example : Summable fun mn : ℤ × ℤ => (1 : ℝ) / ‖mn‖ ^ (3 : ℝ) := by exact?
